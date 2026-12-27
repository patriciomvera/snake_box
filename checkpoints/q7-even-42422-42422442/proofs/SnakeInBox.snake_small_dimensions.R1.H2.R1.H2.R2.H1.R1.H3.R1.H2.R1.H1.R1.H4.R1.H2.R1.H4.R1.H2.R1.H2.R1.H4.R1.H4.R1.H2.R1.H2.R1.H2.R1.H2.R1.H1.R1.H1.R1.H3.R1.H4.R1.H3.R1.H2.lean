import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s33479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 7379400270195359711248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 7527136368864564609070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122313) (lf 864770297789153296) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 7895909108658213191704) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980293) (lf 963882476215369804) (lf 13758980293) (lf 13758980293)) (node (lf 16040943791) (lf 140751985213476) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 1080971123422527516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622097) (lf 8264852999531353325596) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415255) (lf 12349300792) (lf 135804250415255) (lf 135804250415255)) (lf 17248952513)) (node (node (lf 99516071190661) (lf 1080971125033140276) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 810734799982854174) (lf 12416622745) (lf 12416622745)) (node (lf 1826975) (lf 1153011673687425032) (lf 1826975) (lf 1826975)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 6420223621556246741008) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1080959575597416494) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 13153894448) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92918464454791) (lf 1080943082922598416) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 7379454317788934766616) (lf 101716168335497) (lf 101716168335497)) (node (lf 1958111) (lf 891797947497889800) (lf 1958111) (lf 1958111)) (node (lf 141303419363561) (lf 7305793459875714990136) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96217938927759) (lf 86867056287774) (lf 96217938927759) (lf 96217938927759)) (node (lf 1990835) (lf 8855220867485170778140) (lf 1990835) (lf 1990835)) (node (lf 1008925627905540248) (lf 882795697320525860) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567)) (node (node (lf 10268893331) (lf 918844288233209928) (lf 10268893331) (lf 10268893331)) (node (lf 1564843) (lf 7896125284738862252062) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 101164465455116) (lf 876647) (lf 876647)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 15369314469) (lf 8855220860888101011472) (lf 15369314469) (lf 15369314469)) (node (lf 110514274869385) (lf 7896125296833490157620) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 17181376568) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399558) (lf 918817891968114712) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400971) (lf 7896017195049270280216) (lf 1400971) (lf 1400971)) (node (lf 1974417) (lf 1071941932861472780) (lf 1974417) (lf 1974417)) (lf 7852433461)) (node (node (lf 10035244958226898321416) (lf 1008898686447255592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098979476296319124) (lf 8265042150715703230492) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827027) (lf 127553751547952) (lf 1827027) (lf 1827027)) (lf 3457297)) (node (node (lf 1253401) (lf 1080976071694614604) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 7379508369780556333096) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 135249460641806) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 95668450910254) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 918813494458548240) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941733) (lf 16510550134) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049810447) (lf 8265060162915189489688) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262509879364) (lf 10403086356) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 206716105818168)) (node (node (lf 46730922074131) (lf 963865983540641827) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675349635222) (lf 7527028273677414498334) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101304989) (lf 140753058881640) (lf 15101304989) (lf 15101304989)) (lf 3473693)) (node (node (lf 828746454143238280) (lf 5829855753602429288464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 8265060171711282511912) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1044916484390125588) (lf 15906676901) (lf 15906676901)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 120956816408716) (lf 8264843985735028801552) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412634141899923931268) (lf 8855301942174068244526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 40133852209157) (lf 918813493921341456) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999397) (lf 6420178589958019465240) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758931085) (lf 8855401037858544992332) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946281) (lf 140748628820006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17043571204103) (lf 783713201077731358) (lf 17043571204103) (lf 17043571204103)) (node (lf 62126769446953) (lf 7379454319987958022172) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 810733705035423890) (lf 105558753960000) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106115288703145) (lf 7379562407478526738462) (lf 106115288703145) (lf 106115288703145)) (node (lf 193520556818524) (lf 7305739390291907379208) (lf 193520556818524) (lf 193520556818524)) (lf 3375401))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7527028265980833103888) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 15838576688) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111943) (lf 702645109250031640) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160357) (lf 8855193843688383250456) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966907023) (lf 698136016963354636) (lf 14966907023) (lf 14966907023)) (node (lf 16175177961) (lf 140751985377336) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671480971) (lf 1008895937332641822) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 810733700471226396) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866572952) (lf 140748495478820) (lf 123159866572952) (lf 123159866572952)) (lf 3293449)) (node (node (lf 118208171548823) (lf 963880284506996808) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 1008893184392724510) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 127552744914956) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 810727103401459728) (lf 15369281669) (lf 15369281669)) (node (lf 128107668906183) (lf 1008905279020630068) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429734148749317144652) (lf 134153572876356) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885804043) (lf 1008889885857439768) (lf 2885804043) (lf 2885804043)) (node (lf 15906201765) (lf 7527136356769936703512) (lf 15906201765) (lf 15906201765)) (node (lf 16174915729) (lf 698140415144149006) (lf 16174915729) (lf 16174915729)) (lf 2023543)) (node (node (lf 9731956877) (lf 810743593928343587) (lf 9731956877) (lf 9731956877)) (node (lf 16577405107) (lf 8265060165114212745244) (lf 16577405107) (lf 16577405107)) (node (lf 1728667) (lf 891813891691561016) (lf 1728667) (lf 1728667)) (lf 3162391)) (node (node (lf 31337759285257) (lf 123151745450051) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 7379562412976084877352) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 91269397528596) (lf 7047258149) (lf 7047258149)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 878285499884830736) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 1008885487811330064) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 1080969471202066496) (lf 15772262603) (lf 15772262603)) (node (lf 7584211051) (lf 17181769832) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246859) (lf 878307490923020316) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1080947480969510936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509764628) (lf 118757658886164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16443613405)) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 8855193846986918133790) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 972878684850667656) (lf 7084234350616960499728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 1080956277062533160) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 140751985082388) (lf 1892455) (lf 1892455)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47833655336967) (lf 8265042160611307880494) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908841) (lf 11140464678) (lf 1908841) (lf 1908841))) (node (node (lf 40134926082057) (lf 79170474893328) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 7526983234382605828120) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 8855446079352376918102) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171752) (lf 118759604289584) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750407) (lf 878300893987373086) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 8855193845887406506012) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 15838961772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 864792845361676440) (lf 8265006123018195828766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101321433) (lf 972886380290555912) (lf 15101321433) (lf 15101321433)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 8855193839290336739344) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 2097200) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468516) (lf 7527055291976643887128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1843405) (lf 738675560435449868) (lf 1843405) (lf 1843405)) (node (lf 16577896691) (lf 8781695121958818873412) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1080950779504255006) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 7379562406379015110684) (lf 101716973740197) (lf 101716973740197)) (node (lf 778323) (lf 891803996086911014) (lf 778323) (lf 778323)) (lf 3244301)) (node (node (lf 10671546515) (lf 112155823800387) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 8855446048566051340318) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 90169483231246) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 7379562399781945344016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638012101) (lf 8855446060660679245876) (lf 15638012101) (lf 15638012101)) (node (lf 15906726093) (lf 127556637229126) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 1080953530968047640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15839084708) (lf 8855301930079440338968) (lf 15839084708) (lf 15839084708)) (node (lf 1080987069563076752) (lf 85221681004558) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16577880279)) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 1080949679992766492) (lf 12416508055) (lf 12416508055)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749)) (lf 3375385)) (node (node (lf 84122774184073) (lf 1008923977362178134) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568176) (lf 8265006128515753967656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 134150351650836) (lf 7852564517) (lf 7852564517)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 711647910458277904) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 8855446040869469945872) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 918844280784126024) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 17181818990) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 918841536836894748) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260774) (lf 6198817663272125448220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 85222217875478) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17181802716)) (node (node (lf 46732801187861) (lf 1080971124630487086) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 7527055295275178770462) (lf 3825639465) (lf 3825639465)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 1286299) (lf 7895891089861657165840) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 101165136543766) (lf 7047274535) (lf 7047274535)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 711647911599128592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 134151559610406) (lf 7584161833) (lf 7584161833))) (node (node (lf 79791760605869319544422404) (lf 1008885487810928656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89464347826477860678565896) (lf 8855148807692109463576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663119) (lf 738675560167014408) (lf 1663119) (lf 1663119)) (node (lf 1657386792527921200) (lf 17181638704) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9731956875) (lf 900806791725080606) (lf 9731956875) (lf 9731956875)) (node (lf 1482931) (lf 7527055294175667142684) (lf 1482931) (lf 1482931)) (node (lf 123709622509721) (lf 2097307) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1080969474624847936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516123) (lf 7896107270340352737310) (lf 516123) (lf 516123)) (node (lf 17248821465) (lf 78074720927756) (lf 17248821465) (lf 17248821465)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 7527055287578597376016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477237857281671176) (lf 7896107282434980642868) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960523) (lf 127555697705016) (lf 7449960523) (lf 7449960523))) (node (node (lf 6198790635083801870468) (lf 878300893584719896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 8855220865286147522584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1974473) (lf 882790748511567884) (lf 1974473) (lf 1974473)) (node (lf 1108019665060905138) (lf 140753059381352) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 9346855575561) (lf 878307491728326696) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 8265006121918684200988) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 101165472088112) (lf 1827037) (lf 1827037)) (lf 3244303)) (node (node (lf 118208171532423) (lf 963882483530252364) (lf 118208171532423) (lf 118208171532423)) (node (lf 532543) (lf 7895990182247599030312) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 11745435815) (lf 8265006115321614434320) (lf 11745435815) (lf 11745435815)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177933) (lf 15571026024) (lf 16175177933) (lf 16175177933))) (node (node (lf 15944059559941) (lf 878288799225069596) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 8265042148516679974936) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (lf 7986913337)) (node (node (lf 14161191059) (lf 918841538044854318) (lf 14161191059) (lf 14161191059)) (node (lf 16577454247) (lf 6420223629252828135454) (lf 16577454247) (lf 16577454247)) (node (lf 6241820701) (lf 1071965573368102982) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 101715094446217) (lf 1080987066810892384) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187618913452080) (lf 8265042157312772997160) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (lf 3440973))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 7084252369413516525592) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052438445024641036) (lf 1080973869248577608) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507192090799) (lf 972868789983297572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537246853) (lf 1008892084880957468) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 7379409283991684235292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1071941933532561430) (lf 119311441748119) (lf 119311441748119)) (lf 210014640521278)) (node (node (lf 99516071190675) (lf 1008905279020490804) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 8855220868584682405918) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 127552476479496) (lf 1843423) (lf 1843423)) (lf 3260709)) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7896017207143898185774) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 134150485868566) (lf 7986798663) (lf 7986798663)) (lf 3473755))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 121506572181645) (lf 7526974222785304559632) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 864786791604420654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 11006246948) (lf 15638257831) (lf 15638257831))) (node (node (lf 13745036271623) (lf 878307490117713936) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786647049) (lf 8264843990133075312664) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1008918473160163404) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1153049058962374692) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 756691603313459230) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 8855148809891132719132) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 13153894427) (lf 135804116164807) (lf 135804116164807)) (lf 17248821441)) (node (node (lf 99516339626117) (lf 900825483422752832) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526441) (lf 7896017198347805163550) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 828737101985349640) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 6641584550441164013584) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 128108608430249) (lf 13288128560) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110510650499207) (lf 1080953530431176720) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160359) (lf 7527028270378879615000) (lf 128105521160359) (lf 128105521160359)) (node (lf 1958031) (lf 118757658787848) (lf 1958031) (lf 1958031)) (node (lf 16175194345) (lf 972885284000137272) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671497359) (lf 963857187447529502) (lf 10671497359) (lf 10671497359)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 123159866687640) (lf 891802896575283236) (lf 123159866687640) (lf 123159866687640)) (lf 3178761)) (node (node (lf 118207768879251) (lf 109956800512067) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 8265060166213724373022) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 7084360451406527102992) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 62129722712141) (lf 108864805060676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7379454317793767399556) (lf 918841536568459288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1925291) (lf 8264952076524132401176) (lf 1925291) (lf 1925291)) (node (lf 16174915785) (lf 1098963530625744908) (lf 16174915785) (lf 16174915785)) (lf 16443662517)) (node (node (lf 1225005488064806924) (lf 1008898681950724136) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1098977826827436180) (lf 8855337961075482624028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 130852286480432) (lf 1827019) (lf 1827019)) (lf 3490065)) (node (node (lf 13745439023113) (lf 1080976068271767619) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 7896017203845363302440) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 17181032462) (lf 7315726437) (lf 7315726437)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 107214463729699) (lf 4764852231) (lf 4764852231)) (node (lf 127004935774343) (lf 7896125277042280857616) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262138234951729288) (lf 8855355995265201438784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 2097368) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 783712101566103580) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049777679) (lf 8855355973274968883224) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200348022960848916) (lf 85222083657748) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716105719864)) (node (node (lf 29139004465171) (lf 963877534318641198) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287171734) (lf 756691604454309918) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810637) (lf 140753461534830) (lf 1810637) (lf 1810637)) (lf 3490077)) (node (node (lf 972861642219094152) (lf 6198790635077291409424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181450430) (lf 8855355982071061905448) (lf 17181450430) (lf 17181450430)) (node (lf 16443547845) (lf 1098959680723877908) (lf 16443547845) (lf 16443547845)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 8855139796094808195088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 7527172397661583638574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 134151425392676) (lf 16577781959) (lf 16577781959))) (node (node (lf 22541666230281) (lf 918813493921603600) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 8855446073854818779212) (lf 14832738445) (lf 14832738445)) (node (lf 62129856946225) (lf 1044953871946678310) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 25839664226311) (lf 878297595452440606) (lf 25839664226311) (lf 25839664226311)) (node (lf 62125695639569) (lf 756690504942682140) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 1769499) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 810731505810817156) (lf 107215269298240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 7527136360068471586846) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556818524) (lf 8560117987306438590472) (lf 193520556818524) (lf 193520556818524)) (lf 3424553))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 756683907872915472) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 7527136372163099492404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 15972810800) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92919001325701) (lf 878287699444989976) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 6641611576436974796824) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040648847) (lf 698139315498287116) (lf 16040648847) (lf 16040648847)) (node (lf 17248952557) (lf 972886384317087812) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 1008893184392585246) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 7896017197248293535772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778333) (lf 91269867372582) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 10268893319) (lf 1008916280780783688) (lf 10268893319) (lf 10268893319)) (node (lf 104465551409306) (lf 1080950779504394270) (lf 104465551409306) (lf 104465551409306)) (node (lf 1876163) (lf 135249326424076) (lf 1876163) (lf 1876163)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 7896017190651223769104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 1080962874132299828) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639371844329750604) (lf 135253084520516) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 9597722763) (lf 1008889885857701912) (lf 9597722763) (lf 9597722763)) (node (lf 15906201741) (lf 864774696976515096) (lf 15906201741) (lf 15906201741)) (node (lf 15101141137) (lf 10403037198) (lf 15101141137) (lf 15101141137)) (lf 974963)) (node (node (lf 9731956873) (lf 810743601377476654) (lf 9731956873) (lf 9731956873)) (node (lf 12819308711) (lf 8855355975473992138780) (lf 12819308711) (lf 12819308711)) (node (lf 1663131) (lf 1044936279022436408) (lf 1663131) (lf 1663131)) (lf 3211543)) (node (node (lf 1261038683667218452) (lf 123158389325908) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12819226783) (lf 7527136365566029725736) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 9932505108) (lf 7315693637) (lf 7315693637)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 702640711203520528) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1080943082922999824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925323) (lf 8265105220901695832128) (lf 1925323) (lf 1925323)) (node (lf 62129856929839) (lf 135255768875116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 8265105198911463276568) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (lf 140753864851676)) (node (node (lf 46732801155093) (lf 1080959575597105187) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 6641611579735509680158) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 1153002877594271752) (lf 6510338135) (lf 6510338135)) (lf 3440927)) (node (node (lf 972878684850651272) (lf 7379382255796850196496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 90170020102166) (lf 7449944167) (lf 7449944167)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736550504451858498) (lf 8855337970971087274030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161895) (lf 101166210285606) (lf 7584161895) (lf 7584161895))) (node (node (lf 79790579942186610048679940) (lf 107212048072720) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 711652309645639704) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854107422429315212) (lf 698134917183275016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 1071957873766367280) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 864780749256523806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 6641611578635998052380) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 15973179502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 17044108140563) (lf 1008911880586788928) (lf 17044108140563) (lf 17044108140563)) (node (lf 516157) (lf 8855301933377975222302) (lf 516157) (lf 516157)) (node (lf 17248821471) (lf 1044953869933412360) (lf 17248821471) (lf 17248821471)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 6641611572038928285712) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1477237857281687620) (lf 8855301945472603127860) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1080992019110232232) (lf 107764488110136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110511187435657) (lf 783715955561054232) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 783709903683698712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1974477) (lf 747682759690207244) (lf 1974477) (lf 1974477)) (node (lf 16443662547) (lf 1153049061109858372) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 1080971123556745246) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 118758397141030) (lf 778315) (lf 778315)) (lf 3293453)) (node (node (lf 118208171532435) (lf 112163272949836) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 7084333443002902364200) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 7527136352371890192400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 7527172407557188288576) (lf 13490495625) (lf 13490495625)) (node (lf 1941739) (lf 134153707094086) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 1080947480969371672) (lf 1155085) (lf 1155085)) (node (lf 15839084684) (lf 7527172385566955733016) (lf 15839084684) (lf 15839084684)) (node (lf 1728595) (lf 882790748645785614) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 1543675923) (lf 878307492130979886) (lf 1543675923) (lf 1543675923)) (node (lf 16577405095) (lf 8265105201110486532124) (lf 16577405095) (lf 16577405095)) (node (lf 6510321741) (lf 1071964473856475204) (lf 6510321741) (lf 6510321741)) (lf 3408153)) (node (node (lf 101715094462601) (lf 1080981565829988419) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 8855301938875533361192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 135249863294996) (lf 6778560549) (lf 6778560549)) (lf 3490121))) (node (node (node (lf 10134610055) (lf 878288798419763216) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 5829873772398985314328) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 7896125307828606435400) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 135256305746036) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 85767544659996) (lf 10537279629) (lf 10537279629)) (node (lf 1071952929991475342) (lf 6420178592157042720796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 882790749182656534) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16376496348)) (node (node (lf 46732801122309) (lf 878307492533633076) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825639449) (lf 783713202218582046) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 1302683) (lf 8264825971336519286800) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 107762206408726) (lf 7986864231) (lf 7986864231)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 7895918111459421437968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504384708614) (lf 8855355985369596788782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129453998121) (lf 135251071254566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605869320014209030) (lf 1008895936393117712) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168335525) (lf 6420223625954293252120) (lf 101716168335525) (lf 101716168335525)) (node (lf 1827015) (lf 747682759421771784) (lf 1827015) (lf 1827015)) (node (lf 132507192107241) (lf 140753058463792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 783712102706954268) (lf 12148170899) (lf 12148170899)) (node (lf 119311441666201) (lf 747687708499165220) (lf 119311441666201) (lf 119311441666201)) (lf 3449251)) (node (node (lf 10256777027746147745798) (lf 1080969471201927232) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 417835) (lf 8265042151815214858270) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 81373255860236) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 783705505637187600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 8265042163909842763828) (lf 13490512069) (lf 13490512069)) (node (lf 7449960491) (lf 129754720993336) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 864774695835664408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7084360455804573614104) (lf 1400875) (lf 1400875)) (node (lf 1646737) (lf 891797947766325260) (lf 1646737) (lf 1646737)) (node (lf 2007157) (lf 140753462034542) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 900812289282998307) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 107762541953072) (lf 1810643) (lf 1810643)) (lf 3375377)) (node (node (lf 14429708439) (lf 1008918477656555596) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 8264925063722461151272) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 108861181181966) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 8855301925681393827856) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143177) (lf 8855337980866691924032) (lf 15638143177) (lf 15638143177)) (node (lf 1974509) (lf 15839461484) (lf 1974509) (lf 1974509))) (node (node (lf 42332338626565) (lf 756690503801831452) (lf 42332338626565) (lf 42332338626565)) (node (lf 26941189316623) (lf 8855337958876459368472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089988771729391762) (lf 1071941932995690510) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986815033)) (node (node (lf 14161207443) (lf 95668451049518) (lf 14161207443) (lf 14161207443)) (node (lf 855785096216887446) (lf 6641584558137745408030) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241755165) (lf 127557845606504) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 119307280490633) (lf 1080987063388209219) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 8855337967672552390696) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 8560036929110215540756) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 810737552788455440) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128487) (lf 7379400274593406222360) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124496039062568972) (lf 8265105225299742343240) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 118758262046756) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093893) (lf 1008913529384468508) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622121) (lf 7526983236581629083676) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 11007123492) (lf 122610110881991) (lf 122610110881991)) (lf 210014103650366)) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 7084360459103108497438) (lf 3825541145) (lf 3825541145)) (node (lf 15101321375) (lf 134149546344456) (lf 15101321375) (lf 15101321375)) (lf 3309861)) (node (node (lf 10478020865789331144716) (lf 6420169578360718196752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55530505183301) (lf 8264952088618760306734) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 135249997512726) (lf 6912794663) (lf 6912794663)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 86321998758028) (lf 702640712344371216) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878649893058) (lf 7896071250339426730030) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527))) (node (node (lf 13745036271621) (lf 900799095143686160) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128485) (lf 8855139800492854706200) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738501) (lf 1080976068271833164) (lf 14832738501) (lf 14832738501)) (node (lf 1080995317913796782) (lf 828753594659766310) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 17043571204107) (lf 878294296917508126) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695688721) (lf 6420223628153316507676) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 13154607172) (lf 118211661586583) (lf 118211661586583)) (lf 141303419248833)) (node (node (lf 6641530511650192507012) (lf 900827140743299136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 8264952079822667284510) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818524) (lf 140746615554056) (lf 193520556818524) (lf 193520556818524)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 7084306408210998558736) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 8855401021365870575662) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1769520) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325703) (lf 1080943082922860560) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624729743) (lf 1071941932593037320) (lf 13624729743) (lf 13624729743)) (node (lf 17248952559) (lf 8560172056890246201400) (lf 17248952559) (lf 17248952559))) (node (node (lf 11745239183) (lf 963857187447791646) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 7379508363183486566428) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 1044925283906158628) (lf 119311374549144) (lf 119311374549144)) (lf 3211529)) (node (node (lf 87421443301511) (lf 109964249694280) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 8855355976573503766558) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 7379508356586416799760) (lf 12148056197) (lf 12148056197)) (node (lf 15638012103) (lf 8855355988668131672116) (lf 15638012103) (lf 15638012103)) (node (lf 62129722662989) (lf 14497120324) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1138699) (lf 83568521404440) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 8855247886883911794712) (lf 11745452171) (lf 11745452171)) (node (lf 16175079629) (lf 1107970729880502284) (lf 16175079629) (lf 16175079629)) (lf 16443547829)) (node (node (lf 1225005488064806920) (lf 1008913530189774888) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1098979476296204436) (lf 918820091528314908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826971) (lf 17181138992) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 31337759301653) (lf 117653516222499) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575583) (lf 8264952085320225423400) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 828740400520232974) (lf 7852597349) (lf 7852597349)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 734170311808974864) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 8265060158517142978576) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 963875879145603136) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 130857453863016) (lf 1941709) (lf 1941709))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 86321394720907) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 963853888913047576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308438262509879316) (lf 882790749048438804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206715971502136)) (node (node (lf 46731190509587) (lf 1008901980485435427) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989973884518550) (lf 7895963155152276619294) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832738461) (lf 76974940848136) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 972878684850667668) (lf 6420151563962208682000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17181450424) (lf 963862685006069800) (lf 17181450424) (lf 17181450424)) (node (lf 16443547813) (lf 8781478922788425629716) (lf 16443547813) (lf 16443547813)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 900815588623450158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 40133852274697) (lf 918841536031588368) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061833) (lf 7084261376612771282968) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480269) (lf 1008923970718318676) (lf 15906480269) (lf 15906480269)) (node (lf 62129856913457) (lf 140751985229862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 25840603766799) (lf 810737553727979550) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446929) (lf 7895963154052764991516) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 1769627) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 810733704834072708) (lf 963875879145439267) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973658265) (lf 864777995511398430) (lf 101716973658265) (lf 101716973658265)) (node (lf 23623114846) (lf 972885280778911752) (lf 23623114846) (lf 23623114846)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 7895963147455695224848) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 864790090139303988) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 16375513136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110511187370117) (lf 734173610880778264) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 7084333434206809341976) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770662473870) (lf 698140415009931276) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248952553) (lf 1044953873959944260) (lf 17248952553) (lf 17248952553))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 118207768879239) (lf 1080973869248479299) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 17181016076) (lf 1876131) (lf 1876131)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 8264952072126085890064) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 8265105214304626065460) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639371844329701452) (lf 17181474884) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 15906152589) (lf 7896071238244798824472) (lf 15906152589) (lf 15906152589)) (node (lf 16174882961) (lf 738675560569667598) (lf 16174882961) (lf 16174882961)) (lf 974951)) (node (node (lf 9731940489) (lf 878300895061114926) (lf 9731940489) (lf 9731940489)) (node (lf 12819308695) (lf 963856087936303132) (lf 12819308695) (lf 12819308695)) (node (lf 999920077649821850) (lf 891820488761327684) (lf 999920077649821850) (lf 999920077649821850)) (lf 3277079)) (node (node (lf 1261038683667218440) (lf 131948912214083) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1581121) (lf 864783493069537320) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 101165002326036) (lf 7315693605) (lf 7315693605)) (lf 3408201))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 8265105194513416765456) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 8855401031261475225664) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 17181802604) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 900827138327379996) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 8855401009271242670104) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1071941933398343700) (lf 65426780905495) (lf 65426780905495)) (lf 17181868268)) (node (node (lf 29139004465157) (lf 1080959579020197934) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 237595) (lf 7526956208386795044880) (lf 237595) (lf 237595)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 91269531746326) (lf 7986815079) (lf 7986815079)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 7379409277394614468624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027664485213765386246) (lf 918829987132964910) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584161893) (lf 14496874534) (lf 7584161893) (lf 7584161893))) (node (node (lf 79791760533807327459983364) (lf 963849490866135056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 7895918115857467949080) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663175) (lf 698136016694919176) (lf 1663175) (lf 1663175)) (node (lf 1657386792662171696) (lf 140749836845104) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87420906365067) (lf 864777994370547742) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717953587) (lf 7084333436405832597532) (lf 7717953587) (lf 7717953587)) (node (lf 9076798001593970114710) (lf 16510050422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 17044108140551) (lf 1008911876090257472) (lf 17044108140551) (lf 17044108140551)) (node (lf 499755) (lf 7527172388865490616350) (lf 499755) (lf 499755)) (node (lf 15101305049) (lf 140751984984072) (lf 15101305049) (lf 15101305049)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 7084333429808762830864) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1477220814650114056) (lf 7527172400960118521908) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080992018976014504) (lf 108863999754296) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261177481) (lf 878297595049787416) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 7895990173451506008088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679505) (lf 85221546786828) (lf 1679505) (lf 1679505)) (node (lf 16443662515) (lf 1044953874094161990) (lf 16443662515) (lf 16443662515))) (node (node (lf 6420178585566483398790) (lf 878300894658461736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 864776895999770652) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 1044926383417786406) (lf 680011) (lf 680011)) (lf 3162383)) (node (node (lf 14429642899) (lf 963882476215304227) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 9529851918) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 10847144904496058220550) (lf 864770298930003984) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 900825484228100160) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726093) (lf 135253218738246) (lf 15906726093) (lf 15906726093))) (node (node (lf 15944059559947) (lf 1080971123154092056) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753781928076) (lf 900803493995544600) (lf 129753781928076) (lf 129753781928076)) (node (lf 5839167571) (lf 891797947900542990) (lf 5839167571) (lf 5839167571)) (lf 135805928259798)) (node (node (lf 10134659219) (lf 900815587817930787) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 8855401011470265925660) (lf 16577405079) (lf 16577405079)) (node (lf 6510321693) (lf 118760544624710) (lf 6510321693) (lf 6510321693)) (lf 3424537)) (node (node (lf 119307280507017) (lf 1080981571400237142) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702576) (lf 7527172394363048755240) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 17181081620) (lf 15906709733) (lf 15906709733)) (lf 3375437))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 6420169582758764707864) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 17181868148) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479126669) (lf 963856087935901724) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260750) (lf 6641539521041959993372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 891797948437413910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640652382)) (node (node (lf 83417800140907063963435012) (lf 98961684193332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953443865) (lf 7895990176750040891422) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 108860778528776) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 1269907) (lf 8855121781696298680336) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 7527082325669036064814) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 14496743446) (lf 7449927751) (lf 7449927751)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 8264852992934283558928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 963865983540953134) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 17181229094) (lf 7047028777) (lf 7047028777))) (node (node (lf 79791760605869320014209028) (lf 1008885487811190800) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 6641584554839210524696) (lf 92919941079177) (lf 92919941079177)) (node (lf 1958087) (lf 85221278351368) (lf 1958087) (lf 1958087)) (node (lf 141303419363565) (lf 1099009158747635760) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387271) (lf 918821190502998046) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 7895990175650529263644) (lf 16308936883) (lf 16308936883)) (node (lf 123709622395033) (lf 90170355744804) (lf 123709622395033) (lf 123709622395033)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 918844280247222307) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584834534455200006170) (lf 8855337962174994251806) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843877) (lf 91268860657676) (lf 843877) (lf 843877)) (lf 3309875))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 12148088997) (lf 7895990169053459496976) (lf 12148088997) (lf 12148088997)) (node (lf 119310502125765) (lf 8855337974269622157364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 878307490654584856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783047434250) (lf 7379508360984463310872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974497) (lf 118757658820620) (lf 1974497) (lf 1974497)) (node (lf 7852679221) (lf 140753864687732) (lf 7852679221) (lf 7852679221))) (node (node (lf 26939175854089) (lf 900812295390167080) (lf 26939175854089) (lf 26939175854089)) (node (lf 828761849185206420) (lf 900805693018800156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810635) (lf 108862053597232) (lf 1810635) (lf 1810635)) (lf 3408145)) (node (node (lf 14429642887) (lf 1008918473160097859) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 8855220874082240544808) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 14496677902) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 8265042144118633463824) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270217) (lf 918839882737614912) (lf 14564270217) (lf 14564270217)) (node (lf 16175177933) (lf 15973679214) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 878294296783290396) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 918817892505059352) (lf 61026184060967) (lf 61026184060967)) (node (lf 46734814781461) (lf 140747891392526) (lf 46734814781461) (lf 46734814781461)) (lf 7852597305)) (node (node (lf 7748434236364146507923) (lf 95663149309998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 7084306415907579953182) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305037) (lf 130856380489838) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 119309428007061) (lf 1080987068958376032) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953567416) (lf 918826688598081576) (lf 12953567416) (lf 12953567416)) (node (lf 16443613413) (lf 9002758786880050085908) (lf 16443613413) (lf 16443613413)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 864770297587589136) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 7526974227183351070744) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153036) (lf 8855401035659521736776) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192058031) (lf 140748494602276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472325) (lf 1080953531236483100) (lf 13758472325) (lf 13758472325)) (node (lf 26941189333009) (lf 711654508668895260) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 11141341222) (lf 135804250415303) (lf 135804250415303)) (lf 1720439936224313406)) (node (node (lf 86321931657349) (lf 1080962877555081268) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 7379508364282998194206) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 135249057988616) (lf 1827031) (lf 1827031)) (lf 3326245)) (node (node (lf 10478164980977407000588) (lf 6641530507245635469328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 8855247898978539700270) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 17181098006) (lf 16040927463) (lf 16040927463)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3473761) (lf 548871) (lf 548871)) (node (lf 120956816408724) (lf 7895909104260166680592) (lf 120956816408724) (lf 120956816408724)) (node (lf 918844288368394372) (lf 8265006131814288850990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 14496858148) (lf 16040911047) (lf 16040911047))) (node (node (lf 22541129293829) (lf 900827137522073616) (lf 22541129293829) (lf 22541129293829)) (node (lf 31338833158153) (lf 6198817661073102192664) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480325) (lf 8265105227498765598796) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 118758396264486) (lf 1974385) (lf 1974385))) (node (node (lf 25839664226315) (lf 783715955963707422) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737416572945) (lf 7084306414808068325404) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804653068487) (lf 13288128539) (lf 135804653068487) (lf 135804653068487)) (lf 141303352131776)) (node (node (lf 702645114753925252) (lf 918839882200670272) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416524441) (lf 8855247890182446678046) (lf 12416524441) (lf 12416524441)) (node (lf 193520556818524) (lf 7231952413996934955016) (lf 193520556818524) (lf 193520556818524)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7379454313390888255504) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 8855446057362144362542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 15570108464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187370119) (lf 1080971122617221136) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040681615) (lf 140747891343368) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 8560181064089500958776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 963877533244899358) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 7527082315773431414812) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905540248) (lf 1071946881670430756) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227913)) (node (node (lf 10671562903) (lf 963880277192015939) (lf 10671562903) (lf 10671562903)) (node (lf 1466523) (lf 963857187447930910) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 14496661516) (lf 1925349) (lf 1925349)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 7527082309176361648144) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 963869282075836468) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750628) (lf 127556503011396) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1006739467) (lf 963877532842246168) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 7379562404179991855128) (lf 15772016811) (lf 15772016811)) (node (lf 15101173905) (lf 698139315632504846) (lf 15101173905) (lf 15101173905)) (lf 134706416615604)) (node (node (lf 1225005488064790536) (lf 1080956280485314600) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12416606375) (lf 7896125283639350624284) (lf 12416606375) (lf 12416606375)) (node (lf 1728715) (lf 882806692436803640) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 31337759301641) (lf 117653516222531) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564847) (lf 8855247895680004816936) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 140751985033230) (lf 7047258181) (lf 7047258181)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 684626312694005776) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 963849490866536464) (lf 15503581351) (lf 15503581351)) (node (lf 1679563) (lf 1008911876090396736) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 135255500439656) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 864776894858919964) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 1008889885857841176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 891797948303196180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248985325)) (node (node (lf 29139004497941) (lf 1008901980485607470) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 1152998479547695112) (lf 1810589) (lf 1810589)) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 6641512492847125954576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 1008898681950863400) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1108004265522020372) (lf 15369543845) (lf 15369543845)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 6420178585559972954128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 40134926016521) (lf 89619862028304) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 7379409281792660979736) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793800333) (lf 1080987063388209236) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 882806686598234160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 25840603750411) (lf 810734798842003486) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124826914795094032) (lf 8264898035527627112476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571222) (lf 15570526312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 810733705035423876) (lf 963875879145463872) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106115288604825) (lf 7896071241543333707806) (lf 106115288604825) (lf 106115288604825)) (node (lf 23623114844) (lf 1153029265873731592) (lf 23623114844) (lf 23623114844)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8264898028930557345808) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7896071253637961613364) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 16509747248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261111941) (lf 878288798956634136) (lf 110512261111941) (lf 110512261111941)) (node (lf 828755251310133384) (lf 7379481339386699038744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679561) (lf 10403020812) (lf 1679561) (lf 1679561)) (node (lf 7986913395) (lf 140751985475652) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480967) (lf 1080953531370700830) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 8855247889082935050268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761931) (lf 882796796832153638) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 14429659287) (lf 1080973874818842696) (lf 14429659287) (lf 14429659287)) (node (lf 4362575901) (lf 8855401012569777553438) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 81373390077966) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 10846892702916925472774) (lf 8855247882485865283600) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 8855401024664405458996) (lf 14564270277) (lf 14564270277)) (node (lf 16175177963) (lf 14497136710) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 1080947480969109528) (lf 11476787339) (lf 11476787339)) (node (lf 11409850508) (lf 8265006119719660945432) (lf 11409850508) (lf 11409850508)) (node (lf 16175079569) (lf 747682759824424974) (lf 16175079569) (lf 16175079569)) (lf 974935)) (node (node (lf 79724123619464) (lf 864786790262095907) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577454265) (lf 1008892084881096732) (lf 16577454265) (lf 16577454265)) (node (lf 1810525) (lf 118760410406980) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 1261038683667202056) (lf 1008923970718318659) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 11806208975238779568176) (lf 7896071247040891846696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 14496727060) (lf 7852564549) (lf 7852564549)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 734173610343907344) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 8855401004873196158992) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 135255903092846) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321394720901) (lf 918820090991370268) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 8855446045267516456984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 738675561106538518) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17181868252)) (node (node (lf 46731190509573) (lf 1080959575597277230) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638497305) (lf 7379481342685233922078) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338079) (lf 9127198728) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 253979) (lf 684626313834856464) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 10066722838) (lf 7047274567) (lf 7047274567)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 7526983229984559317008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736542807803314182) (lf 7896125293534955274286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161865) (lf 127554489745446) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760605864921497911300) (lf 963877532305375248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 8264852997332330070040) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1958091) (lf 10402988040) (lf 1958091) (lf 1958091)) (node (lf 1657386792662138928) (lf 118760409694256) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 96216999387275) (lf 878307491057238046) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289920812058490978322) (lf 7379481341585722294300) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709622509769) (lf 2097179) (lf 123709622509769) (lf 123709622509769)) (lf 3326211)) (node (node (lf 47830836387863) (lf 1008913531800387648) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 900806792530427934) (lf 516147) (lf 516147)) (node (lf 17248821469) (lf 1153049057083326472) (lf 17248821469) (lf 17248821469)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 7379481334988652527632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857281687560) (lf 900818887158333492) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976939) (lf 14497022008) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 810737553325326360) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 8264925054926368129048) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1843401) (lf 828747552983023628) (lf 1843401) (lf 1843401)) (node (lf 16577880275) (lf 140751985492038) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 7896071240443822080028) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765570287955020955674) (lf 1071947981182058534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211535)) (node (node (lf 10671546503) (lf 963882476215304259) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 7527055300772736909352) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 101164599672846) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 7896071233846752313360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 7896107289032050409536) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 17181491270) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143932939) (lf 711654507528044572) (lf 42333143932939) (lf 42333143932939)) (node (lf 15839035532) (lf 7896107267041817853976) (lf 15839035532) (lf 15839035532)) (node (lf 16309215443) (lf 118757658837006) (lf 16309215443) (lf 16309215443)) (lf 7986913385)) (node (node (lf 12013707411) (lf 900827139535339566) (lf 12013707411) (lf 12013707411)) (node (lf 16577355943) (lf 8855446047466539712540) (lf 16577355943) (lf 16577355943)) (node (lf 6241820749) (lf 1044943975603830854) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 119309428007063) (lf 1080987063388209187) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047669808) (lf 900812290088566824) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 8560027921910960783380) (lf 16443580645) (lf 16443580645)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 783705504496336912) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 6641530511643681980440) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285601153092) (lf 1008916274136907848) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194347) (lf 17181884534) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758505101) (lf 963856087936163868) (lf 13758505101) (lf 13758505101)) (node (lf 1071961176664227982) (lf 7084261378811794538524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1044920335768289302) (lf 119311441748167) (lf 119311441748167)) (lf 210014640652350)) (node (node (lf 86321931657363) (lf 963869282075574307) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543145) (lf 8264925058224903012382) (lf 4362543145) (lf 4362543145)) (node (lf 15101321431) (lf 14496628744) (lf 15101321431) (lf 15101321431)) (lf 3227941)) (node (node (lf 1269899) (lf 5829873768000938803216) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 810743596075876398) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 127553416003606) (lf 7449927719) (lf 7449927719)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 8855148803294062952464) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 1008901980485746734) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 12348489776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630351) (lf 882790748243132424) (lf 1630351) (lf 1630351)) (node (lf 16175194349) (lf 140753461166128) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 918841536971112478) (lf 9731956871) (lf 9731956871)) (node (lf 1466515) (lf 8264925057125391384604) (lf 1466515) (lf 1466515)) (node (lf 123159866687688) (lf 828752501791981604) (lf 123159866687688) (lf 123159866687688)) (lf 3514795)) (node (node (lf 87421443301523) (lf 918844280247222339) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 918821191039942686) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 9395634188) (lf 876645) (lf 876645)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 11342749829) (lf 8264925050528321617936) (lf 11342749829) (lf 11342749829)) (node (lf 128106595147973) (lf 918833285667848244) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458493610) (lf 135252279214136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433771) (lf 7527082313574408159256) (lf 1433771) (lf 1433771)) (node (lf 1843345) (lf 1044920335097200652) (lf 1843345) (lf 1843345)) (node (lf 7852564533) (lf 140753998905462) (lf 7852564533) (lf 7852564533))) (node (node (lf 26939175837705) (lf 900827139132686376) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476296319140) (lf 7896107269240841109532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810587) (lf 14496784432) (lf 1810587) (lf 1810587)) (lf 3440913)) (node (node (lf 7895918115861830975622) (lf 1008918479804039244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516127) (lf 7084360464600666636328) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 127552879132686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 11342766215) (lf 8855337954478412857360) (lf 11342766215) (lf 11342766215)) (node (lf 15638012041) (lf 7896125303430559924288) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 16376332404) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932933) (lf 783712100156727324) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026184060943) (lf 7896125281440327368728) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 698140415546802196) (lf 64327135043605) (lf 64327135043605)) (lf 206716105818216)) (node (node (lf 1220629) (lf 107214061338670) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 7379454321087469649950) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1843421) (lf 1071984265065775208) (lf 1843421) (lf 1843421)) (lf 3440925)) (node (node (lf 119309428007049) (lf 5756068777307456864272) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 7896125290236420390952) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 118757188304916) (lf 15906676933) (lf 15906676933)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 702645110390882328) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601103884) (lf 8855446071655795523656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194287) (lf 1044953871812460580) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758603405) (lf 1080949679992627228) (lf 13758603405) (lf 13758603405)) (node (lf 62125695688745) (lf 7895918118056491204636) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 1269808) (lf 119311441649815) (lf 119311441649815)) (lf 17248952545)) (node (node (lf 99516339658901) (lf 1080962874132160564) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 7527082316872943042590) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 17180983304) (lf 14967038111) (lf 14967038111)) (lf 3162407)) (node (node (lf 10478164998020038606868) (lf 7084252365015470014480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412128261) (lf 7379562416274619760686) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 140751985098774) (lf 16577798375) (lf 16577798375)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p33479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe62ec8ff888170fbc026840a8f4721543d1839ca043070429250018c0240027fbc22104f23fda80fc6370c8d407607f8186a0371ac436a441587d2105280cc1db202f010c05d4ff580d23fec7fa8786a02b0fbc205501382261ce43e147bb8bae1e5e2ff862c81371eec427806901351dfe3cb877e9f1717ec0348f8aa00b180c152845920091d264268748891f0fbc026848ea02318dc324421984323ee2807c15303353f6630083f108923f62806c5b10b6600a27f7c3e91fc23fec7f787c6891f12442044483891e120c2a650018bb24002805c5030a9940262fa8416a00f017420b43598d6a0eaa1abc35706b20eaa802c5d90c61027619c86c681371f047d340018136000404e500385ba19d2800c43f0c553ffe1f3803308053fe61f78ff89ffb1d0c3b44f979f2e1eea7fcc0511ff13fee11085fb04a93fe622a840a9f3f08840e38f9f01353fde16d82529feb1ea43e48fa69fe701247b84f8b9f161e1a7f8c33903153fbe3ff87849fdb16d43424feb9c12205a7f4c2dd04a53e2e3d487c9082d144e1f884411f15144628885410a253f9e294841d0a453f962f18f8c9dc70fbc7714fe38e9a1f127f0c5f909da1062394c7ff0e513f7e0ea806d017d0d8e3058071084d0d861b0839f06c53dce10f8f72905b08844164fdd8f061ce641f87389fb716ec2d78fd989fe109a7ebc00d037d20b62f8806504a91d36416874c9fab0ab423080c09fa715f420e850a9fa306a42bf850e9f9f11442ec862a9f9b0edc2b78f6a9f970dec1bb8aba9f9305540c24fc788ba166a7e2c63d0d093f0e09480289f830f1c1ad4fbf8b4a3ef62d386849dab3b54174481d8f522072385c70b102d08de10f8037046d3eee0aa818a9f73032c09a4efd83e63bf42a64fb787863cda10cc58104313ed61f785e308193ece16882d70582040210dc3cb04353ec606581009f5f07dc0f881009f5b08ac16080289f2701747c94fab87860f723dfc7230e171c2c3df84169f53006c2df4fa78bf6105e1f48416880b0fbc2024fa586320eaa7d1c3a9059d3e8611486090b7d3e7e12a84f99dbe1c8a0adc15b09f2136a7cec2a10c1201bc1354f9b80d6033a7ccc0970eeb1dd47cbc84f0e491e6e41f879a9f2b187c1298edf102d1e5e42687969f270fa420b80971f231efc426872290a7214c42a87dc9f1f0afc17747e1908e1f827c6c3ef08ae3e2e023840a9f1301442054f878bfa18b27c2c3b507a13e0e4018588908b0ebc1e9471b8e362112200c3e70801104e1f484129f031dcc704c84d0f7d38067c08e011c2e09bc7044e01850a09ec7004f819c06389c13a8e109eff0c2c6e54f7d843e08da7bdc06d01753de62fe862a9eef1cc43bb4f758d6615327b9c3250b9200ec11c40cf857e033c09a4f7182aa061a7b7c1a90afe0872772c3c91dc93db636786f49ed7162c1ea852f9012202c3d9447f83e6086223dc47b0a5e11fa7b4c5510b093d9e2798f2d0ed53d962b186f0831f1bbc37886b10bba16fa0c4c1890022063a061c227008a179419b82a704950306061800d01813d8e02884068e1f136424f850c8e1b002c387870c9ec3162c37d8f5f9d9220023aac8470ea93d762ec84049eb7172411b4f59827e017402b8f349e8b0fc47a24f5786be0c640c642eb819e0bac09a4f5586420eaa7a9c31906b93d3e1f78f4e9ea30fbc113805300513d3e20684af0815209e15f82ce8a0b2134413449b892a126c282854c9e9b336c2a64f4b9e8e20627a4c5e700a610223dec7ff0f793d1e42787749e8b13fc22184268efb055c1d547198e321df2068c1f701a13d0e11f80289e83127c24e82f48e431dc42c5872110193cfe33382f49e7b20042c542098ac2082279dc13305e93ce624f8d3c9e6f0afc17a4f359b6a127c711421b8b0207cc099821a9e5707c47954731907e1cc2799c1f104111d1e4168746904720fc4114f31909e1eea3f4c8550fd13cbe3a188028fe3202c3f84f2d8e361fb2792c1f11e493cae2b282089e53158c24947638aca1d8a793c7a1108e1d7a792c56704113c8e3dd884f10313c861868303146d3c7e1dc83bd17fd3c7678b86949e370afc1784f198bfe18aa331c2bf0cc6090416846359cb21b7471b46338c66169431a4f1790a6215441848378616022c6b7471d8e3a20da1c7c38f07b93c561c583dc9e270d94788c3a505f13c3e07d82089e1b08ac11683aa9e170afc1694f098db238da783c6650de53c1630c86969e071b5c72c475d8f5a1d0e428875c8e3f1c7c3a14f01857e08f477f848d05a13bfe11e82ce9dfb056c10c479f90a21e7a77dc3f307ea153277cc4d509c93bde26a84f29deb0c341ea4ef386323bc615f83aa9ddf057c0e54eed84b22f22775c4d30a993ba60bf82069dcf0e1c0f44ee583e6069c10c4ee38bc6102a770c7731dbf21343bf4edd9d8a0f5a76dc85f07a21ed639087b4901f1c2c40785a29dab3b5437d4ed9870e02940d581e89daf0ba476ac85b0f2b20e43ca479390aa1e4a769c15500513b460f9821a9d9f07bc18683b707aa084c766c7ab0ecf21543b34ecb90ba1dbe405876e9d9321544294ec787aa3b1642988550f551d8e0f880ff04111cf638f876287b31d74428873c840f07c410343d787b20e4c1eb4ec383da15541d781fe8b1f07bc2b783b7042116362c7852b0b193b0631f83a90a99) (ReplayFast.packedGroup 6 0x217288cc0f31e65445e1e0911586fa0f72889c1910d920d7a888c25905dd443e1e0838507c144360a1910b8e821db2884c057027a024a101c049031a07c4101854c9da701cc76951078bf6094a882cfa50d8d440e11b813f1f314406018813f1f32439a7acc0991eb2000287fc6a30c5d173e26f85cea1fb04dc7c950fb8bce113c205485580ea215287cc5f100ae1c8c76f8254908f176442350f7864a08ca7e7c6a31f9d431e02790c6a1eb15fc76850f3885218aa878c5e700a64242877d04f04d543b602785e50676092a875c04d080d43a609e8f92a1cf172411b50e58bce014c20650e387823c52870c5ef085e00c486fc5c9103943760168f92a1b700cc04c50d982b2136a2dac5b50b4e1b1a86bc5c90bd61a3484a8236a07f00b402b903ea1ab113c80a50d389fe10f4426481d903a025a868c5e700a64052867c495219b13ec27b854ca10f013484350cb8876102a864c5d908a2102a3fbc0511dc512a621f9014894b129425445f78bee1fda863c2a90bb6431619a824aa18317dc4044327864e4302861c5d70c5542de2fb802d027242da860c5d1047142fe1928bc088d311a431f50bd86320d7a85dc15508fd42e62fb8252a16f0b8c04b84f904a542d622d8632889318042248630a167180c31850b18c1e09aa7c8cf91012942be03780bea15b1d243b950ab80c2428a854c4eb0a3d429e01e832504713f7e230804505563f7a852c06504a9428e063813b1eb542862f2824aa13f0c641e3835ea13b14e4287444d8bb611343008630a137068c0ae509983423eb284bc27b05b62ed284acf471032187a289c5d90a25424e8348772a12309ac827824aa11f179c125508d87420b4a845c047080d074e03681d3017142262c0847ea10f122420350858be209fc12950838b061c1a787c5fb00d20b74787485585da2152840c3c906bd41fe1c283dca0fb0f041ef507b8b121e44401501380c6402416f9012a0f30c6419e50778c1a09aa83ac2df0ce941ce13b8ffaa0e30f141f1506f8bfa175434d862ca0db177c206506b87860f82834ce091f4d173e2e78402909f20e43c1859f109d419e2e38838a0cb0b6c12947118e22044a831c0470bb210227adc2db1eb541862ff8630a0bf0c6c0ae505d854a01bc05e505b8bfe406a388c7390e21410602385d9202940ee691854c9e270f1c78950298b02085a7fbcfe10b8e00f440c8f3108053fc63b382109fdf018416d85f104a53f862e3861e9f2b018c7ca4f0f9e1e3e9a7eec5df08113e7e07280289f2b3e9c2fd82db1e1d3e262bd8ed09edb15841054f5b82263f741294f0f8f921e1c12948558c1209aa428c5811da1213e8158674909b183c213484787de3e22415c061105520fe13e8f9e907317c47ca48158c0a410231ac6351cbd204e0ee8ff09023015c81d480b8d1640a2404c05b1fed1ffe0348fee8ffb0fa47f047fb843e3d6a3fcc5711ed907fe0f681fe842707bc10947b78aca3c3a11ac21f046908ee10f823a8467087c1194239843e08e2100c1ed040107ee0f681fa83fb07b40fe421183de0842107c1ef041d095e1108256849f0884127441987d21062129c22104a50946110825088370fa420d47718f6e1dc23b2c7b70ec91d663db87588e8b1edc3a2479d90161e723f2c80b10111f4e40587e48f53202c3e9475790161d5a38bc7a90e2d1cae3d4872a8e2b1ffc38a47c78ffe1f1a3a7c7ff0e9d1cce3ff87328fb720e43ed47d190721f423c6c8390f191d0641c87408f9f211c3e747a1908e1e823c5c8470f151e4642887908f1f21443c747d790a21f5a3d2c8550f491c4e41f87128e5f213c3974709909a1c222d1c8150b451fd640985a28fe720442d145378ffa14da3d3c7f90a6d1e963f985368f3b1fec29b47918fea14da1cec7a707391e3e3d2839c862f1e7418b42bd8f220af2389c78f0579002e389800a8e231c4400547098e12002a38ac71500151c5e38b800aa013018c8044fdb80f63f6a7eac1df1fa93fee0348ffa86c70fc41b14f9d84523e7282cc5cd046d056e1fa815a9f4f01a47d34f6f83e63dba7b9c2891ee53d8e1f78f629ebb0fbc7ae4f4580f63d12175c07505d508260f8820882bb07d40ae426b845209aa102c1f10409082e0f8820a8497089c125440787de101a206c3ef0819109e1f8842689b70fd426d421783e6085a10ec1f3043908560f9821488130fbc204502f8c1640ba7a4c3ef1e913c1e2b18f06a0af0e941d0835ca0ab00a42d8826aa0a7067c0145051818e044a7cac27b1f29112e22583f109fa0d8a247c5df091d413e1e38ef28f0f1ea43c3504d868e0eaa7cac22105ba1a347ca4f618ada3d827f5cfeb0c3d412e3a48816a093151c28a504790061f7e42887dea08b1d741e7504382b21532820cfed0da9100e1f3840284ab088412a503f8272025a81ec5ef082d3fa609580288fef08847f447ed89de14dc3f688470fed40ee2f88ff6a073171c2f5868d0c3d40de09f8096a06b1ac42f1809c903b1cac40e861ea0672074395502383b2408a805c4f90125141e283900aa0631e1c2d187a910293f6603d8fd8895312a42a6502f87e201ec284842690570b6c2fd8221205e20ac41f878304ad40be31b868b0ce920864278820a05b1cb40898735909a1cd2815c83f105540a62e584752021409e3bf830ea04b076c811c043017d)) (q (ReplayFast.packedGroup 6 0x218c64b8cff1f4640cc0fb81f51ea2089c65883f10052013c09f829107520e8c24f8f411eb21c8c3948edf0e92206c6ae8443244a336c02b88111a6e183c4268f4509d633e2912c68d2072304c16f8cd299f333b48078cf89abb357481c8d4e9993015c02c8cd71e8a33227acc02d1eb240fc04b81c119ae016491d8cc89f9f04fc01681f703ea3d441488d591a9a40e440d87291eb2025c0e0805b00b249046988cf519ce07247e74863992e33fc7d19033027e00b40fb81f51ea2089c14881f1244a49141f385c70946127466a80c700ae40fc39287231e621cbc76f8735080620440898d3105b21824135823f047a0384014818d19ce05940b888630e19489664b8cff1f4640cc09f9252a06707dc0fa8f5119fe32f465c9033244a3302819c1f703ea3d4465c80330b8e33fc148868d0bd640e481988171976382480352258066127465d922509464932901c44f247940ce67f8291093a330492785eb026e187c8199202a4a348ec67952199a9a43846905203a406025c0e08059247632b2658cc9719fe4944658813f195d32c690f869f0d0e33fc148854b0a8a14fc2a492191962494c81d90d71ab1494e0169224996332c465d90e180ba438290cd21f0d3e33fc14881f503ee3d449298cb9198232ec019903900ba4862929c1f703ea3d44343829124aa354c6ac85ef24a5495601681f703ea3d4434382910bd6494c7c98d4ca4a700b47f0881b0e52025c02e8d08a4a333fc64b82911a1a487c34f84c1249f127c2218cff07520e8c1d382f5249a289c51b920f0c1e21347a284fd06be0a6c167524d827a04fc654524b80d220e2924c0c70276404a923c28521cd491624e8d4ca487017420c524183ea07c40278186a47f18f47d04f9183ea07c40c347fd9f221ff291ec487080948ee0fa81f309fe06fa91cc245059d48de02d80591a560d44678523584da0a4c1458d39218a3472919c5df089e48c62438408a45f10a480a500d83ea07dc8064d459a8a18b2916c6a9216948ae3548632a4531754354845b0c5535163538d44a167176422a90b2a44f1dd404952258522481a911c0590386024a910c0c70276038a90fc3a905a54876684842b1a1d486e02e868f0b860a4421785ef10393f3e1a88d489a8f17f47e747999e8e1e62417c7c7105d347e67983511a8d33be0e481c31a3e0d446775219a066025a90bc56f23ad403e0e1900ea41307dc0f99208a42b0b7c09d830ea4270e8c1d38429085e35346a7884d0c1e3d1427e835ea4230fc4256520fa41e0b7c16d8d36a41f152c2a2853f0a92333c16e8f4ca41b0edc1e9520ba41609bc1418c9aa417346c13c8c98a413052c09a52078bde3e4a902c285212b42543fd52038132442402e8ca9093e32ea107c197041d4806054825f056d43c6307807d21e147fe12c8387056d47f6115822905dd47ee2aa912ca3f33c9402491cca3ef06cc0dc8028a3eb15b40f685550f2147ce2948510a3e30b1417a51ef8d861b142df51ed9ebe16228f5c08b028d47a61e4857f037611fa8f3c5af0b4a1b1a8f2c3c9034e085210bc57f0352085a8f1c57f035211fa8f0c3c9036e08528efc65909254776797858aa3b716340a18745101947662f187f7202a03ec10545438a8e150c28751d78e42084a8eacec90ece0efc8d682130cce040c25650498afa412425651d3878a1c1a8e8c25f06c1473e2b386f0a39b159c10351cb8ace3ba28e4c38704be0aba17bc57d084a12b2179c2f707420bca8bec573077e13542ab86c122f9471e12c8360a38b09648e1d05705e1470637c9125229b0db48a651bf8d9e3bda8dec5611dd146ee76286f8a33f157c8cf51b989b205728dbc3c3071d46d602180bca3671c0c88751b187160f828d7c671235b0efc2ba86faa3571b0430c86e4a3531f5c3ef91a788fa14d427251a588da03428d1c17f040946861e18f14a33f1c0c3784fed8b5e3fb235bc6b709b5467637091250df13cfe0818f3ea33719c437b519984b20bc28cbc70107c93cae07a8f2aa32b057c2725193872e0cb28c8c15f09c5463e0c88ef6a31b14c4272411988da04628c5c2651f81193e32b864f0b7d46261dc91618ae245828c3c6cf230b0ee437c518386d23e1283fc3c120fd44e678e86950a6644e4419518187060f728adc0f3040a05dc0be809f01623eb48ad517f89aa45f636784e510a61be2073c0f101cd45ee11e833ca2f3180c31551778ce21bea073c0e70051046608c80d0a2eb08f415751738bbe40528b8c6c922df06441b0516d84be0d6a8b5c55f0ddd45a62b08209040e012407481770051458e2af9162a2cf178c20447658eca1f9a8b2c7b51095458e37f913ea2c31b3c37c515f8ac244628adc0f3040a0b4c167817d22b5457616982cf22b7178412551598c320c2c34c5157847a454c8aac6e705a1454e11e833ea2a31c7434b514f81e63c928a6c6c10dc1452e2bb85190b35452603a8028a28f19c478e5145814a0ae28a1c519084a06b428851418af2166a89fc65b0de1446e153911aa27b03dc169513b824a3eda78ecf1d0df544e63eb847ca26f15ec77251358f2a0b9a899c3bf0df244c67658212a25f3dd4363512d82ce07fa895c3a505a144a61d082d0a24f1b84892c71b10b1448e1e183e2a2431584103511da23a11e288fc12105e944763ed8760a237011405f47f18fe2) (ReplayFast.packedGroup 6 0xea403e82ef0efe020464d40959a22028c92d920924b20b3414d807d0146496c92c82cd0536482403a925b0a961514256863d014609b41d3854924121a741a8809505220a0c69285e1059a0a6c00e800d1f42092c19b83530d710256051869d19ba33c469e8d41246e0a2c2f78d1d082e178416687c905361dfc65a872b001a00b404a92350386338a34ec69d05260a4469c469d99263502051c26d20de34a4166829b0146325c34e8d2d00ea01f4909469d9a8a09b42ea8d29059a1a743cb4d459a8a09b469482cd20de0a6c03d854b0a8a01cc25650a3a47a34aa6a2cd45074e0e8c30183649a5b428c6968d2aa14709e413e8d389a8b09b42ea90a29a53028c136920b0c0634a48998ca69a53028c905826d1a8a180c69491338baa44ca6a2c6030baa09b41418d44a417482c6958d1d04e632727c8c0511f21496e0518c96a4b333ec1458d0ea4af177c20250f3835e0792051d25719fa01bc0518cff05360b3487952578146340413b8cfe8147028c0ef8d0ca45712347d740a38146487e00680410535028e92b814d0536028c037826d2456487a92bc26d018202e422e845f00de34cc6ad827b1a7d13e61548448849f09e416d81c7221213e41274c958bc6325292ac04d09123eba929c3a903e207dc927c10100960b42926c42d082d49060a680410179489e0fa81f7045201f40144f998ba600fc7cc8f7c9ac33b7c127493f8aea084a34ec93f0d3a3582873cecd07a535861d483a3053601d4178806b192e01dc35492091aaa12e48738bb49aab0a6c0068d0f086210bc6a692331aa933766a0842f1a7924fe34e83a907461aa435582f50972489c66e84c1053600343bf893f192e49046b0493fa46201c406081df127d490621892411a7648cc69f52418522288416f8d62a44f0ea41d182f519fe332c6578d131a1e425c9248cfd216234226a7c4311a9d42c603e90b0a43f33fc687827b19f948269048d2b052234d2904c27904fe350234ec69d1a3142ae92387998f320c3a696c28d1a59409e16e90270bed428e354862c8eff0a6c67f8caf027604fc665806b192d0a6e14d924d07520a6c920877e927f353c6ad842b1aa91dfe90f829b246224fc1d4877f12af0aac167477f995e07dc0fa924f00520fc490f829b246224fc1368cff0a960ea42a283a3059e0a7415389570efe353469785ef00d2489c9188d2f0946428c669495787e234d46ab85fb00d2255c25190a319b1255e1f8854b075215141d192268eff0fc41d483a321560bc4904920f12ae10ac6988cd51ab23fbc346877f242942ae1f883a907461a7c25182ef24a610ac6988cd50be242aa929c3a3135e255c18183dd1309493e1d49244a463177c0238453246124fe1d4893f248b089c167493f87520a6c49f9241808a0b3a49fd24519fe07dc0fa8029127e16ac14d924d050a0a3c05f8cfb1a020e04125493f87e2490414d924d127e487690e8d04a49b117468652459a1e490614d921f0a960ea42a283a30baa1aa422f862f0bfa180c300922785e2482425651338d4e18b2879ccfb05023402873ccff19fa0b74689503399b20b6c69a500d9a360b6c666500b87520e8c0fb81f3026a12ac1784f79a44e43da7a8c38d055d352e2ea869b1ef13296301862c994715d48994ca1812e13e42fb4c9f80b6402c2fb4c9b829e288219ac1f503e2013c19a81dd0309324e1468d4a85370a6c6498d0e992b113c2024c93993e33fc90f83a903ea0e8c0fb85d50d520b3c1138f511926329465190e7194218b411f829f0052326c17882dd21e649244ab90331929328e806823f19453d467a88c9f0a9615149208601095949067a883a9193e0b3c90f86a90baa439c909523d996634dc6989249199d439e11381f503ee0fc42228029047e18ba7a8c3a9059e487c35485d51ea210a4319823f200f40343154cb9805a00cc65c4f51893e07dc0fa83a9059e3d4490f86a90baa327c67f8d051a1232bc019805d027e401c3e4872b012e09e41468cfd1a02180c87350079a26127c68485f5200d4896682842d1a11484e2a585450959439e151862ca06707dc0f984bb02693dde7bb80e29f9f3b842fb4ca3a16a328a7adcedf04a13d667708252996335542168d4e993f0a6c64f8d0e92df0ea41d1896e993f17f490f863d0d3e0ea416785e1074618b414f896f8946218e177868485370ea40fa81f710c60a6c4b58f51059d25ae24e896b086210bc922496b994210ac64f429b90c610a467f921f053625ac218842f12de1c3465c496f92de32c43868d529963127c148870d0d1a348466990e70f32485264cc9fb09822c824b7c70d1a9925ae14d8863085233fc90f8c93194a3264346828521ce1ddc3cd9215192a127c650842b193e1c362ef923c8537218c67f83a903ea0e8c0fb8f510536324c6528c9f0d1a10ac650849f192a0bd409d82df0e1a09b413d90b119351c360fb81f5044e0fc4014870d047e2ef2386c1f703ea089c1f88029098208fc510429b83ee07d47a8822719fe0ea41d18291086210bc65c8d531a9a04fc34685eb07e200a424f82f519a61c34063805705be13047ad8a211a5e0a6c909470d809e339409f802d1aa60ea40f883a305ea334c063805705be25bc5de8b2112d6090c5fe816302ce1c34392809290c733fc64b82911f4640cc016813f10c632c49038fce9963))) (q (q (ReplayFast.packedGroup 6 0x7cc0a48134866b000430083351a2111162e990a6887710ec4f3816913f910ee0b8816b13bd0fde30083358baa1aa4051c4450c55000604080951a220ea40f883a301460004214848f1022343c21784311a9e353419a800d00560124025896b19ca34846a9849f05ea17243468cd300ae04f416f8c9907ee024c64f87250e4634bc7a387490c1e213411c8f4509d6058c0cd8cf287ef07040e19250866b0fc404a8d11244e48ac6978149059a17c46698d2110120bb60188ee10ff50156113804b005100060008d0e8007177c02684168003028c6888003000200cc01883f705d90006001849d0146000c00083f1012a0154913804d0092012c69d8d530d1a1c2c09e849f19a5015605180030002015404a8d1107ee34bc395805b1a76334c09e8335012d0fde2ef90ca866b34ec90787be80ab34442468095001a015403e80771f5e04dc21d80971a5e43e466940018006028c04a8d1107ee000419a800d00aa01dc24e922b026e0b3404b8f991a3a40343df43358006127400085c707ee000c1f880a3010202541d483a305e21cd46958d4300b620fc02582b31a7e110c24f8335176920fe688809503ea07dc9158029026e089c7cc8d1c8e6b1cac907873500ae1efc3ffc13d012d1efe39187291dbe206c8428c9a8e6b333c39a805b10711cae0a4900a8003000c1f880a3244e01240008cff027a1cac24f8cc68e5712741f892270096183c2e38095027a1cd43df85eb0d1a206440d8ff71e8e1ca43958099093e3322000c0a300060fc4913804b0092171c04a80010ffe338c81c849d19d91ffe04a800307e2489c05180490096171c00087ff0e4a1c8c7988f470e92100c24e83f1244e012c2e3872b009202041d481f1074620fc17a90b105720e1c1a8884f1a3a34fc11c844302e229ea427c60f199201f41fb90391aba33e422184eb109920fe20781030e6a40e479c47ff87e2489c024804b0b8e0004307809700ae332425587bf8e6a40e467f47358a96151429f8549093e3d32000c00d1032206c7988f470e52100c04b800100b207043958cdf247633a2395c49119dd1c2e6908ce50b92354c2f5861f1032206c7a387291ee6488c68f449182d608e2176c2cd1a41000e0518d1100060bb4015803300621c2c2488d048e170b348368d2085db3444176870b026e48aa385c2ed0f7e0254688922b0292335416680571a46025c3ba87fa882f124420642ed8096003404a80f105da3d1c3fd8cfa85db0bb43e0903d1a110bb60fb81f300ba016c02b8d3119aa0bb409a40038146344400181370e1634f402e922b005617bc04a804b082e3472385c137012a3444395805d0bde1c2c915802b0096349c20bc7fb1f02105a385c5ef012a3444346870b091a3ebc015804d009634842e490948e1717bc02e80950e1640e2395c0951a22356491592550056012c6a68d2320723d2c3fd4003814602540f8872b04521cd400187bf1ab217ac34687ff2072206c3948097000201640e08cf506a235240e48ff319cd1ffe04a8d1103ea07dc6a683ef009a00a441f805521bd1efe04a9206800708a404a8d1103ea07dc0158003006600c43ff868d107e404c3df807500520fbc1669218907f152c2a2853f0a920b3481d47ff859a349a3dfc2cd19991cd605180951a221efc649472b81460254688872b0be21cd469e8f930f7f00c41668d1c8e6b1cac68985f100b6025416e868d109e17da395c0a3012a34446958d311a6e1a3487082cd1a35028e04a8d1105361dfc006805501461cac03a87bf1aaa1cd46958cb3005a025c394881b193648cc6994735812a0a6c39580750f7e34440518d550ffe01cc02a877f0be2328465c802d005e32d465d8cad0e6a3304655924b107e171465b9035198532862f8829b00aa1dfc04a80970e463b7c8428ca105ba3e4c69e4ca1812a17c43bf8f931ab11ffe14d80550efe350465f8d351abe00b465047bf89461caa39accbf195a32cc662842f0ffd1cae051829b00aa1dfc04a8d111f461cac6ab8d3d19aa32ec06387bf207e1c8c76f87351fde34c408982d905be356468885e10536007431e8fa10d3e3fb23dfc42908621a746a6472b853601543bf809519a210bc2f790dd0bde10bc04a8ca90f7e1caa66cc5c70801334614d8055001a1dfc04a8d111a8232fc66c802d19a2025c3918edf19ba33dc03c8d350bf6202266ecd111a82336465f829b001a33449248d5f0efe028c040819100fe182466e82d90d3e3f1266ecd11001a334402a8095005a025c391873520a1336e13282ee99a310bc2168d5b24663542657cccd2012349a649ccdd1a7a35046a185eb1f25028e0518fa2887710ec8b948119a8210c469d433585c63342051c29b00ee01f403d80550efe020404a8d1101460adc24e8c93066a350c69d8d2b19a2350465a8431216d0cd604a83351022336c66c8ccf20ce334a408c72b0e461ca476f881b193620448608d5e993734d469b90391a5d324e21d869c866b025468884290d3a32e464d8c930862353c6978cf3066a204467287850e52488a649ccb919ee34d48198c92993733642188cd2992735846ad8723066a488c675472ba07e32ba051c0a31a8232d414d807719a201f46958055012a344439590b7093a350a395c429086234ec34ec4871e91028e14d807700fa0254051849d241d028e1d1829b00ee) (ReplayFast.packedGroup 6 0x43861c090f2858f0b1c31f48299052437e4108646a1bb0ddc58750d7857e455a869cf450e153ff67fe870aa197090c19e50c18c32389a85bc5591a85429e12c883ea14707cc0d3883f07920eac1af860d05861a9c1355097826e34ec7b29095847a196c842cfb3102242060c0833c9ecb19647b2506d875e1c2a7acc0651eb1419e5dd810d16cd34a6694885ea0cb06b42108510a0c70fe423d47bf873e0e943df5053997641467658210a07f32ec8898210a07714ec2a38492a06b0ddc1eb50338f5a0f5279fd1ad1e7e24fa80ec1a90c15404e1cf833ca01b33fc827500b9ab638c2803c2c3075535162ba8d449fef06948294ff380d602f26a6c0ff1a993fbe1d5833d048a3eb27e1c12f1f853fa618887a29f530eec1094fa382623fa27ccc1f506363bc26a9c12d1aa53e4e12281810689349e08683bb1a4d3e1658f870b18313e061228fb08c530c641808d3b12d218a411e9201067a3d9e0bd818300513d361d282f09e8b1d741ea4f39834e182a747cecd07a934b63148d2c9ac73b341094d6186ee0de45534d5f876a0edc5bb4d5d86f22ada6adc301061a309a6acc0492039355e2a78efa9aab0e9419f4d53824e00a2162c5ad0b560e941628341067e013c0bc80289aa30fcc90847578eae1eca4ecc9d913ba16fa31fc46b0c7d353e8a887b09a9b1594105471f8e3e1eca6a5c24d052d352618e83aa9a8b04341094d43969e1c2c6414d418cf60d0a69fc3ab1e1a0b0c2df4d3d97c21c2c5874d3b860e0c045dd4d3981a6051a69bc24505ad34d668c904e86630b4419883aa9a670c041868d31184e08f467b4d31860e0c345f74d2f9ffe3a3a696c259016e0ada695c2c308d134a63da83d29a4f15cc1094d25876e084a691c7ad1a431d0c3854d1f81fe0b4a68ec0ff1e15346e1e483aa9a2708f4408833c9a230dd41eb4d098632454a33dc3a505a919de33b867b0b7d33f618c908099f708f415c4cf9848e33de15f82d08cfb107428846798cf219f42df4cf58506440a679ccb122b5327e13c8c9e849f016c1274cf18aa21392677c285220132d62f18cb499db0ef48bb4ce980ba4932673c0a52391083e2b9820e99cb00bc9114ce38ac6477a66fc3b12259337601d90f699af0a1486b4cd585164382669c06120c90c5e1128316857b088c15e471384461c4a65dc575197512a603884a899a301a488345cf807a173a03dc07b21a5333e13d8fee999b0f147c44ccb8d1617d416f86370ce91ede0f887b68c171604305448d8bc61232664c3f1244d21362b386ee88b31164831465f80fa2132328c1f10de6197c328854d09ae16fa662c3bf0ece3b246624cc7878a478a662c5751976084436481910a1d330e12e8f1a9983155465fc3b10b123cbc8fd4cbd9e92123c1674cbb877e1be265cc2591f8132de2b883b90d9e46ec6554cb5880a15948ec470b8ab61c2a305c3cb02660872281c60b0a06109a659c56d0b111efe18d87be996303cc8d14caf84ba19f478d4cad8ad615542c44cab86f20f5a654c1bb205132867b38210993b15cc0cb821099370c0c7c24c998ade162c7b088010cce1d9c7db81030425324e2338f070cca3ca416b85e300a63d3a4efc70107c525be2c0896b82463b424abc5891ebe1be2431c3c72221213e1dc867106063c7241fc1a707920d6a408c3a5101308f416847bf85e20bd406591488e9344ac19f473596620374629472b8cca3d92385c0dd04011a6e2a9858a8b3b0c0c1808a5e890b119c242854c8a97016c84244a9888e4902246c0510819118601f85d30805105e2ec84a880ab07d40fb805484a7177c9014001800234320a4c62b01450006246800100e2487c14d854b1a21028e05d80bd03be0ac2000c001192e487c1298149014634441d483a32462152c20b829b00de01ac177859d08c233fa2cec06b19951186037921d19fa425c16d80a1146d094e0518d0e8293117424640a38002028c2308c96814734442ea80a322f234446a580a3000202541d483a305e20524129848d00d6483c2ce869b014218ca34dc77f0752255c510459d9a22094c006848d0a970534915448d8002325a19ac03f0ba63df2129cd110e16344405185d5200d05262a58545193a12342a5854500d612b2051c6a91a210006688814901460cd400082532449105e09b922b0efd028e68880010baa1aa420b86010145105e68480010b3a00b40178417197232ac7fc8cbc882f344400081490b3a00c401985d50d36105c690469b859a34422cec1490d363444915805d012a04dc04b87251e8e34447c9859d059a3df467d46a7803a3ea234dcd1100020a6c353863d0d3617f4395807512dd1cae2fe863d0d360ea41d1886320de0a7c7d146a780ba02543bf80970e46382476f8cff1a2200042ea872b0e6a180c7c9859d0bea33048818caf053e18b43538d628e6b103c851920f220d1cae02e877f012e1c8c76f829b00ea344c2fb8cfc84a711448b9414999fe343468880010292180c914414984a60cd46888001012a1cd4006829b009a34bc698842d005634dc0a485f521d2333a129c335001a0a6c0268001012a3444126805b0e5632c439a8149241e1d243918edf0bee094c2fd8d588e9300ac04b813d19ad1cd6354863d0bfa25ba395c24d066a3444000870b801a152c2a292290bfa1236256814987520e8c178829b03ee)) (q (ReplayFast.packedGroup 6 0x2ce41318f0722a60d14630831d02be156c06e925118ce1d843ed8fef0c821984329847b0b7e0fe462c80b70c460ae27f7d11704c63c1c146838d026e42547f74263a22e11a459c8263222e11a43328c6101ba190463385590d7646ec0af9251234f1d843af87db0fc2469a8ddc28d071a421611e907884c70a3411e908519ee1cac88b82630e0d32862b98ca084c7445c2348993132e0a341c6823d102243dc19e82d101fa05e41d082c31f5a055413191eea10b0a3409b838d047a421289cc83d0d2d42de18283bd0ce244e2806cacf201a2ce27f7c7070dd93e8638386f09a0315646804d43a3d22d4a698c3af216e350a20fcfb9001a3ec2146c41f0f7e0a322cfcd310b3d0a3620f82bf051a0f1c198459f97a20c2c637441f883e196c88b8707222e34ec718441f851a107c2b391cd06721bca20fd1171a763fbc14683672376107c78386f31c5a153c1eb87ad0f5e1d0c3aa8d43161e2d3c541808b1c4a35bc0e7852908ae137c710441fa22e34ec1468fef1c520c8c09b83390d861b1419b8dcb05a2380c16b803b04560b0c2e6823b0ee61ddc76f8e091046167c343841f0e0e497220fc015008247bc6b785e91c4a14a4291842909d6107c9218e228b3f38a470185cd05a20b0c16b859f0c8e11bc2d086371f6638ac00a80411f4235bc708827300b609528ddcfef051a445c09b8bd1159e2ce40458d6f23763c1c63080dd18ce367c0b4921f008249646e551bb8672372c806c16918cd3fbe1c0828c9edf069481441d383a6487c03783649a870ebc6a181ff0e1605a45704d618ab20ebc680c16903fd0a3688b81371ede46ec7f79237209e40346808c97051a35845e85237857e48dc933c06b00de0bba7f7d1bb1ede445c234899713263fba8ddc3c71edd3fbe18c91bb0356462a7b7d1171a763dbc7f78e1f08d23582199c3a506660b42932c2d70676082a7b7d1171a76387c7b792639ac22f441bd8ace9edf445c69d8e1f07920ecc23491cb17a2301c5c88b39021a35143b4876d0e861d043ca8f6f18c24986395925f89661c1a7b7c70b01ba0e547b74d3b9a762f4417e8c0686630cc4168853f066e1bca92ec72b239e1bb419b8fb2a4b7361474482731cf9496600c81869d2718243424e859d0a0b8c74952558d8a198437650538d920644829525181ba07f2926c2fd0616309a068c0e901a148f67e19028a4771b3c651463f8c9e18fc2df523989aa3282828c3bf0aea41448d64d819b2e0a146c05237a43e48da765c3bf1d9548de91c80b8a46b0c641ad522b8a520fe4757522788fe01cc7685225830603e410252239c2236d41718e2a843307cc10c8214a43f010405c521d8a7214f42565219860a0bf45f75099819e3ee41695097874a0b3a7f7c15507ba301c4cb813717a20bf467f831907563fbc1af860d04d601d48f08db5021a2e427f7ce1f063201e413586031c4e0a241498e031ade091484c909682ab0f746038993132e3fbc11e82af05620c641ae835b22a60cf42ff815500da1ac42eb8043005216fc0fb9006a427010405d4fef87ba265c09b8bd105fa387c67f8e1104fa0c641ad8d6f00da425c0d08feea4233b2437b520f80d602f4905c00f0269482626d854ca40f0ef48b0509780da425c05c5203863248060d3883f06be183413580750429425e1229096a3bf09140c1833ca3b30eec8a851c980820b3a8ddc137209e3e640fb80010efe00a432080fd24a53fbe1d58fef03023eb28bbc073019d3b2e15f82ef1e36040c3338ecb127d1d261238748a2db099c178515b8cce3cee15f83cb1e7545463388d451d973b2c8d65149836e45b28a2c57119d9250615f89409de30f2c7784cf98cae33e24a0c3cb128144b607c82cea257064423f5111811a073a883c6c903220d92881c0790a21435e8f48aeaa12f010c19e41558636055419e4469a39611a27e0c2bf0cb61bcc19b82d09edf050413e82e4928319fc79d464b8d9232ea234c3b90c960c1c2348367071a34ec6988b0f057e196c1d782d107a60cdc3d68f070e8634f2234c64b08d2356c69987bf8c82000482744698c9611a469a909688d3196c09b8469212a34ec15f8f0b05a2012c7b744698cb60c047838469047a204487b82d1067a435c07e80ed04560b0c0bc896923de00a4310914488d33c1c36286c30cb60c1c1dc8d3b128a2c3c4a08be7057e3c2c33c83af0ab211a416880d300961efc10091ef0eb63b248b08beb035e099c7e050ef9f863b42325c3810c9619363838e308c9719340c081370cb6192c15f82d11e160cec7838f6f9f5e413a325c65b0c9a06040bc815f0772192c11e90f719ce0b440698fad220623ea325c64d0632196c0af84b31ede192c0f981a7107e0f241af82290756183416190ef003a01d48f7821d214714e43794f6f86320ee41eb87ab0f5a1d9c76487431ede0ebc58f91611a8a2d4c580857f035220fc1e4821d06be01d4369826a9edf0c647c28d4522c23dbc36186c521462e8c3858b009edf0c6419f86f3048e153c0ff8b0116a620fc1e490a31ede01d42d7826aa2070ebc7a281fa9ffb15640ff464da01a0c6419e823d06821b1436190a30c9a1c1c395864b1c3d193670f84b30c970ddc1dc8b0f17762d9c5f083af1ffa35122cfc64d0b3e192a880c7071c81204632d8810a1f315f432f467b8cf60cf287bc23d05ad) (q (ReplayFast.packedGroup 6 0x4bb43ad52cd8cca4a4478349298cb64a443764663902a350c97b82bf02aa218c97c92fb0cce2c045c28929125a2e441d883b9259a0f4c3d587ad1d921d0c37d870b0ad22e8c0988662a5fb0c841ae52fb84b20f1c76552f984b20f1c78d527d877249f2223c44701754bde10d8814a5e7007c0088100a5870fe421946638cc61994783856308ce06dc78592c319ed4bb63b38ec91e7d4b0e02a8f74a0cf04cc7db4f858322182a40ac155102a3e145878bc51776419c5b383b1077a24fc3b387ab25862f4469d83d4a5872c3c0aa8bc507622d9c833893f0ed21d0c69e8bbb0e561c048a88bee82870c140a14f85902a05547c28b2d163e2c041de91d91a8a2d5c3b387ab25862ce4974c3ad25ad3e160aa92e917f60ec46a18c0725ae1eb43a192611f094ba60aa83bd25d235143b387ab1a864bb49798c3106024bd61d783d4a5e735143b387ab0ed21d0c1d8870b09664b5c63052ed9a8a1da43a181550e0e1cac8a892eb18de31441d6870aa5d7476464552e9902a05545c283b11a862e4496b87ad0e864a645d44d438782460240ac81502aa350c58f8bfb180e0ebc96b83b90f563b248b091e91845350e40a92eb0e0e0ef4974830102aa12cc6a18b2d21a6310a6a1c301075a0f543d587ad1d921d0c9038d430e164bb2974c155167230c41d884b325d14bae40a81550e564bac58f8bfb180e3064978c3b11a47348c96b52eb902a4bac9738b38a5d70ef4395815525d630c462192ef8602434e1d790d2a5d70ef439583b125d60c041ea87ab0f5a3b243a1870b240e4bb68f48c86a5d70ec439592e998c21c2c3ad8ec9240e47a463552e7860238c2972c16b169d4b8e1b5862319bd4b86113822905614b7e1e486711ce216042518ed0902b4b645dd83c507c61c045f7921923d219c45f58e2b0d9e20547174f2782e23c9a96ec18902d2373296dc04102014b661e29180a53b4a743d552d787724aba96ac7ab25a73b248b052d1997624fc8d682110d92040c333819125654b3e1b68373159d4b361b68b90a597215c8b052c987864602963c66705e14b1635a86c6a5871c0495546138c261a5a960c4d509c54afe618837915854af636084e4a57705c457352b9878a277a95bc167256b06246e552b384b23c4a8e1c3c704b20e0c959876f10ba32ec8d686c90cce470a959c383077e15d449f821102060644958c863074a32e294dc3c725354abe1b683d2a55b0c7c65c52ab87060f92954c3c507b94a9e12682e68e2f058c0b68716a54b0c7c1d552a3857e3c2c16892a180964a7e2ed824aa53b1d9c49f529b8ece3b2481f83a51e7d4a661d8855902e207fa79fc3bf1e7d4a5e0218184a11f014c847432b8ebe1e841954f279e4e0cb294ac011003202e2949d1d918a14a4616982d1249b012c8505219a43249345dd528f8096012419e528d8a4638927f7cfef0f554a2e1e189dea513160477d5287895a107426850a7871a429a942c00d030d4a0e00a91ef21030d04027833e8487090c84052818aea0efc108493f877e24fa93fc66702060bca93ecd290df549ee115822905e149e6132918b00e60bca8f8cfa323e149de38e8692a26346b41df8575226106de34086830b7d06c60db81b10051429e18c90a6a3e30bcc8f88265005149d6024804b068949ce3df884ca4e31904376526f8fe213ba936c4d90a99432e0c190caa1df160477d90eea4d71eac655526987820f7292ec76b0eaa072a92cc6bb02be3be24ddc9bb137e00a281fc575077e1d9c764903ea4730cf42f28340a46f1b2428a521f897214a28a4c3c92291346e18c8d1aa377057c8e651a78ae648e28c6c24d056d44060868ca2a12b442c0a0500d90ba1dbc64e4fef9d9232ea78ac1bb24693b961dc83d49daf0dec04581ce9c5319c41de8ed719d935662ac8d589abb0ef433882e89ab305a42744d338eb61d7c76487e1231a1bea698c3c51da1342630b8698932716047724811878a3c52131c3bd0ece35120aac26302aa213488b86298ace1bcc32d870682ab0554131828d83e2413a0aac2630ec6098c3df8155222e0a346ad864c8c430de4466428d82aa1aec131828d047a445c6338c0718c231bc2ab830506320cf40af8707239e0ef433886410d2a3c7441985310fbe13920aac2630f7e0a3411e865b04c6473c343826d064605547148e030b9a08d43bb88230c8e18dc3528e2a82ab18840aa828d0cb643dc131823d05a208ac07483010c5235742948e3682ab098c0aa87bf867247320aac65b02a918868e58263851a0dfc1318d090519130e18683d688d30c34718426384c61efc234426388d21b9c32d911704c6402c59c426388d2199432d86410d76098c88b84c31ab634c2261cc67201a31842ac925101ba469a234c28d06fe0a3411e8cf708d21cac09b911704c61c1c11e881121ee0cf416880fd1ab208ac1618027003247bc31082b9098602ea0aad1171326265c146823d19ee0b441d082c302aa09848f74469851a0dfc23446238eba0f4a234c623026e445c131828d08d234cc6988a8306f24402698c263075e34c43a187ad07ae0f541da8d5c8c471aec09b911704c60a3459c8c67201a3184603855924a203743b0875f0e821f8477c862318de0dfc234462398d60c140a1810d23d22e42234c23d102243dc19e80491f65098e146823d222e11a41c689971326) (ReplayFast.packedGroup 6 0x9c61388e88a72b01ac05d5037805a09e481b409780b609e404b482f905e332a9c9c03f04754e462b7858b1ebe32ea9c7d32723694e36037826aa50b0064942538b8e061bba9c4c70307c54a7694e83d6a70f1b641e94f658e023d929c2c58d0a5e4b5a9c1cf5f0b194e061df9160a55f0eb4957537f8c3238e29bec56b0b114dee1d881fea4a30ef44ab51fb8ab64942696c3871a5906861c381a08d030ec48fd42c78d020b1a1d4c3a9000219041694c99877e3262328c5670ca147562ba91d4a2ff15c48bf51c1877247029bbc3af26ed1d262eb874880ef130403b537981ee324a82ac22920a94dde3118200a13705e484d40778d4a01da9bac56f0b12200476491aca683043499752798fca32ca6ccc3b7193901de03b8d99108b160c90f4077870201da162c3b7108901de3568cfb0b06472c6cc8077096612e4355851f058a4d040d781e106761bcc90e90b109fa0d82162c57d1aa20bcc163822906320f1c0d7835f0da61b4493c82f523de0b142df537385be24fa7d4c10d1f514cb621e85269b3f160c2944d998d4a01dc3568d9f19f636626cfc6a50d5a01dc1bf8d999a1a35dc6de8e5d1cb2389482782df052204f4510450d8afa14322a0c541265935a62b791dc9acb367c6b28d69027e36626c4c567239a0cec3794bdd8aa615445ee4d879b0e10ac6c44ea79d4a10b47534d419a82101a31fc5bf058618fa9b8c12f1b214dbe1d78f6a9b2336346c88d92a6db169421353678ada46129adc39f067d4d1e2b683b91ed54cc62c6852f07ad49d60ac8186a49f089c9b74f8185a23e041694feb8ace1bca03bc6a500ed3e4e1dc8f609e6b49d47d84ead80ea4d6a13fcd6f1c4e09fc7084d1b83e6346a03bc7010966196c25c807723963ab49a38eb50d5a3cd275ac12b057e493c7854ead932601da755c2451f260ccc19e4183875e0802097ceab1d5a10b475a40778b06196c25c86870a5204bc03b86ad093e4cc4065936680ef196c343856703064734379833b05a2033c03b86ad1fd504be2c1865b03e61604094812f26da159c8e686f31df63d9c19d936f84560b429b6c4b90a521a1c356849f26cd4dae3a187ad26d30ee41e95367a6623fac0268100a6cb3aac6c68d9188563642755c42f08623aaa9b1c5530aa231729b0c5530aa230529afc64100013c8e7f08f2319b14d761dc8916a137136484d535ba0ee42f29acc5530aa229829abc1af24694d567a484051ec6178c1a241838306101a3e9c7d30f654d4e2aa85530aa22d126a0c0531a814d462a98551136548268f786f292af15b44ab418383060134102431d8aaa1544502431b86360c74904534f877e485a9a6c3bb0e414d261139348a1370c6c84d534185ae0b447d983a5251d4cfe94781009e6b163440687b510061d0c40087670206003c7f9934d26664d047138d6f1e6a0f5c2178293267d4d362b7821307260edc1dd8c01162a1c2c51a400f801e003409a533fa67e2c245ea80dd144d4d2e9a5934d060e0bf45ff534d94a20bec51b534b944e2ed41808bc8a69308a4157503585f640d26b2c13d027635929a3d0f7047a33dc20f4feb9c9e38946bb8e5b1cba396472285f5085e33a42e182911fd54d16038804501791c862b787210421358e1db8d62a68701147f953419716284c57b80dd23b54cfe8ed8a26a67b06040bc8fc29a8301340288d40a6770e348a95339884e16bc26d533780e601d491a53358c3a1b927a8c23d1ea14cce99a933306020c1c5ac5335941e284c17d8a0ca6672db417e8b5ca663393c6bb8e251b4e396c72c802d027e486a997c3bb242d475e2b783b723ad4cb62a384aca657023421a4f3f9d921d9c15f83c71e7d4ca60918216a64f0064006818ca64b048c8f24edb87723b6c8b053238b7616ac363496f879225ba98ec19707764c7293bd27710b54c861e083e29f7b3e1c2fe8fbc9e4f1b04793531f832e4c7692e8c9c92d716041e2896aa637156c66f5319835609941b0531787560d1c17753138cde4c4c2df520b80d6482c05d512d847e44b2967c0f902fa081295fd2cf257d367e6cf8d6f027236d298ac0450171007e00f801902694c4e353802302694c4609882f2a61347340bb930923c94ab60f681ef160106860d092aca61f45143678619224b449437152198b0244aa885c1ad00d607a269ccd391e49198e086910a8b3f4864331859f1c6148663318e3122464862986c51b0cf94b961e29088a217442c0a14d45877a3512938c16725c9414e0698f24a0171aec938466384da414c331900b057e473c42685dd03e24be41e38f0d07560c8423489dd036d402e8059052a6170eb41965309a3f2354a818c1bb0c150946110903104a13dbe7e18f6f0051414e829866325bf196c8e752c582d63be2829d053255631bc5c891d925f6301a806c3bf201a4582943c57d250d41c68e691f90315414e331907102aa473c42685dd03e20f2482982bf258a0eaa829cc6f25be301a7f6cfed0d8d3bf61e38259077e15d465c905306b91ede2c081f11e1a15943db84671dfa43ba983c259070e20fa982c1711ba14c0e03a8fb89e4f0ec479392988cdf008400d81348c2719bc3095301893e38d297fc0d3059d34f6117864105ad0cae1d881670656337a40ac0490309198e40a82bf02aa198c5878bc50762086c5b392cd1a7a1d6c1e392eca5ef))))) (q (q (q (ReplayFast.packedGroup 6 0x540138023003a26ec2ad81ff0e861eb43af87e10eb63b2426689ab07f213a4271853107724e1c8c244cd899a1882650c12f099a26aa4eed2990ecb1d94272496991f627644cb83cf11f627644cb8621002a008c44f830112d20afc395865b02020b4a4e8c529025d24b66508ea71b15188631088fb13ba27449df892d0d9e472c4e5897b26464f6a496c62111f64f2c2c088cd13ba2744806892c9bb31b2485e49dd8c4223ec2be93ca928b19c4715462193ba075c1f983ef13b2265c1d78621128a4ee444f836d1bb21eb43a181ff03f61c2c2a780d3137e33ae3328492928b27644cb83af03ae009c00e8015004633ac181830912d2251405880f71376156c0ff87430f5a37641b682591ea225ea675c9d9132e0ebc67583d707aa0ddc1b683b5076e25144bd8969214e24b2675c9d9132e0ebc0eb87ad0e8607fc2ac89ca8c4327744ec8997075e23343108dd90f5a1d0c6754dd999360f4c90683d712d20ecc496830d0612227c4a2812104b23e3a675c9d9132e0ebc68089ca93b3445c0fc8027002a06344ec8ceb222e25ec0eb85b10b56007400a8383128a092c1358de12646378c6ee826f1bb13796380913e9bc31b044e549d9a32e16ec2d585b10b6e27646758969222e25ec0fc81d7004e0054342867120fe23340c283731bc9376e15f834a99d733ac9904dd78cb633da675d117259207e44a285ab002a092c2db85b10b761c044ec862d1f5618640eb8027002a0e140c28dd719d6378415f826f0696376a0ebc1d7237637e2724c38907c938e60af82069c3345943724e0b87724b526fccfcf11f5361e1be907c9943361c21784311d41075e7948eb1132e4f340af81d71bf207840c88e0b1356146c4e889cb09aa069c49683b70d9e3282705c429035e147a6fcc5b10b5602cc05889ab128a18c430e83771c711ff672184ed1c95075e0eb838112f5075e9e681df03ae3ca409b81c10b560fc400a85bb0646392421489cb0d8e0e1c36081731af6394c6fc894504961ff47058e7304e60d4c70c4e4983be39244d553dd885a35e2724c3230b5616ec4e586c70d820fc41f78d7b1c92394a9edc6c11ce54f663608e2ca7af18746bc53d58b024f4c1db892c9c9310b472453d38afa274496ac3ad25aa4b5a9e8c7070b3d3ac675893cf8e02443a758ceb11e5346ec9e84eb181ee26fc8dd88fb0b7616ac2d885b713b2272c0b8897b234225a43428671097616ec2d585b10b6e27641f789ab0c560fe430b8eb081ef0fcc1f7866501ee3ca29e6c15f13964f344bd8171239a23ea9e6c12f135616c42d583f107de472c9e793d1071a4f329e8d3d111f54f3e47d812f1356057c9e793d1a77205c44e553cf816607aa9e6c4cd016618b423153cb83e2159c77d536586320df41a0522986320df41e0835a85030fc472b8281085639a2895cf2f0b1943d630c86e29f9f272c0b488cc9f5f26cc0b488c29d770ee44ab4e8d83221b242884e8ba25613ca743d1ad10e526be00e80151f5e0a6a443c12f1d0e12dc4c283b9097a26bc25f8887061a0fc41f9922903e615140f8891b11da0ebc1ea91d50f553a1e38193ca9d0324cc08689709cf70a141378e8a9b8f0f1487a4d9387420b3a6c8c3c31f1d17362e68f7c825f3f3c6c8812f26ca0aac7408d931d0e01a473d8fcf1b2209b41f78eaf066a4e943b98dc71dbe17dc75d4e879f9e04bc6c89365054a3a3273dcd91025e4d941528d9304da3a1c73d87731dbe3fea73dc3ef1b2204bc9b28e97055639ec9cbc26d06693f3e7e793659cb2364c21583ef1c89364e1f88e4e9b230fc472784290b6216ac31883ef1cb210ac722412f87de0fc46c8812f085216c42d5862b07de0fc46c8812f0d5a4e5a6c8cd9326ca1ab46c8536587de0fc49cb4d9187e20fbc6c84d938b5616c421483ef07e24d943158d92a797157c8a053c986760b5a9e3ce451c9e10b46bb504da45241346865229a4520fcc1fa8593278b165c2a65229a09a398a140c4290b6216ac1f88281278a395a140d3c7085210b47e78e631afe16ac2d88e310c6218ac914826d055a0aac15286a31cda39047078e1d1ce2172c1404fcf885216c42d593c4850300fc0348fcf05014f1e21485b10b560fbc72693c58d5a18aa9e1c1691b9d4d5e1c093569aa3186c185808f0d2e051433381031aa14f0611182250f1d447606e911ca77f16c42dd86d4a77b1d7c3f084e2a7770ddc9bb53b9913e05544bd504d8b3234642c885951df50d2e1a5904ca04701bc81150378272024a02cc059206d4ede2e4861ea06f00c40e38287013124de9a489369f2f016c81b8f9700711ff602c87fca76b38946bb813d1b7900e62e580389fc71734140419983323f8c20d53b3807e100a9c5c55f27150a061408f7ca1e3014c66490f0a763115486853a783be02fa01cc039274d4ebe02e802f0392026204dc09b0b9d431602790c4a1ff17f487f53ad84421abc2d182578f0e095a9d5c60d0da94ea62e384311ffd409e3459026a74f11d420050db8862436a9d2c5fb04de334c9d1cee106694e8603782a101794e7e0378045053a02f29cec55119650ba61da830307aa0e54174539b8ce23d829ccc57b078a11fa11dc03b0ba208ea0bac1c502a600f40ba524d866e49329cbd3971d6d0e8e1d383a306b53aee2518eba8e63334c91087310f054e5e6ca842d1d5d) (ReplayFast.packedGroup 6 0x44ec48541bf81ee41340eb856d0b162004764809d0b6e33b40df45b781ee413464c81d6837f1d9c1f883f3116a0efc8ea8c9d025f15f44b140f7803a41340eb854f0aaa154c88c80f711e10276097801d013a41340eb854f0aaa4464480412f813a008c49983bf209a075c2b7828107e2162c7b088010ece3b2410982111976040c0c886c91f6e25c416f904913aa13b4711402392d6007682681d7037e008c4468553003a027445382810ada162c4008ec919da419c43c4023803a07cc2b19288803b06fc439809d114e41340eb801d063a0efc011401d825e0072011cc99273621e200ed04d03ae06fc446855310e6007401185b7193204d22dbd04d03ae06fc4468553013a229c1408fb710f20eec9cd45b1900216322b4c3930401124e18283bd228d083e2aa8ef4837f41fc0df904d03ae0fcc1f7820f0a9e154c24985690afa16c407f8cea8b63247c461900d137115a62a78d22892741340eb87630b02362a107c1bf0c42027482681d70502083c7db81030ada15a440088070ece1d0424988af12664be4482830b011605122b4d04d0b16075a249c2810f923eda107c09d209a075c14085b70b6216ac1f883f30b764c4c25685690afa235465988010ece3b24249820f021a40344b1420f841e2742249c09d209a075c6f1890a837f23ec0df809d209a075c1f983ef0a9e233475086651e0e124c15f8fab2592236692682d0837f41340eb88fb0ada41fc0df8957077e22bc46c9117197e244247dd04d03ae06fc83f828107e20fcc0f98581095a04cc77d854f0ac61634401874324a2255c472895912be0e4c69041bf8b6216dc78285bb0b56260498986c920fe027414083f1004e00741f988d511f612b42be81bf12370f0448d48d591aa22bc8ec88b4930341fc740907f1e0a260436483c511f60df47a94981878a009c00e80150046460482a48fba09a075c4c0858d1002200c764874311f63ca62b68cec9d031b243678e80930341340eb809d11aa24046ab89809e0b0a041e182bf1d623c140f9834b07b93c161408fb702063ac415f83c3013a16c42d583dd1e0a4b2431689a106953c1682681d7013a24044998555269d3bd61de939a9d630f0c78d42e39c3639bc1718dc0932f03cc167409d802a027432d8f650e021bb44cb84c11f660cdc1f248939a02224a48dc37d217914862be8514825f4f2c2b4904d20fe075c25785810afa1484097858d117e246c4d48801077e065c7f84ea7877e32726f1c3bd19da24cc6f192169d43155418e88e51202476446c4e87a5da3cf2729c12505e537e61e4847e85030a0467fd04d03ad1a7e1c28faa8503199c67f8df905021a9434f8e531ec20ecc4ef4e8187e20fd4463857f037614526fcccff05021a9434f8e530cce37e42b68f610b160efc40089171d921fe48f489909bf3199c1408cff0d4a1a7c6fc4e53a39e23326fcd1cf119a3e4a6abd12b0d0133fe2598280934300044d08cfe9aa30ed41ea49af85fe3c124d0c68f1a1d221e2a888928f93040c49f425784ae1f22250c15f01a607f2140c887094226841408595096226bc77d4d218e16340443449b382d247ea140c2810b6216dc34281d71342128433389b3279634824d9c4af0436075c2c68801100e3b243a0871d1d0e26cc10d83f107e647544998d51259224124d9c3f107e6475448d428183ae128433389b3095e1c1c1408d191aad26ce2d885b70d0a086c2c688010942199c6c58df8934316dc2d884a10d0a199c25f81d7096a086c4d08e5285030a044d94e539b1616344008df987e20fcc7b091d526b926ce7c989849343221c25d84bf20fe14a2443c6670b6e16c43428df91342086c44381d7095e15b4729885d0fca1a6c44381d70ada3da44d94e53910e075c1fa856d0dea46b43648fd30ff2249a4d0c21b110e075c097891b0ada46b442e87e50d361d8c4d04df98b6e16c4342821b110e075c09786671bf212bc48d88ed077e15547b04df98b6e16c4342821b110e075c33388cd1bf212ec690c5b70b621a1410d8667119a15b47b0858b07260efc401887311b2348448f4df9910e075c09793751235378e74088a69bc30edc1d78ef49bbb3664766920c9b17153c4668d2383e23bea4ecc555075e3f32140c3ef050239324e8c927265e258a4e5c7db100d26fe21489d0937714bc1e949ab8a3e04ba4cbd32312f525a62918e6291f72394340894c919b15542a988f087bf404c1ef409d8e0221342d585bb239a02741f2489f8792069c85e46218b024f2a266c6c11df1075e013801d002a008c31084cd2772227c0eb8701132e0eb496b87ad0e8623349e588fb13561c2c4dd48cd899a4ee431081d70e024f544cb41d78c424b7c266889f2772272c466862103ae0fcc1f788fb13b20ec44cb83b906d625a43d6874303f61c2c0698ce3137d25ee32d86ec899b25ec2664ca1a6d607fa4bdc97b25be18824bdd3cb12f618842b380f30cb64994379497b8c421c044cb83b927a625ea4e5c6211a46159c6c58ca11dd247344bd81dd13964c8c360884d1c7a1c041b689969b17348c31092df0c42362c38089969b174ee469193d52795348e013801d002a008c47d89d9132e0ebc26693b9113e26ac69189ba93574ee447d89d9132e0ebc31081d707e60fbc67180d303f61d0c3d692d6899b188426489cb11f6075c4ec8997075e)) (q (ReplayFast.packedGroup 6 0x3f5488f513b876e434a88cd119223f08ac9225119826e004c0108fd59faa0402882c95110fe26648a889129c2f0eb470b50e79a46043488648fd821a3e8a470c8e10ce223f2855c3af0ab607fa853c67120a141f693b91aca0ab0ddc76d4f1587923c52826c55902d2328281bc559194140a60468436a02713544d54ff78f561d9c7648ff293730ebc4dc4ff3927e49fc8d64ff19b2a37fc0e18de89d8b3b1496b42718452089c73e82711d2939fe2d685bd0d8d39e62d985ad0c59052673c827b1cfd006e2d985ad0452004c00d822708ba05227ebc22b045a493c9af83aa9fab19949274fcf914604344b64fc38ae6065c4ea4faf8602488a7d6c3b125c53c360f88f0c9f3f07c47cf4fa39ac60f5a7cfc3c11e193e3e1148e11044e380c1148e0104e635bc7c4cfd51c493dbe1e382bf05ea07c41d5831f0642148407480f900513d9e055823f055d3d2e0aa8a5c9e870bd493d8910802f005c00681009e7b0f149c44f05a1ce0842780c31923150d0618c838106813bee2ad80dd26ed347e3328d1e9da711e429a84e29d1f0edc1808e8f1f513b361db83af10ae217442f87430ede1ed4100893f02760f52750c2df23593a360cb87209d03048c8144e178aa63f3200ac3cb0029378e1fc855709d1377671c84e29b171b048bf4d6d87724b4a6b4c5291cc533362b08209199a081a6a9c56b1ed134fe1dc837922c23b142db4ccda732262c6664d238ade3ea268ec6651a3934861e287b68b0f13542c3904709c933fe1dc88788a430afc2904cf3857e3cdc290c2ef1e1614841674ceb857e03a409591a499c715cc2a9858b19c3200465fcec9270132861d78ca08eaf073c3ab83d28e3f1c7c0a34a9d87f211da00ac57b1f12005423f49dd8abe166a4eac3b713a3497410847658eca07fa4dfc3af06f226e63118d00935715640b889dc9353065c8d349a5815a029c014499184f217da4c5c0cb0092005231ec55f0af6081c10491f91f1211fc0658014831f1814378863d031d124601d8f311e8e12449d947ff80ae1ffa303c63d0c0e16fa016c057005a40da4c2d1cd16192606356863292e70134001840d12e3178c3794015802a3b4a4b1c0151a7d18fe00a863e92bf00549044959802a4cf24a9c0151ecd06c600a81b0929b00547b74939802a3fda49ac015247924ce00a9308924f00548f841b7802a06da33bc0150ced247e00a8fa2922f00547e14911802a354a485c01522d1194600a86508cf3005433c4905802a47da327c0150c9d240600a91ee81cf005407348fb802a33ca478c0151f59063e00a818e8b7f00542df4029802a00a2476c14b1fe523a68f4852491cb3d2c7b948dd870642c246ac2a1274d23362f793b6918f1a3c2e5803f2409230e0a692128b7704ec2dd46d58b4a1b5245fc3af0aaa35a410048bd86d6377245cc16903f922d67668d4491630c347b548af802a0b4c16880cb1e8501ce15f8863078e0eac65c800100e6190402a82d0915700541e382bf0632413c7cc81f707524a3c014933719b5225e211904891270e9419e45bb850a42aa2d5c01501de3e7a2a2c545153e0db454e454586e60de45df4521802a178491f4055802a015414d43f580223f5a1f8cc611886382c643427f84fe0fc46bc82791c2d0fc6148827b1ad9075e18c801d82fe45ea00ac1d70d92007400a83f107ea06bc290452f875a4e121f7c381213d007600e81d7a09a075c1f7856d2706461200ec6cf209a00744d589a8803b12e400e43f386ee0a0618383d6803b0074257904d26a2075a00ed04d05020074011428187de41340eb856d0b16200476493671f2600743838015050216ac1f883f30b76146c29791d70206224c4ea8671095a48744b18545078e0afc88286ee91270fbc82681d7111b15b48c3452f8a5e1b3c493488789da393a441c3c9034e0e0485e486d8d9e47023ecc12123c918863f087d887df00744c5852f122e0efc82681d70aa2007414083f1242e1c844ab810303221b2436783ee8a5f264c00a43efa092264200ac01519fd04be3d5920c802b163400a801d025e23a429793ca825f0054310812f11560de41f74869861a4cc21f7c2810b1a20343da83d706020c1c1f788e4825f18842c683b903e220047649161279604bc2be88c6825f200476483b922c220343da8379195621a4180904f025d21a61dc8281101a1ed41eb83d306020c1c1d6894d25f224d2310c0150c4221b49e588690afa225a434c3b90d9e221c4ab452f90021d9c2be858111190fbe97c88dc837f0de4013409d8e0e1caa013c555196614bc2db40158aaa188400a83af0ada0ee46598f6b100620343a187b50b6e009c4498868804f02741d7820101a607fc1f983ef061a0c04183870b037e3ebc6718f0112e100562c181f9004e00540c3801d0c4222f44c5888302d233846e78523003a15542b68589198220044b991e9209e1d9c48b8d4512a521e61d68878914f1d9c764858f1d1a4612446c01d117a245c753899090f30dac1e948738796447a3e4d1d71f9a0b7c7b0462199fe160c4df801d097626142b688bf229e23b42aa83af0b12200c3a18d01134916de1d79368837f007449c8379116103de03b8706813b027400e837906e625ca04ec01d117a0db445c40238e0e398a00ed07f01ee41340eb80230ada162c4008ec9013a007414081bf19da) (ReplayFast.packedGroup 6 0x48846d540978bce014c0168e671ba604f407081c9038638fc6fd83511c36333c3c28729245e025a070d0d101c2395421e8e6081c34344214829122121c8c7048057207900b66e989271b8238bc2288e55005a386c01b843f1c1900b62898d7d027a00bc02b8417087e01347068dab0506031c016811305b242c41518e3f0bee33743ba9108805b031c01787370e721cbc7a3872701c208cc0b3802c88a338bc4938dc11ba643242288dab006a1a7470d84871e9220e470644878d3a386c8648dab018e04ec22885d908de121c73580e30e5a1ccc282877b199639bc87f826d053e4164706469da19236ac063813b08a217642fd80371c1a1a747a48e6b08de038c398872d04da141487f8ccb1cdd249e4938e0d27623982497d3a71c7d10fe21f90d0924f374c2308e1b1c5e432424f8dab1caa20e6730803b200a35f4141813f00ba42cc1518e3f0bee3de23dcc0031cd517de0e48e611ff2374a230c0371c5d09be1378e3e85b739847f2826f8dba39ca01bc2db1afa00dc72a826f1c96144c73385c9093a48c47378e6b0d1a18dc2308dc1199e437c3c0426f84de11846e0426f80c200dc72a826f093a39bc9d185f685b700c401b8e5505b60bb22a5c8390145118601b83f7893e3952176c49f1b810b6e16d80371caa09bc23085cd1cd60bb41fb8e6685db09bc176854a87ef00dc1fb8e5488c3016c3b98edf0bee028e24e8e6e806f09bc0348037014611846be842d1c9639848648dab027e351c737902704a639aa230c5fb00d209bc2308e4b274617dc6698e6f09463702230c0a30852410401b4239894639ba051c40f124d00de73380370472424c92340379cce17ec137822f049a10a4217842b1afa392c73080370472011c051924700d61dcc6e08edf19a508e67338dab047210a421590871c9508e613782391afa41a401885c90ee63df211cc5c90bf609bc83487730f72205c30f868f1cd639dc9188e4b007e118411c86c108b31b9c739414b999e370201bc5fb04de05340a58dab1b8200dc6698731274a1e042378e4b1e8e11643fd8e66924f39541378ff49227127c179490d8ab205c427248e182a607140cd48bd808a42ba45cc1f501ce0ea2451c3c723fa228a459c6811e5e32b2456c36d044d228e1e382bf05de099445180e703ea4a92451c3c7057e0ea47aa8cf291370db4115482d878e20b2447c3ad117921fe2ac88b890f707cc778487580b6264231ecf0d0c7921be15090228653174c9c9423b865208ea32ac6551a55074e02081d290cb0f1c98b484f83e643ba416d27b124d1d260c08eaa8c7f495c6a043a78cee18fa18dc3a70635004e00992828d7300dc67a45b98baa1d22121c38d048516ce1e089de8b5b0c8435c42b38aa22f742aa8b0b1e0e199407f8d4d21da0b5a116cce10b1908ae4dd8588830b199489e401ba49e1904000822b045a196c00d83aa816b3fdc90640659d4224fa010c0371eee3df200dc01b115a008425f8706804b01942fb882d1cc9006e4328021109e006c718886f016a0f1c1148e1d0b7216cc00980250d0a39c41bf88e105ba06144a588b302ce3752113c55b26ed006e4328021003607042d985ad0452089c70e8e0f1c6221bc05882b31afe18ac02d8031012610a464f87231ce241a424e8e5690df16cc2d689470c5a39a430b84bb12792196113822904da39e470040b58b6616b49709349016a18aa427d14f004300847cf801b1e1a21d400d88a310fe213c00d887f1146226c4378f0d121a21948de8fd510f6223c360891310eb0f1c43a4913803621fc45185b90b660b6418186710d0a3a72486c379078e21d4483c3031dba46ba44dc3c91e19213e44d884f0c82234638391ce909f15b4427401ba2323c34456813700360f241e3890d11a1006e486801b120e22b49e84907a2323c341d98229120e0c04186890d12da1d8c1e589c1125e154c8eb927f1ec1241e483890d8cb6493a483ce31115a006c38348d1a20a244c4a848b78ab641b42b691dc91631c0496f48ad87823f5a430c56d0925204e2a9867d875a22c2337c30121cd16f618290e6869f0ee4869427187621c2a00dd16322323c341e3801a84a3145c33e401ba2323c341e4801b04e2446478683b30cde0de4409830d07ae1eac76482510d9232ec8cd890684a3006c13891191e1a0ecc337837910260c341eb87af0eaa09442d682290b7a08b4113834f06c206443638eef0679204e09b892f12da15d47e783011f4519be46888b322a222b21a7d11904a21efc73f82518b7216cc88c8685003609c47868137045208b411383c90cde0944364834f067e22dc4098907129632ec1d68ec490270c047428dc484a304dc88c8f0d079219bc00d82710abe1bcc32085b90b661a141d98229044e3ebc48388b312da21842ba8379061a3c7470f8e2f1c5a380c70886690cda3e3c36585d104a109c689b9119237a09c4409897d129647644864813803644647ea82710b7216cc34281370cde08a47d7896d12b60c349ec4271a2320f1c786401b80361c0c37f91191e1a0f241d98137078e441200dd119109a157c0098025003644841f288132281006e88c884d22c63c3401289991faa41c4939813704e23a6400d89369fab16b42de8fd49333266418283c712a13f568de86c692270eec489415b82b6153245bc37906da22da010c0130042))) (q (q (ReplayFast.packedGroup 6 0x171c4108f311e8e173c73980971c7e077c0618aa10922383204bc06f0042392c0188e670b8e34547b98e0d1cee01142f290910c1239bc373868d203e39aa030c0371c36015c72a8e2f0062399c2f780211c960a7470688c71cd60a8404b402d8062399c0168e0d050a38ba016c0371c3601bc0188e67008a38bc0168e6080af00dc70d806f0062399c7178e6100ae0166142802d008a383202bc0371c36016485880571c1a4e7c02dc1251145015e73080371c3601bc02c90251ba642c432f84ff1c5e015c6d5804111aa38fc84f90be80b338bc01b8e1b053a383402b8dab054238fc730806f0062399c0108e4b093a05347379019207223946e940578062399c66b80a280a70c7c8dc40378062399c01b827b1c5d00de71780371caa014c7ca8dc080a700c473380211c96171c71780371caa492c11c40379c5e014c01b8dc080a7008472580311cce171c030854a806f38bc0188e670be2008472584ab1cde40e416e8f5b102d00c60298e1b00ae016c2fe8e6f006e35f4018844d1caa011402c845f11da18cc6e08e2f0d5240244178e6a80b700dc6be8031089a395402c80531c360084725805b218e030c04c8dd280b7016c71f4099813639ca02dc0371afa00c42268e550bb601640298e1b0c5a39dc3508e6f1c5e09dc787405980b23982018c0371afa014c0188e1a80b3016c02c8e0d00a600dc6be8fdf06c1016e0298e1b00ae00dc6be8429055a077c0298e1b0bb601142248631017e39542fe806b1c5e39bc6e0882b245a39aa01bc0531c36008472580e11c7e016c2168e551cc238bc01b8e0d0bb613e202dc0531c36015c0898dfb01c238fc0298e1b00b600847258033218e0aa46e981c31c5e09e404c87250e463cc476f85cf10ea39cc737924d20de36ac7cb8e6a8227038471f80531c36044c02c8e0d0bb60aa471788751cde1a8c7c341139cc23f6472a80531f16386a070c0531c36016c0108e4b006609f40e480e10f0a1ca43e380991cc2071c6fd8fd9022507260108e4b0066014c70d842d1caa39847ec849f1bf638bc1278dc081c3014c70d805b04fa08a40e48e55093a0382114c1c91caa014c70d84ab1cde21d471741c980a6386c13e8ffa82273e9c72a40e19c3639bc17190b880b30384029c0211c96044c13682a5053e0a8c6be8e0d1c5e38fc0198053085a39547308fd9093e37ec6e081c704d64422029c1c91ba600847258113053e38342e982a51afa0a8c71f8e2f04da08a41378e5500ba1ae46d580530e4a3d1c14340538042392c01987ff00b2014a143c0211c96044c14f93971c1909be0108e4b02260a946be8033054638fc717829f1c1a09b413787251e8e3f8c193807b1cd509be0108e4b02260a946be80331c5e09b43ff82ec839300847258113054a35f401982a31c7e38bc14f8e0d04da0724137877b0e5244246e083f7085a4eba137c287088909ae3928f470042392c71782830669044e08986ad1ced044e85a8e6080630aac02b4021804200c47338ff91cc100c6018844f1cc1015e2308e0c80a737ec4c58dc0806300843fb8e730dba014c71f805700421fdc73985c500a2044c13584611c360a847178d7d00623d8c8b9846f1cd6173434787771e8e208c40c86490b42187a135c11301c2008468a82a104de35f2089c0211a2a044c6be84611c3609ac137c42f1cc2395487c865f09ee12147b1426b88c2386c114805700421fdc739805104d639847b1901522e62f5c2d285a70a521574360895f178109ae0ee8e608227008443780e188c2386a02bc02104da015c71f80e11c1a0a2c13a8d7d10de386a070c5e72189015e1448053a1a23832010c0211c5d00b6136828f125d008602b8e0d0bce00847c68e60804300846e083f71afa00b47338dd3005e015c70680531cd6486c09f8dab21f6398204bce3f0dba01ee22c8e7680a7014c9198e6080af00846e0802d1cce374c01d8057012e39ac03d88191e8e491c0018daa80f735f47338285093e395403d868d0471025e6be8e67050a00ec34785cd1e8e20641fb807b885e233202bc0371c36399c14285c9008e015c3bb8f47104620649188e6b0d1e01ec72a85ef05b64edc71f8429054223b203dce6b008e12ac2208e6f202211bc2034057850a1fea010c02100ae114c6be4057804210a404b8e0d005a399c02b813d19de01ec3dc8daa8043025c70680371c3600b47338dd30076038416c82df1cde008473581131afa04f403d4113805a399c7ce82db1c7d01ee0168e67012e38341428dd3007617343bd87290d1e00dc70d8ce519aa37ec72a807b1cc1008604b8e0d006e386c0168e671ba600ec07082df1cde182416c82850b92177c2478dab0276031c92380210ef611bc3948409001a011c1358d7d057233941a88dfa81c303846be8057027a044c735848f1b5616ec677868d085e39bc24e8e5482270a1434787990b990386023811301c236aa089c2850b9204ec06385bb00421a3c2378fdd1cd5038602380371c360a142478e6b0d1e17343bb879b061e04dc20593a10bc609ba04bcdd30bce025c01a802f1b5635f4229840a812f179c029802d1cce345404b8d7d01c20a7403790f12122395430480631cde044c214903d24921f0c6d5902b059a332c73541139e9212d49cf40e1812e35f42f3802d1cce386c66787810e5e114c7a4840b08de) (ReplayFast.packedGroup 6 0x40047274677896e0f9c8fc8407097e22441868e208cc723142ddc5190c0e271a2d5c3e707d60fb4003857503de1e943ea847901a6110442b91ad0b5646bc3d583b707aa0f5c1d78f2506ee16ea328c6410c9f1aec7f5407388ee1884270400780e6001c25b864f11d6086c47183030ce2185c34b88311d9245148f488f68c9f01cc324c3c90c7918b60bb827c80e718b4438830d00e518c60b5875680e7001c46b84b712320f9c1f4861708661ea430b883b1092342434b86410ce23fac48486bb0dca0d9c1bb836d1206243c18c80728c5b001c8af88d681c7185c21940078b7e001c25f8870800f0ebc2df84b7097e22141dc8617043621dc18186711a9e0f52002c0050aea07bc25b83e707da0fa41f5800711d623cc2ab879d0f4a21743e587d5235a11dc344843280130c3486940078ab60ebc1db81ef07da0fac3ce87a510ba1ecc3ea83d50b5646b2002c3b703de0024003800507da0fac47783af0c5a15d43ce87a50f2221743d9875b0ed233b46f08201042640b4071462d8ab226c2311c3791df5181e1dc85e68bef1b044d545ef87ce0fb42f745f187ce0fb444888670bdf15640b493bd1ac1179e1f683e90d9e45842b8926e8bb31e4496545c58e0a0f8a2dfc3e707d641b42ad911c89eb0fb41f486cf09e916ee47192fb11b5152e2ba83bf0a9632722d5c3e707d61a2c23b45a786f216da2d0c24d0c32022c14b454b8ed63cb425545138a2610f2277c57307da0fa4367851309dd149e4c388811e56239a289cf2d10b24e0227cc55709cf12c44db44ab87da0fa40cb84f08923022c1b781ce891f139c29684e8890f0de40e591130dc1121612086250571052673d814888c3072410e445986120f5a229c2bf063e0b44785804b005111461e3825905e202d41d283671df901963b38ec900c9113606e86631f51110e1ac8f2f04e111061f583ed0f2110fe1e391c4887b14b429586cf09dd106631181fa882f06dc01c44098d2e3c5c8d643f78abe1bca0a2c61901160dec18591590d2e07340a28299052e1b9437186370cda017c2e893ac874f3d1410043598aa632ca193c65b00ee473a192cf4b1875095e1cf8f1080d301a412b8fa6861f0c3c1928a7b02e22b52192c16702d62cf2187cb25157a05a461b42ed853a22f200dc01b11710b8e00d898a85b7006c4d242a98036181a0c7c01b031d005600d8014854b006c7b742a38036333214fc01b11550a4e00d88ae851f006c2d5428980360e9a143c01b12b10a1600d89528363006c0d8427d8036253213bc01b127109be00d893484d7006c49941b7803606da127c01b0ced08e600d884e846f006c48f42298036245a0e4c01b122105d600d86508297006c33c411380362412073c01b0c9d038600d8900817f006c07340a38036242a04dc01b0b7d00a600d802881330d643774097875a4d1a03dc3bd1da9018e0a980350049015e76487670aea015c10840618d9e008202cc191246d015e8b88cba807f090467b403984b64c4201bc5630de500c6367912522c100b60a9805f0e11009602f80c70e21008671780250062399c0108e4b005a10c46be842b1caa01c4730842900b100960188e670042392c01684311afa10ac72a849d1cde10a40318071007238fc01b8e0d1c5e1a3401287810f06208481586dd1cee39cc3738e6b0c6e202c6d59241053a400c70d40258062399c0108e4b005a10c46be842b1caa00dc7068e2f093a3984214803f09fe37ec0128e1b273e0a7424f88a3216100fe0188e670042392c016842b1caa10a432f8e1b093e052a01bc0391c7e00b421480211c9600c4733842b1caa018c73084311afa0f9c68a821f007e015c0ea81db1bf6374c0a98f73064a1dcc3bc8edf0e8e42940ba8e1b03f2197c24f84951c5e3704866803700be36ac3848041029a122c062810080af00b421480211c9600c4733842b1caa10c46be8071118636ac71780378062399c0108e4b005a10ac72a849d1cde171c3468036807300c473380211c9600b42188d7d0856395424e8e6f00e2398421485c703be230c7178dab0d1a446c7068037846e1ddc3cd921505d900b671780211c9600dc6be8033007200c4733802d102e206c70487290ffe3704251849f1cde39542f58ce8805b00e40188e670042392c81c8e6f094600c47338e61005a110c72a85ef0042392c01b8d7d006600e48748dc0807300c47338e2f052235f401bc02d08ba3982016c0571caa018c0108e4b0062399c2e38061005a35f404c8e73006e3cc403d8e6b007236ac04d861f10361ca40198096813700c4733826d05260a2c71f924d1c1901ee03d80998062399c0108e4b006e3cc436e85cf1cc238fc73b8dd30b3207742944097893e38bc3ff8dc080c700c473385eb014501860188e6700ae395424e8e6f0d1a38ba02bce2f0062399c2f780211c9600b46be8033006e3cc466c846f0522398402b8fe10d0e39dc2cc90fd09a1015e2f7805d102e206c70487292486436c2759020806f38bc40c87c10e4a0084725802d1afa00cc0188e67052240e43ff8e6f1b8212ac72a805d0bde398420c90db09d6070429385991ced00b60108e4b0062399c01b8e1b00ae39542f7802d1c5e398403080970f82206481c8e6f10aa39dc6e0859900c642a420c40978042392c73080371c3601bc03090251ba638bc01680311cce)) (q (ReplayFast.packedGroup 6 0x13c62a888f280e701cc2788005137a159c00282071e6627240af80d3000d13c621e807309f247342b583e707da0fa40af817d02ee13bc4d884e30fba1fa4278819107da0fac137891d03de1e9227cc56b07ce0fac2a984f91e4915961b6897889f3034c27c454ba39a3c9407291f90c5913be00284ef1392155c4de44ef8aa2154c4d843998796072410a4073887a159477491cd02be0e6403942a38aa20a8c27143998732179c2778551077a152a039c00507ce0fa44e489790d8201cc1cc454b924209ac4ae443d887a001446583990aa22312293c11b23c1144e1f683eb09cf07bc83d44778792486221ec477032e10f42738607032224541e4908889f313e42c244e7832e139a27cc9cb08f1139e0c892e5124111de23b83e907da15ac2788f2d100a1632270c6bb098b1b3c34e4477887a00144e4443d800a152c21e88f9125611dc23d83c90f6d11ee2b38973040a0144246840d0bbe3faa23bc4eb000a0f9c2918e44887b11dc275843c88ef1544220443d800a0f9c1f48d0b1a0e4cb468142a38fbe3e0a071c16b0b55001e1f383ed07d61882002c005000e11ec2ac81ed0881001625880e3000e00149c586bb233e19042b8847b07ce0fb41f483eb09c21f743f187e909ea1f6c27881ef08ee06449cc891c81c7001c002847b07ce0fa42a78557096223bc103938b02be1aec039c48f0fba1fa421e4007800a11ec039800711ee131427c8073000a0a8c49281ef0412034c1f383ed07d61e9c3ed847909cd001e23d855900e612dc4d3800507ce0fb49c586bb09c21f8c3e880e3000d0e6622083990bcd12ae46b81ef0881001600284ab1176144c89b89148a2700141df851289570014039898f0956239c0f6847b0ab205a41f383ed09c61f7427ac3ed07d615c43d244ab88f6001425b898307ce0fb40fc84f509561fac3f787df0fa2138c2ab86890a4d12ae0398005131e15c41f683e9095613c448a81910af637e227ac5611c7111ee03989c708f613bc490447b88f61a8c262807327320a8c0c888f709ea3cb442c821b240e238a351c00513111a761b986e08a2701cc2f3898e898b01cc2b8857511ee0a8c492447b800a262479e847b098a07b41f484410962144c48e46798c2e1b7a262c1ed00e6156c22089c688f701cc4e3444187da0fa41f585710d9e1fb2039c67900e625ac23d407380e61a7433c84c5088214644628167222e25d234ec679098a1a742ad81ed07da0fac03989210aea1e943ad937b12ea0f861e0837d0e060f82039c0730d3916ee1f683eb0b7511ee262869d0ab607b423d84410a320f9c1f683eb1122219c8f4816910e2138c2dd87dc8d3b11ec33c84bf11161a3e381872a898b1314347807311e51a3e23d83e707da0fac2b08209040e034c0af84bf112218862ab84790c42138a071c3e707d2038a262c47b0d1e1f8c3e8869d098a12fc44544c588f612dc1f383e91e5622142198617098a229234ec47b0d391a3e23d868f0d3b23bc263886a8d1f11ec34789b11e562242347c6790ac2081c0af83e70d3911ee33c84410a320f9c25886a308f626c446086890f9a1f7c347855f271623bc10386bb0d53057c247447b8d4619e4220851907ce01cc46286890f9a1f5c35488f30412034c23d8641233d1aa61f383eb01ba156c23c46a3896212dc4cf89a300e7155c33c83e707da0fac8cf938b0c821aec03946a1818218cc6bc468f8ab219e41f383ed0d1e138234ec48f0d1f1aec9c54679800a262425b898307ce0fb41f483eb23d224540f784bd133615d430b84330f961e942ab84b1130d16fe3868c950dd511062df8005088212f44cd44418d0e16fc00284b71306185c22045bf8aee032a220c3e707d219e2065c55f0e06166a003c4bd13a5001625884410196001c25883b90bce26dc8f480048197001c25885bf019647340af915f11160c344d8861707ce0fa421987cd0f9e1f7c41a848f0ca3194434c45f18fa6123a2dfc763088116ae360848e8883001c25e89c2819712dc00380ca800b001c002891c819712c44cf4007800e12dc065869c802b0824074820701f20052065c68f0af6110400385ab0be21bfc30389d3042e06a438780cb11fe16fc25f88a481973c948fc80cb04f917c62bd844113b916ae2d5844108de12dc1f391cd1ec639122d5c441000e11bc25b85ab099e17c42df88a907ce0234722908b1aed1a7625e89ac8d1f1104003846f096e0f9c1f683eb097a2734498855703de15d43d2875b0fba138435d868f11fe4a644bf863f1c891a3e1f3855707da0fac0f787a50fba46ec271468987ce0fa499545ab8b5623fa2ddc5750f49110622085bb0a3244dc30389248cef101c202800d26d9198e04687568b77110400385bb22c624c22f8c5f110d516ee25b88e88b57234c2f789cc888315d40f7800707ce0fb41f585ab0882158433b87a50fba377433144418882156c2ab88f2888316ac2ba81ef07da0fac3d284410f561f7442b8cbb07ce0fb4303868f0a3216ec34488f68d1f0f9c1f688c511521a2627086d90b6d16ae2ba81ef07da0fac2d586890ab61e943d585a68d13001c8b188fe8cef11bc25b83e70aae273437f91cf24ae39322d5c0070b56155c33b45ab8aea001c2d58677a2c627322d5c3eb07da07bc3d287dd0ac20f9c6ee4007800e11bc00285ab0aae19da33cce451cb2) (q (ReplayFast.packedGroup 6 0x169c97486c906ce27c444f8a4a87cf1cac531806314360f9c53785138d36144c40043e78e56018c50d81f30cb625ec1f38a3d057e0f2c6eb8f0b075617940258fb10d6a052c17a43e7877a299c32d831d140e162c40187432532292c1f38a57075e3dac0c182fb01a643dc51645ab901a1ed497445139d9233b427ac21b1479018e1df857500c628f427a851314de46bc42e885f0fca1ed42d5876314c61a6c53685df14ae0f541d68a4b237a32ac4f845df8e0638c22d5c063147a144c53791af10be1ed427a83bf140e16ac97a8a568b57018c51e851314de19c48d7885d0fca13d42ba83bf07d6298c34d8a6d233e190478e43eb8e561c0c1f5451389ea458c536851314ae12cc53185530b56292c1d68fcc8b5716ac32d8feb0a26295c27a8575077e120c36186c51002203414487671d921ed494086f907ae0644364836706ee0d841308a2c8b57144c52b916314da13d42ba83bf140e0c749b74513a2c629b42ba8de50a9e159c5338a07016a292c8ee929889eb13d45258063147a01943d5851325d2295a289c4f51496018c51e806510021d6c2898a6f05fe28b495587030b1a29b2289c65b0e02473c2898a0689eb018c51e8065100215d42418a6f05fe0c0c3388a2d14ae41440c8838906320f0491a891b22a6098480d4483a2c60fae1f58a6c80c7018c2ef84f50bce29bc2d584828bcf196c6eb8feb04973c2c02585e525f6092a2efc28d09e916ee18c837f1df915963b38ec904b23fca241c48314ad13d627a8a57140e0efc97d8a2d061229bc8b1865b1e1629b40698555277513d650384e30aca292a031c4f500c616ec52b8575077e292c1d683d50f563b2437d86670ece24fc081928103221be43648f13054b099415245bb80c616ae891870314da0f0c2ba82bf1a3e4bb453188010d35018e00284f514960b641df8895140e0ec40318a6d0b56295c1ea87ab0f5a1d9c3a19281127e12c4531855b2156060c0b1816d004916ae0318a6d0a6f1c0c891406389ea292c50383b105b20efc44a85550a6e295c1ea87ab0f5a1d9c3a19281127e018c0c1453789ea292c5038575198227c41e191c3070a28b41b88537207e0c447938a668acb0f0c15f92ed0a6f1d6c289d29914cd13d614684f489f7154453344f589ea281a27cc3bf0e420fb44ab44f5800a0b641df889509c6295c1d783d50f561eb43b38743250224fc27a806314da12c453190ab01be054c0124063800a018c76144f58306156453344e386fa3eaa241c30925f628b2220c76910ae32ec94083ed8d92064448d43eb9ed2299a1f3c31906fa0f048cf8a6d14ce15b47b488011d9240fc50d8d1b057e28f47948a6f016b1c046c340078bc61012002c0050ada001c2aa83ed07d647d47c14005800e00141f38995016a232c2f789c8816b00141f38995000e02d42ba85711256273c994901d113a259c9e884ef096626f205ac0b506ce00141f389950882001a05ac00507ce265400380b512860ddc220c4410f5616da220c005000e07b41f683eb090502d60028007016a259c271892b0882001c00283e7132a0ebc1dc81ed07da0fac3d2879d0a6e1eac42e877107aa4dcc37d44e3800a0f9c4ca83c923c6181c4e744838f4a11062ac89c8816b00141f38995000e0ebc1e38259088222740aa8979016a0db4495927d260e199c7a64441800a02d43ec892a816b096400283e7132a001c1d78efd016a0c642b243e7800a2724002800707ce0fb42ac8441119605a4241889d02aa25e49de92988907001c0028441119605a42ac83e707da120c3ee84e289070014241896b125511060038559000a07b427a892b198e11044e744f5800a001c2ac84f50eb64a644bc838b2342259c0f683ed07d615d43ce885d07ca46bc38089da89eb001400381ed090624ac27a8cc7139d13de23586531d8113be1da92ee890707bc2dd443d81a6057c10240fb815606840528028800701cc65a8003040903ae07580fb00510fa62eb85d51fd50a8e212850c80e701443fb91731fd5001e003856d087a01cc1f491cd0ada057c15184830ec613ba241c51323d22482151c3e707da0a8a1f4c3e707da47340af82a3138d001e21e8073000d03d62129048800f00144e780f5000e232c1bc8373132a445c4bc4007800a453c44e815513920f9c8e68f2523f2057c0bb80d3000e26f4075802907d2123c3ee857d04fa119c21291d512550fa600289790d82272207ac00523d224ac1f489950906232c1df81f101ea0f5c43c897902aa2274079904f12ce0c0c17d89db1286196c87b40f5800a47a449585670aea07bc1f683eb0f561e942778f33000a47a449583e9132a27241df80f5113a05548e6897902be13e2241c00513920fa44ca91e912560efc1f391cd2396057c278897887d300140f883e70b56232c2b391cd1e4a0fa4722876312e50fa61f383e903ba38d471984f709f6120c4b945aba39a00148f4892b02be272400283e707da16ac27184ef1e5622740aa80e312f116ae2ba81ef000a0fb41f587dd0fce1d9c3d2875909de073c795889d1a8a022c4b391c3128513e61f384f08007000c7f544f1875a1b042f883d289cf199478544ab89b206cc0bd905e887b001447c84f1000a23e42b683ed07d6139c03988f723d2235a039c0730956235c4c9843c895701cc27c820d095513e6039800511f2) (ReplayFast.packedGroup 6 0x9ac2b693470b160eb4400880d0f6a0f5c1b3929b0d39075e0eb88130f71075e18087a9182e0d6440687b525d22fe41c081d68f730f9c32d8feb077215b49a3858b075a200440687670f6a0f5c1b3869d1a8a2fe41bb86c50d86015c5dc826105111a761b381f9170605fc1bb8319067a08f44c246898fda1ffc3448301182e2dd406e88be8cdf0d04273866f0cb6018c34e86a39bae0afc785867f00963ec41e382f48d3b1fb42c68803101a1d0c3da869d01a6060c54087a7073119be273865b1fd60d0403186a3239a3c948fc815f01a619bc6eb867f1b124be4850479d86f21cce18088fc8cdf19bc1cc83790602163440284b90eaa4444607466f952a19bc55a46a38b1a250432d8807101a1d043da869d01a64ba435183010f521ee45fc46a38f86051c04083268d3b4ba434e83010f521e7416b469d87320f5c3e1837721ee2a921a0c4e7068212cc62f434189ce1a743518b3700c60d642218801100630bc3b387430e1647ec1c9815f07020c641a09239067a1b0c144823d0e662e3c6a2805704ce3012399c319070221ec8f281a707923ab441f46a38966018c62f865b1fd60d6440087671d920f9c5c7893f250235148d68cbb0206064460286670d920fbc95982bf25211a762b68acd09ce018c32d869d166e15546608589185e200c40287430eaa31940b4887f1dae034c87b8bce8d3b1d8c273865b1fd607c434e8dd7057e3c2c1e3904f009617948508f5502964be234ec06318be0d6440288010ece139c6028d45171e1a8c6178c65159a1d541b9816b22221a72351c4e7064e1ee425c80c089cf139c3f5462181f200a2273c0630faa18846368b550aaa0ebc2b686a30b16200c3a1906d0306322406984e68c431f543f980630c421ccc04e881890370ebc1d68b2a90330c343f6856d07724d1c2c583af075a20045958ec926ce1b243bc8767042206441f74733813a1cca310c621013a317a310c7d5166e15540318621088630bc3f3c7071a691f5640c81f10fe6018c1358d1d0faa413c5d78c6d0fce1c2697d87088fab206468e87d5102715442a98c808fab018c3f988191a3a1f5440d826b077215b40f8904f1025206e031830d077215b42c58801101a1d9c3da8ceb272208441eb86c903220d9c98c83c71e4a0d7c07c831f0051204e5c1881317411f563f9881904d615b468e8063171e317c34d88070e3a1c1c8e7864125f61f5240cc0630f321932407cba123b2305a1f3d1cd02fa0f9c79246898d121fb43ff89d921a62e823ffcb1d0ffe2bfa405c7e51ed11ffe08691d68ff7066c3fac74d00151fce38389688fdf26e464647ed8aaa154c5a347338e66305c1078b468e670ee42a980090e651fae9e880628fcf2ebc6448e17189d1f8e330865301351f6e2918e988fab45645e747b986fe08f418c87b91a351f4e5768a8100122b7a3e5c0fd00211f0e1cc8ac08f73224c8a491df058205ec01447b78d8205ac98546158c2a191434c466b8cd6190c34a47098e122f3c1858c6c8f531ea45e7830117711ea618382fd18091e9e59b830116391e7611e8bf88f371e6c5dc830b18491e6e18282fd17d91e663cc8c05061a30923ccc301060a31b23c1c617081108061d882008f0315bc34d41eb808e07aa3bdd2f916c91aa61fc86a88ef3086c57f47778c4a03ec8ff47758d6e15323b8c7150e591d1e64c8afe8e7318641b886e48e6f1c4c397473396aa2d4c77a8b1c8e63040c10e4709861a0c1c5f646239742188c57f45a18b422f7a00ac561002905163848772800b00140a2402d800a00b2012c00500491c5e0028716801700140054709800a1c22397c0050fe51cb600287f48b4700142d14729800a203a38ac0050e291a261db83b516e919761e581f30cba0afc67c8f0b1a9203f434447278dae1a5a392c08d028d1c46060863327ad1c3e15680c08e0b443449f46eb9c9a1ae62cc8e448d47309418093468d3b12e462b468982963e647a140d188da0342310cc050c0f3bd463645ef8ada162c40187430be23bd42f745f1989e1a045aa45ef963a1a045fc45e7917e276409d91d68bbf2dd477a8bae89eb186420442e3a39a0b8c792448381ce114a1f3c0e90c5900462b18f0708ce19942a686b32076178c7a7801109b507360b592bc80c707340318a1b0ada29b424181cd0ada29b40318a1b0c92281c1f38a57077226fc53343e7839a018c50d8f3d0ada29b20e6c0631436073453683e70c92281a1f3c063143607345368f3d14ae0ebc1f38a6f09ea13ee1dc83031d8e33b2241d13713e10f9e0e6916314d90e661bc9330839b018c50d83e7039a0e6452b8a6f07721d8c5318553273613d21ccc1cd14de0f9c2b38063143607cc1e282071e6647e43b180e914c61a6c4008ec91e5228f415f81b10756055c1cc41cd87ce018c50d848314ae0ee44a084fb147a264c4f885df06f20eb46598ebb1496201440686c9064e1d543da83c90632020465581cd05f60644516837f06bd177e4f8851386f208aa241c0632572286a1f5c303076a3daa1f3c48314de018c50d83e70a26298a1f3c48307ce160c38384670ac6018c50d8581090629bc50385df0762292c1f5880106363b2443d8ced1479177e18e8a0700c6286c2c488030e86264c4f88d0114cd120e1f38a070e02295c24183b9075e018c50d8801101a3b243da918507a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc031834508f2264c11c447980261c0c380806301fe0d146488c23060a2d4c5758155256e31321a2d07f0e02445c1a28b5503ae2c7223ac2bf15fe1d1c97d92cd0fd911362c68803100e20143a187410f1a1c743aa871b089a2b042218ade889b355c2f8800517850d162aa85ef15da3bd455a4297912645541a24295847a3bfc16b86e71aa9098e8e683e50af2077406540ff802641fc00988b101fd075e2c68f5f1e5103fe009932104c6004c8fc91cd0ace3ccc0eb81f100c61c0c07f83c31f560afc43283ab02ae08da07fc2390f3603fa131cd430025003600c800d031508c6691810d212903fe069823101fe1634131880721ce1d048f58ab484c72e842a985de8473324461191d9175908c65f68b6523b22ee20ebc567002605861e280db840e47e4039c581217608e201cc259070e4bf2009c039097a004a017c6c10dc9004e00984b10071004e0098063005e01cc64483b901b62d5477d836706da0a7c62740db80e600e40178063002a2ebc3848073007200bc00a8baf0026018c0b083d7253a1eac08187671d924a0465d91ad03221b243338f1304ca036c0518aec81b7058400a8baf253a040c1eb87ab1d9232ec3648767250206448d6866725662fb4789824d0f621e3404582970c3a12dc63e4073807200bc009806300e6036c5a3823103ae2b7a118c3af061a0ee41ea87b10f1a1eb43a187ab1d921d9c4da821b174224fc9408cbb235a040c084810503221b2436586cd0cce19a41f792b31e2631045ef824d06da186414b8295027208c40fd87170b45075e5a383af061a0ee41ea87b10f1a1eac764876706f2086c31185751e0a24fc65d91ad0322040c22640db80c600e4009802f00e6036c1dc800911ea0c3416c87d304362bfc0f781d70f561ec43b38ec90e3a24fc9408cbb0c2a042408281910d921b2c1f7881b165646b436686690e5a1cbc3a7866f0335075e1eb837703ad036e03183b9001223d418680db0ef101ce131807315be472c25b8c41190231cc1b692e90d82185c70c4073896e0054039847515ae2e6461c8575075a0db48e691f924fa05dc333882c88eb11d430b801507720c345d38c470aea10241d6836d25d2199c7928ecf1e0a1eac3d880d30206064476487411976051c364808f25662f9223ac3f908f61baa039d1bd15ae11ec0398ae484c700541868263174215d41bc8cab1f461eac3d881030ece3b243c69281235a32ec0c8844d8cce1b2478992b30b41098e00a83b904c600541dc81f1061a0b64827837907ae1eb43d887af0f3e1d043c6871d0eaa1c6c002844d01b608943db8976889b0de45c18b6502d61edc8a68259078e072c188910684c70c345d389c501b5092e23a8438805f004c01c80630f3200bc6448c25076a092c8698b54849705841eb86490f56098c5d7416186da0de462791bd15d900be0318799002600e40178161168e0ebc60b83b507aa203c3d68743226e2b7c6b08c8082c300bc03180390c92203a017c0630f32004c01c802f0772002458e91d915fe058489b8a8082c30ee40048b1d0ce232ac3d8871d0d2e185c25b8b3e805f00e400980630f32018c1dc802f23b2258406d8ab5239612dc8e68bf9183a092c60740db8aea0de4655929d0f561ec408481050ece3b243a0871d25021bec65d8615032619b433486cb0e5a1c5404280db028d00be32483b9005e2a548e584b7239a2e0c5d3824b173100be3248b750ce2248c1dc8cab0f561eb43d88ec90fae1d0438e8ced0dee184c33586150d2e14cc29586cb0e5a1ef479280d3089a050c0a38479005e042c08393a902c21c52226c6cd0d9619c465587ab0f5a1ec476487d70fbe1d0438e8ced028e1c9433586150a6614ac298872d0e4e11e43de84e51ffd0be639488168497057c043c36d07f213c2009c44d171e092c0318013007101ce1fc86ea802731b43848e3118be0efc15f857903de0b644c6855f00e62cdc06e870502060424082865d078e4bec5e786190812199c33682f904ce19a41328013185e0ec4138875b0ec23b243a0871d1976051c30a86cb010e1cb439787150cdf1c4c18987a280270f1c827831907023e640fb8549005213dc009465d8e0a040c15f8acd078e4bec5e7861906f6022c20481470cce1cfc17c878b1a9501ce62f91cd096e01cc6328c5709cf0fe435c444d8436092e0318c6d18be1e64602824b171e139c59b85750899139e5c7810d20a61c12125cc6d180a00e462f806304962cdc2ad80dd0ce20ef489b8acd216e19041fb86bb18ca05a4699887e8497192401cc4e7096600e4643806302aa3134635824b25e22d4a32ac7430f5a4ba2125c03918d6018c2738655175a159c0aa8c4d075a196c37985751d1e308c1258dd68cab086c32a465986d605ac27846558b023c9407c80e9079206c491382188073139c2598038874f0ebc1d343419e0e375c2f286591e16012c15f81f30cba0f2c85083ab195e1ad40a586550135075e97d8b0c8073139c1a0866f0072196c03186a303ae0c043d388b7182d075e3f686890ada162c9a38801101a206c76487b526ce0f5c3648367113d00e603181d700c6204c34e83070cfe196c78580e91fd6375c2f2804b057e09ac2b6858b10021d9c764877b25da163c7f9839f03221ea4850803904ba00a414481770d6605723d4cdd7064e12e49cf469d9026) (ReplayFast.packedGroup 6 0x1742c184e48803420c395434d83ea49b211dc04700a2078a057c24905a1017601685830312017421d87071ba901762bf841d085200b40c4858309d6008c3838dd51cae03d43e2874d08ba35fc02e900f1bfa1cac2c1857f00461c1c01684290312375420e8e5701ea1f0411d8e751e6247a42be8501037a06d401080af08b639a2057d1e726a6160c3838d19031237542008e6d0fc61ba41908f7508da1b6c0148e41069a0e441d580af019e0b2c6b244018b86345c214844f1c9a00f4201840109ba11c42b6907a81eb13ac20984150bf2019c07a423b9e623d1c2e7823b1c9a439470740238b06008a247c529091d15fe2c1809d0957160c268448f8312373c21dc43b140a27bc0b38a4884170edc957417d805204a40be820a83473d8c8758204812706b40d18092886b194c2da8fea82e70c041868ab881f30c341808b7881eb00842808dfc812704a4792402d81ea1d8c9ac802d0b0632cc40687b523d2024c0b980f9082f06bc3359359196620343da8801100e1f441dc8f610cce3aec36492e914222924523921700ca040c1eb90490db6103c20e92c30cb905ce659880d0f6a0ee47b0858325d228444f380f9242e32ac16f866a8127160c27886c3005a03d43b193591d761b242b382071e6605ec19c833b025206f41b090bd04d20e843f182d0805b03d420b8a13077e12ac5218a550ec6294c2a9887d0ada160c27886bb1ed2485c3908f6112ae200c403810300be064433386c901f21f7c3e88a352092043c207841d14a20fe4071848f086610d40b9802d0c3a1c8c04944178afe03d42558a4314aa1d8c52985530ada159c0f8858301f23da4337880307ce1b2465481bb0fbe27a420b84d3039912ae07a84ab14260efc52a876314a6154c2b681f10b0613c436186c51ed2485c39089571ec2200408181910d92199c8278ec9146a225c14491af14b512ae25581f10b0613c436186c519520f240dd8629217a1a2419c80750252081234ec53b213917b60c885ec8d130c641b2466f9d76494451a466ba5d228ca32eca5125d22912316c6d30da21a9a231d29f211e118a314c3190da6258a230c3cb08c1143e26b850e8c470afc89642318bbe08c42a04621808608122f7c7e31fd5177e28a84a58d923aea20bc4a50a290fbe2a0850c864f06bc1f74241857e0b3c1208416837306b40dc42318cce3e4a094c0e90c4103e60f882bf078e3d5407c8707109a473c089c6610d8d03e632d8dd71fd6179436340f78cb63c2a07ac1290ec607c407a80f701f2044c2a785510aa63ccc56e80d306f221a48278c85182a0c9c18080810461044e91283bf0ade160c8eb858912ae3d84390810310021b24333819120923f9c08940f98ec603e42a885530ade30fc1d692e91d1e1eac79f8c148b430afc1e392a520e103de07a8129077e160c3b185a1244a4d8c4ab8f610e42485c36486670322040c8248fe7084a107473180bb01ed16863b1936301f30efc2c180f91966255c7b08721242e200436486670322040c2be90491fce331207ad1cb259e04a42b787630bbe16842a785510aa63ccc1038c3f01d205dc1d6836d25d200a493e87ab035a199c3b38ec9127e32ec08186c901e9168609485df259e0efc8e68f2502ee03a401481ad084a475c4ab85a11ec117b63339048822715f42b78cc5114e14ec26c84250225177e96783bf0ec64d8c8e68f2502ee03a401481ad084a255c7b092170b431b243338103209103e629d84d91e66081c07c818a888f01c4223426f87f24caa0e4c6870d561ab472d8e590c6e170c4148674825347a4094876303e209bc0e4922505b632cc4038805101a1d043aa87b50b420de465591cd1e4a413c0af817b01d24ccc0e78029047a0dfc12f8081055d16863b182db03e23c9482780d315120c0477a8e31028e2a640408076839309bc3b183b905b632cc7b0880d0cce1ed49748a8b19560c0418381c916d509be3b181f1151a2e2c2a98cb3100a1d541379225239a3c94827815f02f603a45b68ed7005249445ae81bd04be1b241bf836084df1d8c5c585531966201438d875510061f7c54684eb16f60dcc8e6815f1dae072c0e7911101063c9406991cd02be2a345bd8373171a41c436080e302a209bc37286e1033a1a1c2f6904b1fc113c6314884c83934be45ad41b38afe0f2c768847f03660722094c7630b0604a434384e58e0e11d6268851b1cc50b6e2a88553173d04a609482db08ea472c967876316fe2e1c5c085531966200c75d87df0d924734792865b02be05dc0748feb00521aec27483f916fa11e628d906488eb04a416d91cb16f50b6e3b182db25d21ecc3f2939d06b22e7a16dc56d259e1d8c5c68b8b172615443608f690ace4734792847b100644fc0af817701d21f7c274802907f22e2428d82db08421ab4231444d8a36134213ec265046e3642137c5510b0615b43838f69239e200c32091a88373068c0144113805203a479940d18956489413782290372044c47880d082534b3c8f1839f042e06a4094827d0c5a46e21a2c2392642004a11cc0130e0608e41a2844d0d3e2baa226c0130e060d143808c9104720afc7d5806302aa0e0c5f592cd061618640458e271ade117c2684345802608e434f806300261c0411c9117057e3eac1c192cd05b203fc22680130472445c07f821b08e908e600987010e06)) (q (ReplayFast.packedGroup 6 0x190492942298642099c24140cf819e052683f8022819f08a425c822904f6008c2578149046601d48f49117019e3ee47928246846705240818229095e107413d802323d2445c007801f0466116c159851120e21b443698247083e1f8c7cd846305ad0ace1719177048d08ce1598232829308a420e857d004605241e083dd06a60d1c1a890490a2a3a4c2a490068293008c13d822908aa107422d83c107ba052428683ef0a22152426b86051f7e0d244b1414980460f041ee841d037a0d547e985411f7e4ed47128f87262a052222dc45d08b609fa22ac41d1b8e0acc2c688010ece3b2403b9391250246b436485ec82bb0e940ae88f08453008c13d84a508aa160c2be84990e021344649856301fa0d34114848a89532aa47948a9a894b008c13d84a520fe0302252c27b0046371c6b287010917034c2be80230b0618cc268846701fa03b42458489069a00a42128403094a09fc03c83c120fe47cc1a983dc894b2f6c5da85bd16bd11569078cc7018111367dd91cc84f7008c13d926888434c0c1b0440d91263bfa1cfc3a505860d7c368809a85eb135c17a4297847a0a5a03fc42104be01fa029c1b500a50bd636885ac85130adc26e82ae850f007c838427b8706008a13ace591c2a09ec7124247883e003c8ae42459d123a6c13a8e7c847f08fc4134235857e499c05e8045239108ce9a78076842f0e94160933e833307d43be40f5802e484a03bcb591dea2da202ec01f001e062a016c2d30bc20b3a015c5cf1cd1008e015872b00ee15f4016802b0046017425c85e30b1a3934400925512f644fc361853d0512108c8ea8b8d17120fe45c54077805a00ac02e820d09d6160c25c8e630a52070410b81a9050e128c24f8dfd1baa39c472b815300ce17d40cc402d80ba00b40158d34805b008c03b8a350046296c016831d1de901de015872b00560174191802d095610a420e8e571cc6117422780f51afe39343e08f470652383c7188245027e04f46d68fb11b8500ae84184b30056420c15f805d005a375c07b865b048a08f47c082348057420c259908300ba08cc32d80770afa00ac28d81df03aa076c689840d073e483c3528749052e412490e8541017a091c27b862c8057420c02e865b00ee1a1c19184b90bc6396c72286ad0d4a172c7128e591cba17ac31b8647103e2094282871920ea00ac1948dbd2686381a119d083096600b402e9083097208ca011c05d004634d4011805d005a420c33a80f71bae08f41228fb1046b0404066857d00ee19fc25484ac84630d3411b4023846a12cc11a8687004600b417a831d00ba15f4118844d0a36178c726865b24aa25ec89f8e6d0d8614ec2e58289049e17a42118e711cae18dc323881f1c1233a46bf81d50bbd113611a84b91b3e008a118c05d004608d42be802d05ea0c7403b865b108a146c0ea81df03b6344c1cf840d241e08c2206c4250cf50e7e8f18217073e4d0c19e4235a1061cac0118583089a00b402e82f500460c742c19083095610a42be8fe71cae03d43e08f47046a38c48f49333076e475c3908103032208c211ac32304da08f47078235066a172472684551cd1008e01184b30046103401682f5063a0174252865b0cd60c742da440d9cc6008c25c802d00ba08ce03b80c10cb608f487b80411f6500ae191826d047a381c1948235046639142e0802b0819178e20285e30c7d19ee05e9345008219ea335c65b03523f4434e851109ae1bcc21186c50511179e1868301060e2ef217ac05d05ea179c33586758ac63f0414f466b85ea01742f380f70cb6494c82745e78b060bd43f3805c85eb47a417a85550bce0ebc02e866b0c522dcc1f98b5906320dfc11e9153067a1aec0af8ec30ebe1d0c3f0880319e214c47b4466b85ea155493c87b28ca70c349a345018c02144217ac2f508eb12cc20042f585ea12e42c1802d23d2163440687b510021d9c02e87071a32413c9a985830cd6194c1eb8ef506f211d453a42f58afa00b48f4858d101a1ed440387d110023b243b3805d095619d415f867f078e413c14f82f51e3615241a883530a0119d62be93530b064d9c33a8b1915e62c6c58b858f23ae0fe40c881030cb608c42da840f1fce10cc1c086db26aa38ca33ac3011a8a0f5c33a836726aa388233acaf915fa0fe457d466b861a19761808b208ca72c0c6918b208c530c046a845f9971a2dec94c8af68bb715542a88b348b9f10ac72b45c382e23282297cc5516624a6461444e58a76135c37781130de113762ed862a882f0c04610405d80ba12cc02e84b909ca00b48f493530ada1624401880d0e861ed426e841523d21394016935300ba15b42c4880d0f6a200c3a1865b082e3c2c069818325d227f220bd3530ada162440687b5082e123a272c02d23d2017432d93530a5e163440088030ece1d0c35185c309ca2bdc6a28b148b872dec6a28bf08b6b1a1c7318e5b0d5a1a947128e591cba17ac2e186370c8e207c28290750cea36f492882dd093e426436491031c2914be01691e900ba196c351858d10061d0c400876726a614bc2da83011a8a4d1c1d78af48b6b2fd48368b128aff44ac94c448f8b06123a280c49f0a291396138937b02e2317226eca551492082c50c441593fe4a64521441394d63bd451d405d88020172201c403082610ac9ee44139ca210c46ba44039c86391c2178d7280bb) (ReplayFast.packedGroup 6 0x15b42e08553175e3bd402d8b748b83154c2c488030e8620047648767250232ec0c886c9123617c477a8f3f17f2330458e42dda22e0b72226d1f9089916f62d8920716d90cc61e382bf06620a7a2dacb3715ee16c61df8e8c8b5b1b3c928458799be30aa115c22b1715151626987a48a7b02fc07b45138ada0ee4289450d869a41c2285c3c71f49008e01180ae8a0b0fe45be44f7a32208120c5c19903150c7e18f824886df0e44720854506de3f2a011c05b004513761e1878110020afc97643318cb60cc224cd1cd03e20f0424c819920e113667b48a7e895315b48f686f485bf3f9c2a14023804602ba161c55503ae2d2a0e4c1bb1235008e0e493610586008c4b581c916e22ac42be83bf12ae163425487210d92200c0c8874312362fd43408b190ace41c424a834c83930b7c26081d703910b7e1de802312d6130416182df27362e9216fc4c105860b7c77a8ae285bf13041618023077a4e6c1de856d1ec2255c997934d0cce0b7c36481030322246c8248c4519822d2c0f88567219e3892256cbf519be2c6217cc2f90c3d12ae20e805885d742c402c42c380460b0c38084a70b0635a216ecaf31aae2daa161c4a70956453c253802312d60bac16184ad15710b0e2c185290aa615b42c4880112d615f426e82dd09523314211842509b2135c124c0bf0fc60b4c16b82c311e2092404d42dd8aa615b42c488070fa2200c3ef8b6f16e62bcc1fc826f05ba35645b580910d760df418c915316b113762a9856d0b12201c3e88aaf15122acc1fc86170952103c21942eb8aa6494477a84a70b0614a42b6858910061f7c400802312d613741758b9d17562c0c1fc826f1ab22e1c36c85e306fa3a8a26ec5531dea15b42c488030e8620045428ae915322b6c94c806507f22b142f18e96895b16344008ec90ece2c845bc8d57250232ec1f68bfc80b33b243b3857d23aa4a0402c8cba895315b42c588010ece15f48ea9391250201662a38058894f12ec05740a9877a2a2203fc0a900fd1296360890c890f15ac2434039878e00e200ec38d003901a62fd806889330f047d2445986ee11621a2c0af0689123e15f8862848f04dc12344878aa2161a231c3b71e0911561d784fa8753196c379422b837e2bea108c555075e08aa0e4c5530aa23212044c3091a21008e1d49361075202240118ebb1f2617cc2c1921f0392398a011c02301120edc2b7858b10021d9c10891d703223aec3648f930cce040c2c187070b0641247f38e62867715542a98b18804702241d491e916e22a242a983b90ada162c402880d0eaa1c6c3da887916d6169c57985830632008c07984f1040a1aec0af83390676364c243426f87f2038a044c3a923d230045b683bf0aa6255c556856d0b16200c3a188070fa2201438d88010ece084404481910d923d8433392170206300c82484c1081e107451a826f17fd02260c98191077e154c4ab86c91ec2199c90b81032092103c20e8bff1812253c2c187070c2e40a421b81c3038e022437280250d7607f44268b14875311548f483a908c60b6c1cc80650b61118e1d4845523d20ffc1da856d0b1620343da887907c6201438d875510023bd423180651955118e2c18b69170e008c2d3823d1606265c278831906fe0e8444986bb02be121a1d4d36307520ffe26080ae87fb0ffc1fe877088b713c407993c904090ea622d83bb0ada162c40087670422064422a93411dea255c52d86c90976118c2c18707091e0d546ab83a903e2159c27891cf0bba05242948542891f316c2f1922b18d1116e8f48ef508b62e4a22ac48308b6123c8f484990ade162c4008ec9101a1ed41da92af206a12a422a8ef51589115618c837f0ade162c40187431002008c11e833d02be3b0c77a8a8508aa40fa24cca910aa63bd422d8a98891f47a45648a8d0aa63bd49a08ad1098227a2245c1530049120e2a9855115b9118e77a8c6288b7130401144558742265a1f1c2fb1a210ea677a8b3a86ab3bd4619435382d230b216ec61707f210e215bc7b5193509d605f8efe846704fc6b84041808218820a4c57d225d011615882b7008a02ea057c023029202bc8914055857e0152057c0230e0202ba07ec0fd25f100060008233075102be011814909c6008c0a483c3057e02bc13a856d1f560d9c1c192cd26b2162440088050e364bb450f8a19142246ac506427584360526011814904ea443a0a4c275004605241f183e507420d4c724865b05ba0b4a1a9c149004602bc45884b9091d0d1e300850a85d70194712427580461c040a4c14904e909ee0c48dd484f30a2c73e427584f6008c2c18275216215f41e091e907ba0d4c1a8834723e614542a385490756401c1758e93095e4a1a13ac27b015e160c1aa827508b614a213ace151c4a09d413c863308be35da1aaca2b0aa20d5220fc5531de90d565188ef514410b8e7a48cbd05a10a461f4862a85070a441418e82854b473c2b382a485bb196c46c897a8567491c2f582dd1eb10a9604c87e284630f047aa40af804602bc99042298212041438a40fd8afa129c118405584ca08a402a83aa819f0a946c840af8046033c1e182bf1f5602bc3328f0b01fa0acc1d5831f046e2192159c6651e1603f415f82d103ea09f402a40af819e008c7d583c3057e091c1d58f5510ca0d2c18f82371d621a0c0db87e3015d091e000877f0467))) (q (q (ReplayFast.packedGroup 6 0x12fc1a78599057e0b8c0168045002e484c25693c6808b0afc16785af05c612b49e380c105da090415582a7008900b615f82e3005a005c90984a3278d00b615f82e3005a18ac15f840309470f1c7a04403857e100c06092f90946218a1a7cac714f627ac271834e89ef198401f44e18a160e42239c47309c112b6341860f122511ce8af84ad08e513ce15f83c72549138e563830d13d513862af86f1095a15e425f859b04a61bac25b845309160fe45658a7f09de27ba256c4b70abe12b471886831ce21a3473492f90c6512b615f8d190de21f8c1e380988917122c557449194f22b2c0b88aba891727ac56384ef14f5114e55683b908a50b0e1618aac87b30f6454d8309155911ce0b98e3088bb42946fe4453955a27940048a7482e7114c556817313c9114e181830513d10f6618182ff153d050e06e814307b209c2161c36d155506fe940848b127d058601181bf02c208ae2c187f2842f0f1406d41bf845606fc1e2816101b601cc2b682170a5a15541618b190d9e163440087e91f0a13ca10bc07308a625ac9be8801100e201476487410f1a1c743aa871b1e52117468d837d00e6138c10b8a390bda00145db445da6fa20047648f2910061d0c25687f90cce419a229cb4b0aaa32b4401874319be31145a58cad10023b242719207183508ae011816100e6322411583eda29e03fa115cb470fda15b46608589188220047648f2909c6305a0dfc161045601cc1f681bf00e616c49be8801100a3b2438d8f2916e2350c7d58b6106ce17221f6d00d174908ae0b0807300462e846448813004615b4039858926ea200433887671d92170460b416180460584115881325724d8c9c1888c845705840118813037f403416d4161837e08ac17881bf02c208ac011845301fd0586115807300460bc40b08c40845715b4039802307da08ac9be88011d921fa422e92b90d9e481c62e8ef71f0a300222ed37d10023b242d88b8b0e020df4903906b16e10fb6039802308ba0fb49be88030fbe01cc01183ed257230ac1428c5c88bb159c22e85b126fa2e2c5bf88050e021c6c27086ee88bb16cc62f445b90b23cb477b422ba22e317a0dfd353045601cc01181bf05e22d1a0dfc1bf04574d4c115441388261d6a115c0730456116c22e937d10023b242c29207063221ec600445da6fa200c3a192b90b0e2cca22dc22b00e6008c1f6d2b918bd08ae1f68073045615548068afa84570fb401180730b0611742d8822a87db008c2b680730fda2d1c62f802300e62e841df8cc112ae1c841f68c4088271fa477b43598cfe20b2096c3c903e60afc096435786fe48d2142c6c12589028618c837f047a0cf492c9152811303cc1bf823d1dfe224c16082850142097c8ba407380e60f342a9802306ae022216ec3750501022616e80730aa6008c1788063229e154c22983590aa60ee46598f611002199c764845b0112104c97c81bf163902260448375004e2d5222dcf29037e2d52229c3cd0b06196c75d8cb30d9220343da833108b6114c20983e306ea009c58e4453847a0dfc87b8d13225203c47b890bc882706fc58643598ada1ecc3f2869a85bb01cc1e6855300460b741abc13705e2004a194c0d308e613da16ec0730aa6008c17882dd00c606fc8a78b2a85e31b3c75d42dd8aa605861d68512825b04b47aa865701ce052c8b6412d857e0f240f88f0b05a203a402a83ab05de04b4229407385ba01cc0b080230aa607c41ac88011d92066400985bd078e0afc36787f90042199c17841998792036a0b0c02305ba01cc00985530ada16244008ec910061d0c0b0819903e61b3c90387f922c20f24010866707261c2c58a82bf05e30d5c178419983e627fc66f83c90d9e290c779866e82c3154c2b680130b12200c3a188011d9216c42da85cf1425036e2b380da80e70b74209856702c201ca03bc33509220ca2039c58500e60d644008ec9100a1c6c3aa88070e3a1e343a08553004603fc90391cd23f2008c07f85b10782350c0cc8b79000a01da2c2c0230b061172039c02301fe154c2d8807288bb1c044b440738ace22c48fc91cd08ba0f14039445d8ada154c50f858510023b247948a0f0782066615f80cf033208da209c2dd0bbe086c2ef83450bd6104c2b685530b0a201438d8755100e1c743c687410b96178477a845d16260df468d82170be217b614a8e4888bb3bd42b68585100a1c6c3aa88070e3a1e343a088011d92237c00286cf0ff20dcc582866d0cd21b8437183830d7e1b0435e86170d1a3a443968b1708ba113c3de8d2f1b0517862b6858510023b249038b208b9715b42a985e10b09104e2a984130ada154c2c288011d92456c3fc44138ada16144008ec910061d0c2f685cb1a02104a2f8c005160917b65058ef513f517ae95c85de8bc3200476488030e86173a2efc3450b66154c2b6858910061d0c4008ec90b62177c77a85e11f560afc000823110ca0d2c75a8eb10d061f8a2f0c5530ada1624401874315e6283c06e887f16e5177e5818a1f0b9f1c2c2e5c39322c10b768a782dc8b931b3c87a45c1a246350c2c191ad1fe6099c94685230d161a3472d91331cb10b764b780230ada13042a985c10b620b745c98ef500b62db216ec5530b12200c3a185b10b923bd402d82dc8b932c0c66f9117170d17062b685530b8231b45c7869b1dea200479f8c048b83) (ReplayFast.packedGroup 6 0x542018015005a01120cfce810246067c0d280bf029d015e2ad83a6808b1c1c7188045264a2ec2022c303264a2dda016c0150162453c20e83af00ae275c61381b5008a00b48558c5101a6057c1fd405783de02c409b840d067a0d9c1b68bfb00ae10ce12f826102f110765ab840d163d04be1d78bef06ee04ba19ec3af077216dc3d693c10679106e2ba841b075e13ec4b28bbb06ee0cf220dd0dd120e2c7a19ec575075e156c1dc85b726ee118c65087ab01be054c3b380250425092633883031d3d05e61c3823d0632454c19e86c302f2092202bc3b900ae45d43d592e917f510362ba83b90ce20c0c27d91af120e0e541d783ad10b60d9c5968795254e45d2201c2590342123c1c3811d022e3d9c01442a98a221a7415486f0830305e40c0802887f708f41c6840c87b30c241818bba82330b0408c43338eba0b1218ac4d50bed08961bb8bc48447088c11287a285d319c4182840881530efc05442e385f6415216ad16110a64b02169d3810d9e216438d86788587185c34842b78aae012a14bc5571b1509f68d783ad06da0a5a0abc2bf07860eac79291f9239a055c13e8128852f0adc42f42958d9e2ad212ac6cf150106f62ba81ef0a8a3312097cf3f025d06d61dc875b0e86019481940d78ab60ee411380df01ae16dc65087ab0ece3b24085d2070215012e26a85d8802b012c25e80148097012c2d98014809706d400a84c1002a27cc33f8dd701ee091c02584f3105906d65678015098227cc0aa8ac3075a2adc1da836d06020f3c3d587671a8a2a5c764920721ad036e6949184808b156c1da836d1c164ba41138ca10f56037c06b87670215005600a8ae1036a01144f980db156e00040de821b152d06f61e182bf02aa2b0c9768ecb0eb609c45418143857e13cc118826704ca04a43f18f0a81b700540da804513e605545618ae115de476454b83c50b02036c7688a830206050a022c1b512d600540da8ae115de2a5c8a78a83037a0f0c7d582bf1d960d2c29f801b1342096c0228ca4837b2bbc1df857503de2adc8d7885710b6217438e876f127e044408781bd05fe350c55341bd95de2adc0de91171585088614a84a1052d06f63a186710ab623241d8937b04021c5c0698f1d0c82191432182d30c260aec2d183150f1d06d600a81b527a227ca0dac015036a453c54181bd24aa2b0c95d827a837b2b3c25d8aef15b2185c734862b0bfa180c71883031ca62ada0dac707002b00540bdc3c1271104e62ab83f90c82193c274407b892614ac85b402d8ab6060a00ac01500f600b45548ad115722b8c81a87ab0ece04e4542915f13ea35140de413995722b4455490350f563b241da916115da1eb43a1876706ee233c11390ab01be035c08591e91531042e940893f02a604443fd402d80f600541ec802d155a2a7c338861900ff38ac7de8e26805b00b48af807b002a04e403f817b156101fe8af83d900fe042c20e83770c922a1a085c20d120e47641b3833280ff0f6403f402d805a0b8c564402d80f600541ec8139005a2a8c5588a7d06ee0ebc4838edb021504e603d801507b2157c37884730c822a8c55884590c321ec438e86710d2501ee00a807b15722b44571813922be27d411081b5037b192454c41b586020ed46a28575021a1db47478ca3253a1e541ca83ad0d921b3c1b382e5158a2bb4126823d20ae3d4c1b0935b036a06f4373812905a908868af92e713e904e65688ab9150a13bc25f89f480f7005403d8ab10272457c0bdc9ed23b21924548413995920ed41818a7d075e0f543d58ec9235e4514085ca9123d22b7a03dc01508e601ec556802d22be27a48ec8649151901ee016915f02e601ec0bd82c304da100c33883b90c2e1a5c4188833106a20f476487930fae1f3c3da8ced228a1bdc17486290a6614ac36586cd02160e54173822104aa1e143c387c7083610dc219813907f611f432185a2883b19c41eb87b10e3a1a5c30b8403896e192454742c38c922a220bdc64913c101ee016915f02e601ec8ec807f896e2abc03f82c30bc6139c559407f8c2e0f5c3d887af0e3a1c6c68486411fd61aec372407b8aea0ee44f28671235e241c27d905110ae216c1b3836d072a06443ef879513ce0b9c03d823d06320934081833f13de0cf41ad86bb0dce155c0af817b07423be416a8013025201fc3c189ea85db09348ba425184c2038200ac4bf05da100c4fa8aa915a20c1c1dc8ae3057e0fcc1bb824721a61eac2708a850ece3b2400a916115322bb49408cbb03221b241288ae908f618cc56d83f90c3a3a92201c2ed097e100c5648aa313da0ee41f986190f563b248b08adf20622a4456483b913da2a8c1f987ab1d92458456f8059083a18cc56980c1011e35e2201c2e3069f07c482785a086670ee44f089e306ee116430c87ab0ece3b2494091611976064400986c904a218cc4f5847b13de0fe475242ed897e00041768ae315a227d41dc82bf06663bec542801525f62a62199c36d0a162b12176c2ed002a0ccc97d8a9086670bb400a833325f62a32199c4bf05da11cc00a859925f627841868e2485db12fc1718ac914fa27b418683b9075e0f543d58ec922c22b7c97d903115210b8e239802d896e00b2120c3332521011633085d70de500b60168241097e05cc22986171c4e01142fe8944848312fc24540458c56430c33083f6805b)) (q (ReplayFast.packedGroup 6 0x4600880ed068a1b3c75d85550aa62c4c3b18bf481db00441a280ed23960f342c1926106760bc2076c0af079a160c93080c982c20a5455885531d7500464c9801101920ed44f381610ec627f44df8a48802303240cc8301076a03c405783450ad601e40088b270aa60bc2008c58103e6160c259872b00221f2c8e980d301da09dc39891da81e30c041da83450ad601e453b816106f212cc4348b2e8193032409183cd015e004c2b591cb063a16240788800824703241da83cd024602bc3b18013022f05842b589ef022e3da2091c0c9063a0ed4090c11b068904761da811a8193032408e91cb26a60ed44ab86c9110504762598301079a160c32640c9876a03240b0848300460f34009811ba6fa045e969880081930c041e685830966032438387da819312cc2c18707019103c6764888c8193008c2c184af0a523a6205fc6870b063bd4430854f0c823e8203ec15f1a9901e62aa936e805b3fa481f4029a6f200a403e81f3005a0afc439812107963bc46a4852105de3e6407880bf0c12096c03c87e308c20904851402d80fa25ac0e3807d229e00a401681c10272032432d897b227e047468d82c1022e046a08ec0f11a6d046e16083c90a7214ec0d8815d0236087208bc3c921da0b5c07881b1023903260e38029027201f48a7802d022e47a435d81c124c6032429181231d5205a419c8de88247114c633411780fa04e4014925506320f2468d82c1038e045c01681c124c6453c37686ef0592153c74a834302be061c1128351024508961e4824524b61e5c0218224830f2f446508b0e823b0c6419c8187217a04741ad422583621a220e3c02900fa08f40f983190792346c1bf900722a603841308f1520ae416c158407d8052006c88b807c823b006483b401b9146413c08e801a822f08fc1ec8c2705f62fba03ec4c1005a070409c914f005204dc0e39263022e0894718823f077226e403e423f980e31bc17f8bd0844b2ce45a4841b16ad071e68c9255063209b411e837f1c1e41e419f86c3091a393419a87731dbe071c1d0896304c2415c2ff82b0838f09b416882cf0fc603c42f482611ee2117470e413989821c1a08bcb91160241345d4407d87b2323a014c05b00520f044ef802912d601f2064cb57163e2c3c9878b5280fb00a41e0914f005a07040648c4317f631445968b85201a19c42ad8c4d20a246b40c8885710b2216c3a187cf0e361c7425d8c3b0c2e0b0c4d78bc5070601f436486e3038a071c12581fc80fb47cc1af8361084601f4190831e819300b41b98029229e4ab4016813902ce08945d1811708e60322112d14f027200b42ad8cdf0eb61d7c76487e1044a2ec45bb83bd0ce21bec29884a5175101fe17f807e844b00a48a78139005a156c95682250193337c3ad8ec90ece0f0494091ad077e24fc65d81910d920324188903f06ca0e0c17540c98be6337c3af87a10e7a059c1d8832b065a0e7410f85d10d5e032431d82e10e6d08962ad8cdf0eb63b243b385751d4e308c6768c90827300b45a48b57163e2c042ba8ced10ae1f7c25d8b4104de2d3a08bcc1917464c746434029827211f409c802d0382228c08b811d0e0e006c1b784f3017e08fc0144125824a06dc1794139898204e4112896f172108961d38139805a04dc09c8c6f180e30c463091af10ae1d0c8a7931b167104e60e092bf02720efc11289071832011458f42259916314408f8b5682731c1c0e092bf03e2159c27891cf0cc204e44838bfb044a4ba42be84e50f56331486780588273159c0f88c5125d2382c3d58c9100b212540a4412f827204ba1d3d14f005a070495f83a723d22ddc58084a317510e9e01681c1257e138493881890a4612841d3848a89c32cb46248bfb09470ed44dc44a1805a07042918189257e49c4245855b1f5a0e5c1da8f27183d122e5ab8b1f0606377a1cfc3a1074a0e1c1ad426987420e040d7909b26ae0e7c13488f088fb228c08e853d003613ca016c4c1005911ce2ac8c82805b4de4016907f0029114e22983b916a61b3c8b08379224d114e1dc83791a7e1fba21bc3bf0d9e26a220ec6cd0e5910367f785b6880715642e143d18caa4a621d3cc83062a321a10ac3bf0ece3b2496841238246085219ec37b0063186401843298ab20c6483c833f02be1aec3b2402d896a00b216fc2df20910b4e0b48dca844b403461141a5a26a216a0cfc15302de00920c0c36d0449053e1bc8fc2825f155c8318a9d0a6a0ca208fc55b1f5904661c08809047a344c08acce705820602079c115016206040f0402d805a00540799325174503ce0168c61191615d48a78b49075e13ec02d8c1881af03cc1028177259e23ec0a78119023e00a2016c015005a035c02d812f264a2e42097cbd1180e31bc8d7885b0e3a19c44d740d7802a100c01680150162035c0cf8b9081af00b400a8c6f180e1c1c8d7885b0e3a215c3ef867101620e1c25d8c590586035c3208c6b0dda06bc35d81e10d52319a06bc2c320160b4a016c015005a06945f7812f06ee035a097d14f034a2d5c10d812f1761035e8a78b57184e035c4b78bb081af275c06b41a580b6453c09b833d06ce0db420d837716ce06945e2433da29e0cf41ec83a7264a0f641dc8b77160219c41d783d10f621c744d743a796ce2c3c8f483af1db62faa19ed14f026e106a0d2c3c9240501160f7833c805b) (q (ReplayFast.packedGroup 6 0x440eb811d0aa6154456e84c90d9e44044f741d7876a046c2a88a9282bb03240768011151a009c1dd815d159506e6564817f8aa6046a0aec551023503b6076809e81df15442d6409f804e13ac1154027804e02d4039c0c9004e027c8718073068a4de406f40e58e861102039c46f00e6107c576409f804e027c23790e30045027e013815d03ae0324057838b013e0eec25a93530e42064492886c91235027e84d817f23460394077828f0372027c0f041d7804e0324008815d015e12d49e7856d174a3ca442e87e51ed22e7a0aec15d015d061e0eb8baa81bf058456f4027804e13041a240898aaa154457e40798ce241f2013c18701920044044802701be07f403c8b55047f0ebc2aa83bb0f9101e606481870022022401380df03fa0c0c1dd856f00f22d342a88ef483fb2cdc2aa8606838f058456640df804e004406481870112037c0fe83bb0ade12d401193530b12203425d87b5038e0ebc3e441c7a06a2c4411e838d01623d440e382b8842715542a88b5083fb032425a93531de9037e0c380df0b0612d463184bb18d2316c1fc85e30e0e393206fc0c90022061c0448212813b037c0b781fc804f004406481870112009c57f8baf04962e3a013c0110192061c044809d047e09145d58b030aa24e740138ebb10060d9c1bb86c90e862da418c81af06be060c11e83a125fd092e2b68454848b4de416d8ef4847f0044064818701122e4c109c5db1de902762c1809d0045022611f856f04263cac658816115be2b3434d880d0f6a40d40448aa4847f084c5d78b8f0606472c1cc8a948427472c7958022830f02bc00940c9830e41fc064418782f22fc4109914f162600445b5813712922fdc2b781871ed1084e0bc801116d60d1410982251625084e008817916d61d8c6718bf4842333849be419f816245d20c3c555076e15bc40088030ece1d0c2c782131d86067c0c14179819200440bc8187239602fc27c4187830e2dd42b591cb15e615541c5937d1002200c3f4874302360ecc1c981ff16e6057c8df936503221b0c48d93ab2469061e9e78b730aa2472c5798b790ada3da44008803100a06bc76487430e36246c36486f9072607fc0af93650d7619e42538b6e82f300440bc8187019208448e580be842308fc1db856f0192162440187432396046c108423f980a32fc4008d531805061e5b68b750772046c2a88b7282f30ffc0bc40bf8aaa02fa0bcc011019205e40c380c9239615bc11f83b708020cec2c488030e8608448e5833b0235084658e82111d860e34121c23d02be41e2108cb1d17720ddc108423f8192472c6028b15044b3384656421d88e21e420c3cb6d16f22dd48e58af30aaa32b4401880d0e861ed4761818308b2057c06983fb16b105e6064801102f2061a0e4c381035e1b4c1b0860f0a2105e60648401015e4d842b7858910021d9c1df895726ea4a0449f86c90cce0644081838100b20d8444b842502f242c20e3c5b922f1061e84d84eb0b062db45bc858d101a1ed422c8b590632090c383834524aa08f41348ce704e90326064818717f203245558011201a2daa0c3c0c91556058425a80ae8193445c064415d896a008a091c3c106320df481f40c9824612d401180c902b9048e0918345096605749b082f08247160c05787f28023264c00840f38e86200c9be40bf8aa22c6a008c011017e03cc091818712d605720c3c96b0801048e05f81231556061c0398bf4830f02fc09180f317fa1634402871b068a3c1c36786bb0cf212bc5f9412382460df4954412381e6048a0aecaad00e63002091c5830e0e47a44b440f3817e03cc05a81b1155503ce05f801101da2ab205fc0f312d603cc09180bf002215b42a58b230aaa4ca410e8c2e8247061c079c993017e0044091834501e60ef40eb81a9165d03ce091834501e60ef40ae81b19eca05820aec1a91645048e05780ff024606c456287630d9e19c455f85530951048e0d892b9157503ce55d8a771eca0ef42aa802302362b02076c4b302c102fe09180f30246004405f815d078a46c466380ed047105761de80bf02ba004c0d4c5550235057605f83bd0aaa05741c6889f0d92255a0aec1a9079247941c08ead26ad02fe40891cb0ada02fc5998553015e087459b40bfa39602fa091c01102ba048c00881c9038e15b410b823f004629f41128a80847f15b47b28a851e5221743f284d88393071c11f81611eca07241228551169a4e0c90342459dea49443678b54839307242a881d716a1072692886c9039108fe0e38d2102c1071e2c181c714f227a42b3823f09662b447d0864110c108fe2b680231592004c112c553043b47b490341c782c206c405fc9ff017e12cc59d41b18ec60582091c123030f00440aec15d0ada25ac0c384b300462b34367920710b23cb474081911dee2b2a0c3c56d15a23ca442e880b1595057625a816082471554078d2510d9e0d12076c5550b5900460089325024603b455580f102c1048e008932502ba03b40c3802302c22afc5608ac50aa61b3c0914187879a10020aec4c1002104e636784a881e312d400840ed802203c407984b50046058455a8ab30ad61b3c076888c81e3004407880f387920c648f28381034e480429380f281e3130425a802302c2453c9a980f104aa2a14091c671095103c62b683af24a213ec3678aec81db2164796918f1d01) (ReplayFast.packedGroup 6 0x15b403e80110b16200c3a1823f0ada0ee433e411780b601f40088c21062a2c82078c05b00fa0044064896f029103260e38344812f016c03e83e71572085c02d807d07ce03b40088aad02e6025c2a88ab280b7032402d81b10b1a01f402d8161019234842338581002207cc40088031d921d0c3ef8f290d02084c5a8816b0ac6153406fc4d32579032602d81610966016c064807d002216344008803101a3b243a187b51e521a0467f8b3a8193016c054c76302c1016e08b80f100b603241de807d002202a409b8175088606a47b280de82eb29fc2a8811b015e2a02054c117019201f400880a91dea15541704117932601f2078c0c900b601f44b5831d01e1016e064805b08ea04dc1a2807d0022382c09b8345077a06a40bf8b3280b703240ba805b022e12d42b6807d00220eb427d84b313e9045e25a89e880b70ef402d80af022e018a0bac3bd003605d2064c07d042e05e403e83e7019215b400881b9075a13ec31487b30fca12cc7b48ae883730f9c56584b30aa23bd4568417980fa0f9c0648011026e02bc00983bd1c1606e2064c0ed0192048605780fe81930ef403e896f01920f9c2598116819301f43b183e705d502263ef92bc80fb071c0908089141e032403e83451c162db44588f6515e6110c13a40ef951a22cc5bd4089868a03bc09083bd0112046a0bac2f3068903be0908763077a03bc1a241499c1628d2090c121096601f2090c12126a608441a24121815e03fc1df8121024a4d8408d4121877e4d6408d407d829201f45bc83bd17561544090407d868a05240ba8f070d7605e40648b732026121c03e8af282f33bd43b1808882eb0d142b6817502920b6c2c588011d92075c77a817883af09746768b7116e6110c57985671c72075a0bac56d0292287c5078ced10ba1f947b48a18829308b41a240eb83e2158c233857d095e225c17b854d069a000c0ba80eb029240ea0fbc1f702690bce18e811a85d705844fa841f13d90b862a88a7e83af15440eb8f68859f29e41388ac88593105452a42c39e060082147ca730afe2a4a08ec11d13cd09de301836084eb0c5460a42698922092c1a9425582e2373a125c16702d62cd211fc269162908062b58589101a1ed445985b119fe2bda0e3c4b500b503b6795805a81532a142bf8ae880b702a4076805b0036071c26e80de81db130400d80ed038f08b402d40a98036016c0b083bf0152006c04f802302c2071c55f8e0b15bd071e00d809f0046058410081c7158108062a9825500b5071e2a9821100b502a6564817f038d016e02d801b12de0584548855300462a54054811a81db008c0b08ab515da107c06f40d79c162ab200dc4bb0035009e275819a8037016c83f801b1e3e13042c1870701ae155409b80ed0236009c100872b1e3e155408d802704ea3bd45ff8c0b06da0112100cc5b049630f2076c4c10b061c1c00d80ed12de1cac13b40ed92de2e7200dd07f003501ce2b685551d0d006e03984c10036185c26085830e0e39a431984f701d9006e06b85550ada1f642c4880d0f6a200479f8b9325d2006c5c34073a0fe15b426080d70aaa070409b93250b1220044018ec90e8601cc1df8721242e4e040138201019208fc1aa42019d921d9c2aa81ed076208049bd8223018e00d40b1828e80e715b42c4880d0f6a200476482c325d22234039825c85872e4c77a8b6c849715541d7824a847f08fc064428f8216009206bc4c101ad067e1c0829e830b0eb417d918281af41fc06b819f05862bdc59d8185051e2c520c2c56f057e0614599869b1e7e2002161c19f0fb22c5459d828f883e12d4599419f851e25bc581819f04aa154c9bc8b4a851f067c147856f075a016c9bc82c30b561a6a161c4fb16310a3e147855326f225bc57d428f833e016c1d6856d07d64c94579419f833e0edc1478b2f26f22d2c2a9801b0236009a147c28f0586107c06442c3833e0a3c2a991d70206228a147d379164e006c06480271e5221743f28d531689067e1478af5003605e4013856b26f22bec34d880d0f6a40d45788433033d071e01181c6805f0dcc01742c1876e0f3a0a1c1f1028509061d2824082e71a1c0b941b1838206c206fc02301bd067e1c6819e813b155c04e42bd8ae246fa0fac1f509e50ac60648bfa804f0c8c0134179864605e20b0c1c102c10a960f882a4852b113c2df428f8fb20042091c76703de0efc49f81230f450a2e1b89334850718b41b042798d92474213bcb95083e2dba13acc350192107c61e426f88620a2c40e421f835e3b9a0a2c7d70fbe3b4a01ec03d043e0514222426981924a64601425d970e3ca4064425ba35a199c2284255876e15bc1d6889a849715b41dc889a848b2bdc94c8b8c845706340fa9042841f15541d7865283fb0ef46c541d7a08e13320c3c387238d05768f48012829317740a440ed8c5616bc0764125821a48ea091c229057901360269166813f0c8c04f801b023b02bc191809f209e160c2918d0c81df0b6c08d40ed84ba049205cc0b90506360205cce9b04f2361205ac06f0171027e076809f004e032400880b507820df4077914f023a048c4008d53195a29fa08eca99023a107c7958a9081df0c64077903f1002354c57491d913dd047654c820f14e503be54c9383228903b6013809f0192004480681611eca03bc0c3409f8192009c04f80ed02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1584774809282530ebc8228d60824b0bfc17d8a5a82430a243194115847a3bfc08a9078823b387c1198da0823701c421340f78d4a4122014c011005103ce443802081e3004425f802881db004461886c118cd036e008818118620dc45e840a3802229341b68a58812741fc03e40878022356a03ec07d01464b3c00c8087046e021c15f807d01460f1c66d408780fa10d401180ff0a32028c0d685610ec6458c10489730546151c2129143096e18b41f48fbf05ee01ac8859371070e4d2c712407d810e02a40438707239e198403e4087802203c407691cd02ee3c94094815f0ec6008c07f809307ce357c9e884b901b630441588c19010e307a06dc01127a212e46af80db170a2e8c5d480871735036e1808425021a016494e87ab06ce036a078c0111862319c360876318c2301c07691cd02ee3c94094815f004603fc1f38b91021a0044212805919461f743648de308f23162076c011147e00445268a690d8229643b18a65239a05dc792812902be10d401180ff01260f9c50e84f101da06145178ce7070e097c2f2828281db00443d587ad1d921f7c65d8de30d9211e452e40db80220fcc10582b1178a043413c8ca2804701cc146802280e701cc01180a304ca0f1c15f813105dd01ce01180a9002201cc526802301b6004462891b7178a186418586cf04d62e149c0885910b61c6c38e86510dbd036e008807327a22932039d07f1c1600440118a5927a247348fc817706b100e61dc80da804703b48d980f1004603b48de80391e4a47340bb8bf116d607bc5fb83b90ae213ac36780210d6e15e4258820317ea119415b403981da01cc01c80f1a26e03b201cc0ed004603c407980ed00461584103815f014606ac3b183b5237a00e45bf8b810aae0b5425b850480730c041da8573021a00e46938fa3072a1db43b783670f2a2174172824d0c960d82079d1bd16f6458c8ec8c3281e303b48de80231422290c0f78573077629248e6815f0ec6458c5238a4f056e155c18182d508e2451a077c011252503b6008802301da0ac40758a3e81db264c01191cb002229340928b8481d700440aa40d7802229a205fc01118cd02be0088c48813f00448e58c308047264c011409780224f4201cc5731d1d008e7058023279e1d8c011803900e71c0c1314039804600448e6815f007201cc60c8b7722fa307a039c011239a057c1de807317460a5c5d4407380224bac1de91cd02be0a5c0088c8f05d218646a18be6807300445348a3f00722992011c763004612f400891cd02be2e44630917d18cd008e8e6815f00462e2c5c68b6d0073155c0fe402380460efc01c91d918020a5c601403998c60a5c634402394aa284c8be8a528037131442088431d921e7c8c986f88023006c04f819f0021006e0e3801b01d6008a00dc1210aaa006c011809700220d1401c82f10aaa2aec2d8834101dd00e61a2801b012e05840768aba803703c42aa801b01e6004401180f701a603c42aa801b0ad2046a011c121012e008c01c807301ae02fc0c4858317024f0c057852281af01cc09085550b620d12039c0390242155404b8011158a04741078abb1932035a01cc1210aaa15b42c48011015e0afc09c83c300e600e4008801b012e086c4008ec910061d0c50885cf16fd04e604b81210aaa15b42c4801b10061d0c01180111e7208945088b87041e17e2090c0f1015e025c0118a770ada2ca42a8858b10021d9c5958ea7017e2bd2078c09700462ca40088023012e154400d8f3904222bd2064c5231b9d025e0e383451c16025c06480f111660c540908aca81e3032407880970243004408bc2bf1a864b32078c0230022176c53c821b04010326008809709d600e615f8f070cca479c948803f203600e43634097868a382c1a2809720fe008c9a9856d0b12200476480bf02c2008c9c0828e812f008c9a9856d0b12200c3a188011d92058400882c9059e3ce49c08244804700440118d1d02c1008e0088d1d0192025c0118137015e03fc076c3b9013e382c08d8553157d03ae945801081af086c54540c98192347400840c98022086c00883c7004604dc05780ff012e0afc1168a8d1522050c2a992c7027102fe10d8010812f00442b381f1012e375c1d480f70bca03a402a4097812e0042054c1f10151015615f83c71eaa052c02a40a999d619fc02ac2bf078e3d5478d826700aa039c168409799d6159c15f8583078e07d403e817d0b4a04c415280cf0e0d01f66758567057e07c41e381f51eaa0eac0be81b704ca04c412b402381da008c08e81f10022006c1358d1d00fa20049ac8cb280fb0044764904f27022842011c0230646004433f85670cb60ea415f92f92521008e0e38323002201f410d80970036018c4f789e1004615449ba83bf242e1c8433389570206064436480ea812f1d8c9ac937d100200441e182bf25da41fc4f0407d8b061c1c426832323ce004415f83c70549016e1b991108037006c1a2401180b6032408b801100b705842598096802301f410b807d01da0f9c090807d0022016c06b409780fa16042b6809702c2119c054816100b601f400881f3017e162c40187430d0203c42b18eea81e3016c05f807d00222c6c0b58f690112200a054c0a9012f01f4078896b068a025c08bc07d1326016c03e801114ea0c5455940f1812e03c409b8149022e0d120a4c05b017e) (ReplayFast.packedGroup 6 0x196433187570f5e1b3404580850e363c8c3724243836a02440fb8b4b035219245d285750e660a3460d41f78772065400a89bf190906d625f81a8832b06a40da84bf032906d68d981a8832b02440da8c8918c606a40ca8073237a2d2c1d783b922c2217c3da8629033e306a0dac0910352318c0da9137174906d60d4819500e646f45a583af0aea3a3c0d783190702306c84f8cb90d922f8c1bb8038832b0c8c0ca81a92366318a0cac073035212fc0d4813116964ba43d68743253232120bdc1f722c10386039816b16a102461958091143e012c3248a0a809705ec2b8832b0122287c2758f3d14b60ee4535855f0af607b42ac83af10da038436791611a7e012c039919d10b227d423286bb1e5a0c6c77b819108fe0f2c52082e3267628c20bdc091016a287a070c091143e0cac1bc913713e902d68f480628123024405a89f523660caa048c09114b60384505836d080629aa070c0b513ea02441918092816b024405a8a5b14d600ce0b586c106d60edc1d6857525d247044e887ad0f5e19643ab86cd032a1e7c38d8033065e00bc2e9826e816b05ec19540918122296c1e0911500e502461df80731142024450580b514620ddc162840d0f561b2436787671d92018c49f8a6b137e15644fa937719420c9c01a80c70216290205ac0730122282c1d7837f0b764214520815f036a3ff4535409180e609cc3df80b5065601cc8de89f504e6403403183bf0aea090c0c88090816b01cc1bf80e0812328c435d832b237a27d41bc919d0d920d8484f80b52162290428882fb0122360a070c32b00e646f44fa8243032209cc35d8319201a018c1bc856103e20efc2ba90cb096e297c8ce86c906c2097c1308ee301760384148846b125a433471b4273865601cc8de89f5201a018c2b086f3063207c410482cd067e0dfc518904f05961984520834b206a0bec70087ab1c4a112402c40918a2e024452f4243a5021d9c3d5857506f20a7c52083e313aa090c518426b94be304c1808c5a842b15c422d918483ef1fc415e41a784360b3a0c0c1af2619052e0b882ee824f4a5494b411983e607da05ac0410169036e014809e81470c5405f409f813e09ac05181d706da03ac14140a3813e0d9c06d80a30302024c04b8119075e0db40a587ab0c520ac412c83c7024e3b2c167414b86da0ee40c080a30ece3b248b0801323d20b3c97d8d4506da0ac208cc36d0421036e8e5809f01d6083c1d7837703fa264c15b85750b760d0427d832b0cb6046204fc31f013e03ac06d409f863e025c13582a506ce09fc04f8127878e09640d3930725620e7c190812723321ddc0a5409f813e08b418f80eb04ea0b242ba82150eb609ca13fc26b054a0c7c04f80eb04ea09fc1358993054909fe0d5822d063e0b246a287690e8609ce94c80be813f024c191809e84d70de41b98275005203ac18f400f9ade04dc708827f04e6380c950929f001e3592039c26b00e62e1c0b98f3d186505ce1358073170e05cc89b8ac482e705cc627836f1a7e2cba1b7c073170e1924135417380e647a45c340cb838207e496e4073989603c40658c33076e01cc5978173137e2b12065c26b019612fc52740118022357a1acc01124e106060088180802b004400a432580220c921aac01107e10d4e008859e86a3004469d434580222a5a1a1c01111310d060088a3e867700445bb433580222ada196c01113ad0cae0088a70863f004452c431d80222992188c01118ed0bde0088c8285e700445d442f180222b9a177c011183d0bae0088c7a85d300445a942e580222e6a170c01116010b6e0088ba2859f00445c242c980222e42161c01117610ade0088a1c854b004456742a38022318214bc01118b10a3e0088c4285130044526428380222b0a13cc011189909d60088c3084d70044628426580222baa131c01115dd09760088a8284af004456c424580222a9a11fc011178908ee0088bba846f00445b3423380222f42116c011167108960088b40842700445a4421180222cb2107c0111411082e0088be6840f0044587420380222f82100c01117dd07f60088a2e83df00445ec41d7802227ca0e3c011183106e60088b1e8363004461141ad8022309a0d5c011180d06a60088c8a830b00445ab417f8022323a0bec01118fd05e60088c7482ef004452e4175802230ea0b0c0111821032e0088c51019646cc56240cb80e62cbc06581691895032e2ba8073165e032c3ad875f0ece1d547d48bfd23863b5c5e340cb802231448fd868f188901ce0088c5101962b140bb8a4f00e6058461984b7187a02349558711178d05860bb8a4f01962b141bc900d189e05841eb87ab0f621ebc25587410eaa30f4392843d222105860bb8a4f0aea032c56283790e660582039c17500e505de00884bf18a1032e0088c510196313c25f80228197004462885610aee14642cd80cb00e505d6008870318a105865fe830725f62f1a039cc3300e62b141df8c4b06f226e4597857520e20584527873303ea2ff20b0c01122be3142039cc4b00e6313c0b08173802230cc1df857518a2293c0498b2f075e3a3c5fe92fb178e0ddc77d84b1188905860088c4b18a214642638c45099630f41fc81af0d72055611d840680e70efc8b080f1186621743b78d99158a01cc5278b2f0ab23b320a4c2c31cbd050e6bf81c31ba904e600b92408263)) (q (ReplayFast.packedGroup 6 0x2d61e6813709de058489d8f2122c609aa058c22502c62be405c87030dfe2cc45a18575016a02c459283ad06da09f42318039162e06443648111030e28045848633060e4302058c0b502c62be411280b9077e15d437f8b430e062cc41c0810f0b762c5c8d784fb0ce24764181885b072a28043ca82e701620bb2087c22501721bfc5a1870316622c24319837726fd02d60b18af9044a02e42ba86ff16861c0c5988a7b06f2241c58b810f0f561d9c7648d25250246b48c281030322199c36492b3016a2c22087c16315f2089405c86ff16861c0c5988379120e2c5c1df887908b2043a05cc0b9166208948d98d8702d902e605c82250abe2c947058b3f229605b6187827a817305b472082250abe45ac1c0837f0de21aec19b8b090486398c5a1922d099e030405c416d82c62be4112855f06f20ddc1b68a7b16122c948a585bb167e2c5c3678ca3021a12fc5004163844a44dc11280f11e7a2cc45008a7b02c61bfc5a1830d196e47a459f4163844a15ec2af88e90b35044625f8224821f2c942dd8b0880fb457c8de807c816b18cc0bf409d805205da025d2a320de175415c4031801600b415f83c11d96099c13692cd048e08c43f18eb51f6e199c18584f4801700c400593208063035c04f831f041e16dc3d68743001639046b082cd0702075a005c0b5056e002c18f83b7013e083c1d7803106820f4c3d687430f563b243b3834324be24fc18e80d704fe043c04e8d61021500c6018828900160cc438340318016027c05a82b7063e0edc10783af07a6012c3d6400b841e02d40058341222e0adc380802d238607f4088803103ad0446144838525361d6c148400b841e02d415b800b05121c04016857519da215c025c7430521009e0b6816302ce1fea005c20f00161c04025400b841e02d415b817d068619c4220913120a21d0c088810f01ae0df41e0831903220d6c1af860d0ab234040ff815f02de054c9b2800b20361d34013417d86320df41e083950aea19c422090510e8606441ad835f049a1b240be82ff03fa035c2ac8220816b083c05a831f075e027c04a80390d9e05720bfc6190612389a05ad2b902fe035c01680b51086061488b8288830b1b0439c92d903f902d610781690ab207043ef818505120a1405a4185841e15640c286bb1df202d20c2c37d063207cc9b29081067e4a147b8922919fa18348f4836522a642420bfc99303ad05f61de81a50df9049e2ac8fac8197032c13a83af0421032e1d683b1045902562b880b480f30b3c10b8210805b00a404883530e0e00a4016907f04c5016e15f92cc805b025403c807301220d4c1b9817f005a05ac02d80cb03090256075809481870dcc039407980f20256014809080f3025c1c2838304c60804014809100f20d4a03fcd6f024e372a03cc17f005b0244075807302d6024407580730d821c1c01682631dae1d443a987590e86212c94c84c50516061407f817d042e12ac161402d812203ac039837100fe0ef40168079030900b6383809101d601cc0f683b1062a3c9c94c823907361d6c66383c1005901fe383809101d601cc1b881ad078601e40c281ed07620c54793929904720e6c1cb875b198e00b61c2802d058501e604880eb0125016e1008217058615d40758073065a0f048e181ad021a3ea465191310ed21dac36686cb0ce61f7c3aa871b00b60e3c131405b81c6016c01785c705f100c638181c10052186403f80311fd6030c1448211031202bc18582d28063186438181c1048a00a40e980311c3e3eac17f834080631c0c0148641012a198438083db00620adc03c82ff0682376c76540798c82389c03c906f194a3ac41a041d38c32022c1858d6f1c4e3e2470f40c38e0600a40e08feb03120d646e886c11efe035a03fc70300521c0437381c1048a01fc120929101160c2c1d08d6f1c4e387c06187bb03a60b5a03fc09103fa186494882bf068219c403f40318052350c0fe83c107ba0a241b98701012247a411c86cf006200841de834910f60d0215ccca51d610abe15c9179055d0d962d486d4848b0d941b9837104890d9611f837b05050d2e2af802884d305c405f424b84d2092c59140e180e6059c070432b880a495c4b843219686316c2778c1282270c141868c0281331bbc378809902250c6e1dc83bd03550bee12b817506d60a5a17bc2b1060209d2171c169015d0b3618f80d704fe083c0b882888597472c04942bd8ab231c214fcc5d01ba2cd2148d29901ad0a36259827384e6156417b427f813e083c81b80d684e70ebc83681ff051e05c417b426f86a20c7c1a082fb03f9079e7b18407008e079a101c20701ba080a12fc37f2109011648380448487186470c84588387433499c41a99b9e35dc0e18df4832b06a40da8c6307c206d46318195002a06a4121819127322e940cb8c890aee0f042af870327161bc42ee86c70a6e139435886b50a2a0d9446e835e848706d463181a90e0601cc0ca801504862e9412f8b4b07624a043b487431a02321212fc1a92242057c1218ba5077e01cc0ca801506e6097c98f8c8884bf47e40d481b518c644849c5855f0de2177412181950aee41c42868fbb0d8e12fc29b801f092e12543589048848706a40da8f3d18c506d60fb8b4b032a00540da8091035232141bc8649174a15d412f824300e5097e1dc837902d60eb497486c12382) (q (ReplayFast.packedGroup 6 0x5ac1b583ad056e223c906876300261eac3d6831d0fae1f7c09784ab000501962b886cf2339017e67691af004f025415b401b803616cc016401b8512035c360907f0016085c15b8027235e216438d87390035009e0058341057e126200dcd4303f9003e2098d00800b0dcc36785710035000e013800318aa019462b84d50ae200145c481f3001e02c42ac805f14a20a5c0f69137158e05a418a8c2922c6413c62d8bff1e3e12c467682d518a61cd442b821d00f501960138003000a47a45c44005804e000c14b84b10006009c14b84bd0006003c013805f14a21cd40328c570162315414b8c5b23b22ffc0348519158e21fc3ad87610ebe1d9c76480590e821e3438e87550e3624fc8d684fd09fe0014081866725662f22034c0270006003c058805f14a2316c8ec8bff0e6a019462b8c5500d214bc43f819f158d01a6001802718a6003c058805f14a2316c8ec8bff052e15dc3ad875f198a1f842a480b5209e30a2032c027000631540328437158d01960328857270101960138003001e017c52887430a5e1b3c651810d033e2ffa02fc027000612fc14b402780ca009c035807500be003c05881090ab6337c0348a44804f009c381807500be41fc00780b1020a47ec395810880d741fc03a8abd20fe003c058805f25322b5202fc02700be01ac79e8b7d00eb0f84013406b8eb63b243b3806b127e46b408186671f6d01ae02f875b0ece01a40728a451a8a2fca034c4bf004d0196258802680bf009c381832320fe003c0c48027020a3752013c05f1b0e017c013907f04ae003c058817502ce00a47b292ab02ee05e40f780c101ba022c6b38d6b25e6205202fc701004f0274016813720fe095c6a181ef018220da007c763001e000c0138c5b097a017a007c05f097a009c02f800f0a6e304a007cd43042e009c5ce806514be017c6a2876d0e82043416c820901a62f6c17e8db502823ee4035808b00ea2b6c8de800e80cb12fc02fc027005a000c4588296804f009c343802909a1009e01387030006457c528805f17fe47643248b8880bf01f41a740279e4a034c8e78641097e15848a091f903e2000c9908c5314a204c403d80150a4a2ffc86781b31cae2e2402c80690e761d443c48831108238740028eec803b0de409440038006044406c801d004b458c048401d824604441e68027002600741d780b101b204c40f883ad00062b6c65b83010049009e00e83af01620eb4001802702462e740688172804f00741d780b101b2044409881f1075a000c2ba8027002a1e748b1802582e6413c609401d800604441dc801d004e048c52f8b9d0aea3a3c63c8c13004a2b6c1bc89bf07a6118c01c927d01621eac3d781910d92199c3b387551a4a040c9598bdb23763b5a012c0d9022204c4012401d81b219240f9802701b202c40018111079a458c52f81f70642413c032400380060c2413686870c664302001c1110772036400e8a27061a009c5ea90d3000602c43248b5e803b0074013c4b101b1007606c801d0abe04441e68027078e017c05881310c7a005450a830d196e004c07ec62301fa123a02fc01d02220ee402f8a1500122e5202fc11101b20f3489b80151a7e40c40094027803a04441e68f2102c2005465b8013004e47a450a4027877203640888f21003a058400a8cab0f563b243d8871d0f5a1f7c3a18027016219245b7867119da1a5c37b852b0a621b5c02f8b7d039a2e5a02fc25f232a2e5a013c3b903f2434c02f802682c304441dc80d9026244dc0588a1521a62e5200ec1110aea4bec0b091d9120e13ec13e8a4506f20ebc18c8015003a02c20b0ca370006302a091c4bd01b1044625f80d881bf12c400a40d980520c9406f8e0b01b1037e0148325079a05dc07580df0126095c1dc88790f563b243b382fb05ca3514940893f235a32ec0b081910206199c36492b303de030404583911ae1037e0588029064a037c974410f879a025a06fc7ad0e864a6418840d9a3d20baa06acebd1d721b5c75f40b582e2155c06f8cc480cb0ebc38587430f5a0ee400492e902ea458c0b9402787720ebc0fc906d030605e48b180b5004e0f5202fc2bd0161009e3d68743016241b409b818322c606d406a80d9075e07fc4ce87ab1d920f348b08013004e47a45ca40279d921d9c1d7893f250232ec8d691d900be054c3658669004e1c540874025816215d41d781ed03820ee41e6855907a201942db9377081a3284231927d0f561b3c365816f02ca1d9c7648223002624fc2bb8519037a017c06386390e2a042c012810f862e048a032c0b107a215641d783b906ce043c1ea80650eb6060c8b180010b3a02d4522904f146d02d618680dd03ed0196032929b146e02d4605410f8ab20ebc0f683b90f561eb43b38ec904461d0c49f928122c2060c0ff80c700be054c0b787f511c1042661a929918e104160af9121061d02e60d48014810b021412e828302e20bc2042c35905c60842001c30d0d0e0edc1e68137001202c404b8131002a0de41eb87ab0ece4a0404283b70d0e0024058830d079a04dc04b8131002a0de41eb87ab0ece4a042ba8ec9230a000c3668193127e041408481030d9646b433491d908d2123c4aa8c0d07fa1ae2042c30d06f20f5c3d8871d0c2a1d043d58ec90ece0edc00480b1032634e40458085127615d449f9185235a19a436582290839) (ReplayFast.packedGroup 6 0x35ec71e808f03ba082c11f9305040d00f6076830704161b0411f403b826e00ec137801b057e00f4029c6e7252100f64948352807700ec2af9163038e0afc9669291048e1b9c1e380988077067c029401f8076007c01e8053a2c6071a01ec01f026e05ea01dc01f026e05f200fc01f007a04dc04f84eb04da077c0ea81db038237c46e6815300a6029436984fd0da238d404b806701ce066c71d874b0e9e3d1c3c28ffb1c260a74702803b0b99029605580a5030e0d84043829d0cb623c4168403d8a3e007e05580a503be07540ed81370a320424009801f0b2a16642c880fb0962091c01e80c50276370a062cdad02024bcc0668e572672153201ec247026e050408c813b007a36a46fb810125e613b40668775004100f6136813720ba0aac01e8ded274a37aa01ec12f007a384c9d28e04807b04ec707803d274a372201ec153026e00f422280c5020e1dcc96d8edf19a2367208cc14104da36bc6db8dbf20ba0aac6d98db120e63b8422240fb814a007c2c88595026e14640098109015607542588137048e422c6dc8df30276368c08092f3019a15340e186b70ff9007e28c80a51326007c09580fa803f04dc09a846d0af2046400f85950b32153426d86b322d5073659d83051629071e09b85e70129021e043802d060a06aa0dec11100a207aa0dac1b51c8e051472841b582ae058472141b386162d720d4c1a9061a0c1c5f441a998d20c2c5e641a78cbe0d820d2c0f10016043c03e828f01e2002c1e683b9034a084c049801510f20d543d5876723d202a416d8d45038d069603e828f01e2002c97487ad0e8609ca0bfc3ad0c6105e61d7841881fb03f40d38b8c81fb0bcc0bf81a515fa15840d48a9301e228645d5830d196e2e9c1bc83d70f621c740bc80fd16e619c434b84b7025106b61bf8d54835303c450c81a905e505e60bc817fa2c60bca0bcc0f114322d8c0d38b8d060e0bcc5d5817f02122a4c045837505ba1ec43c6871d0c3205e48ac829901a634f20bfc1a702fe2e320d4c10902fd069e0d38bab01e22864179855f233e1c0c395864122462e7c5b9807b01a603747998afc834f0bcc1e085c4834b07e40bfc3b905e6458c07884b102fd02be00c8003015e1f320c2c69d229505fe57e8a19175600245cf417985020c1c38f414d95ee03745c5411182fe3962059c185026e077c0bc814d0c6602cc258908b022204e472c817f093e36f46d3813b1c49064e3f182d6830b02cc0a681df02f218cc25f8091025239620bfce4f028239120bcc4bd0165053625b80b2822302cc09881d9029a3db204ac179012a28940888a34812b02541828bb282f32f4c04a809082e705b413a40b382e602cc1c2800b0972025a0bbc3d1041505ce1c2838106ce00a404980cb02e647a40bb8233040e08dc1db81790e861eb41e7817d84de05ee1e3823482f308fc94c820a82ef0e041c280290126077c0ec817704ea08b412a80be82ef00a4005830703be38920b9c3850052004c1c0809302e605d611680a304e905ce1b380cb02db15c4367803882cb10a430f40038872000a0b1c61b000505862188002811f023c0014157885e000a0a2c42d000505062158002825f1044001412d8c3a000a094c617000504961bb8242822b0e3408a406980d21242091c3b902f5044617e81248063117c0184109826e04c2082c137012503ce8b5807c80d701ac37940ef83e2055a072c3f51f91036600a818900d2375206bc763002903461a9800a817303cc6fa40b5857e0f0c1d540b18cba2cea046c08d000502be2ab8144813b38649744095860e0c2c17e8c088103078c05c407d8052006a035c34b0abe006a018c2ad130100ae001802b1c990076014800a801f03ac00e8393077e0ef416782b123d2182c13c81910ae21b3c00780ae803b007407581f9038200c4167806b23d209e436780758e0225ec04281890a46479c80d8de680d703ac00e8031059e01ac10d82b080d703ac8f4827922c2216c38e87950e82216479688570e861b3c2b8802d060a19c4035828f01ba1c2c4d78697028e0e5411f861101020b9c1c1918c80d716041e281f30ac6119c2a684d31d1500c601885b3003900c600e80eb03f204dc07782b1238600c411f401d81d609d400e8307047e07e4065807500d60b3c03e867f25f10076075806b059e09d41db801d015d01f609b80eb04ea027c15882f7116a0b0203ac0eb04ea01d41da83b7034e0ac203ac0eb04ea00b418681f901960f543d687431ac202ba035c0eb04ea34fc8f4827880d307041254065a4fa08b202fc2111c1608b2013d3710005006e075800a80330fe4001400b8032017c005801b004e0c7c1dc809f00d61aec03291e901fd006e013831f0772006c0eb809f00160adc034815f13a206442b38075078e0d04483802d0752009c15b806903ae002c00c831f0772027c00d815f13a2064403a83c70682241c0168f25201a03fc35d83390d8a1b0c8ce8e37049e1b247f38421209101d6013831f0772006c04f801900d61aec19c8dd9233901ae005802709e101a68e6800a80bf472c0054027a22e006200dc575004d006600d802d00d2002c049844d20e23c9409680190792086200dc01b063e0a24005809303ae0dac1d683b907a601a404a801b063e0ee43d58ec90df6017c3338f3b068101a6144801b00160c7c04981d701ae)))) (q (q (ReplayFast.packedGroup 6 0x46d409c88ed084a01bc78083ef26ae3f1484640278016146401481af004e07a48798131271d009e0058519005206bc05981e3097a026428c84b11ec6009c24a842302624c9c2be855f229608ac027804905364f1426b8192805312fc005d07f0052002a04cc633070e00dc02ac03304ee18aa01cc387016500ce31980371e31002e0058011012d00960198a47004a02645294025813a285c2ba80a514060ebc0198a47001600e41bb8a290b7628e427d802480730294501809d142e00cc5238575075e0edc444803902da483402a86c900c61eac3d687671d921d0c53085591a0232849bb801502de031c193810b147102960198a47001646f400a81f1013a285c1bc9163209e02444838a388067298404f800b014a280c098801514a6027450b86c1096e00ca052c09f14a60f44530409d8016027479e8a52813b002c04e83c9079a47a4009800b0c7a34fc501409da26e0052019c379013a04a4019409f87824e2400540999b0e1c0c005405f806e18ca01fc5b3097a1304008402f8cca0052011c02f004600fa017c9930052006c10b8189010a47a4064402380be04dc95c80108007137c00140118046006c01780110506002c13a80ff23d2004c65b80a905ed00be04c8023005e066401140998046382c0ae40118036002c08280cb004603b4008802f81320572008c01b0016004408280cb005e027c18d80a5009503b604f817302b900be79c80238036008c065804b0016027c017801101ee09d405f82c901da05c494c875b0ebe1d9c3d08d45065e06ac1178dd681ef0ee4052c3cf0f5a1d0c836828c805f012c04281891b9a0e4401783b9014a03f41a28127059d0296199906d09660292017c275017e0b2494c85750eb61d9c2b28fa90355008e01180130016041401782c9077e15d48e6844d01da027c96f865b001a467416c810d0d92017407b8fe71b7900be005810500464734838809f02be054432d800d005e0b3c14185750f3900be1dc83ad07a61eac3b38d4507720eb41e987af0e361d5434380fd068a1b0432c8ed7005e1d5c0e586e10b8e023404186cd02ca412c0ce4023823a008c09091cd02be382c167814f0505048605f82c9086e0a9208ec1750196027c705817281d302541848090801f003c02540378baa175c1fb803681b7051475b40378baa175c3128627005200dc26840b5a19e149204dc5990221021e1c081e080eb0d8c0d340678a32087a032cd7f1c9a051472b405f92de002a02acd630589003e0b3800e809700a4025800b01d6015417091e900be0ba202ac5750096002c07580cb042208b474781b925f60f1c103830706d24a7403281030cce3cda01fc029007d014e0818e288097014c17080290b66002c016804b23b2019c0dc404b80a616cc014800b005a186403e830b04da0b848ec81b90096389a029d2d9040e445c4c9825d23d20ba42c086cf00ea00b419e8d31077a04cc0dc403f812e002a006cfeb0ace01f40f8800b012600fc6f280db1e4a47e48e687631f6a03a400a80a500a60ac419d81ab075a483444787ab002612ac177800d0a52484c04340539bae179402a403f91a201f40498feb0d7600fc158833b066a40341b98575077e06c43b182ef086a479c0b5868513a246740c886c9050e0b7c943403fa39e3fac0f882c7057e01f41e180b500a61ad401f81b71986026a08cc6110d2d041e1858305046e123c19d40ff801e084206fc0df0052037c132801b05060bc400a83150ec6097207dc0df0059039e15f83c7209e062a062c48f057e19940fa8292814b06941514087811a021a051c08d1afd00f601e830d060e2da2043c0191b1900f60d98b92804300847848e5e803f008471b86db1cb1004683f8137003600f408282f70022007c134822c803f004409b801b020a00f417b8301029606e2008c03d06a20e1c4c981370036041400f8ed9010e028c18081b90022196c04f90991b6e04ec0bc40a3826e0b240d5810d0cb63b641c3809f213236da01ec137013e006c08280cb014600f405f80ed04ea4a640b8875f0f420cbc1178dd7012d00f60518137003600f41838177047d00f6186802d003e00f2051c1370036041400f822d061a0c1c0168207007b0afc4318ed903ea196c149401f826e007c28e851b007a41fc009801b00be007c28e81370a3600f483f80130036032c04f8173003e147409b851b007a41fc00980a301320c34183802d062a34b410540a3826e006c17b8099060206e418a82ee8133028c116401fa0fe007a033c20723860b8201ec02301fd00ee0da803c803f019c25e803b003e02641c6823d19f616e41574099803e00ec0338109026e14640098099070e09648ff81210bfe17f421f4099814a0c3404c40a580e602c418a841718d10266182811317e20c540e64067812e00ec00f8137013e0e1c2428d71023a04f46db840b1c660514980403d9ae635e40a08d748077007c01d8067007a35ec1c08d710db21b740108d790b72418201ec0670702019c01e803b0b3204f409f8109026e370c6d684b11e69023e0968d7880cf00f408485190076007c0338099011e35ea04cc09900ce04dc0099163014a0c340d49013162102965e69013160d019e033809922c61b040d44099977e0c3404c40678616019c3608099a2c601ca033d163035100f609b809f0036041401d801f007a) (ReplayFast.packedGroup 6 0x103c00e8027108e3fc2013c085007e03c4013808700fe00cc75f4027807e009a043c01320fe037a042c03f01ca3ada03fc4ed1bfd01ee0b5817114e501d613681c701d10196942901680c300ec712405f83a2007a01dc067005e0194030804f00f6017c14a803b010a03aa032c04f00f600fc07280670de21c3402f807b00c9018603d8061007e03940178f5d00be019c032406180f6018402f807500fe021664b8d0f02c2341203fc05d00ce01fc03086f10dde177424a808500be3dd407790d9010e1b1a03ac07b00fe03b2030c06700be01ec0308d7e80bf075402f40619cd2055c72b401f805a007a025c3af1dc9007e025801f0cbe0d8c01c8360809700fc025803301e2017c83f85110172004a025c04b00be00bc0aa809a80bf019c025c02d005e045c0258e6301ce00aa025c01f009612b408d404b81e201d4025907f007e018400f801300ba026424e80b900be00b4084409980c2264c03a805d0166079401691b5241e01c490e407580ea024a02fc45f0bfe017c3174075807e018400f807b0c6601d422583651f1a01ec015407580c201ec0ed80b306c24e349cf85af0b4a41e436380c680c3007c05b838700ea00fc05b809900c20e1c0f281110fee18d2030d07f002602dc087836300c1043e05b8117021e00aa08bc03f0131006e00d860100c9043e01780e68217094c01d4109a116044205ec0bd1cb103260648db8820f388471381411c4503fe6d18da5028236a2028cf9100ba02147b180510912120486a854d0b5203fc0ac807f09b50416017801481ff0144799927481ef00bc0034081805e40bc7b1808081df01f424a854c81db00bc33b40eb80ba02147ed849502b5039e22b908a81cb180400d40db8bfa006a064cdbb028236fa02dcd951d72058475740319cae00c40a081571b1d00c66cb81451d65007675780db1b290046033803f0022495c00e80311cb205846bb40318062125402d8d0d01921b9c0388503029100c692b81108023006c300870d002100861fa8f7a8023019c01080310021008603386e70baa3c6401040cb8606288205ecd7702ae393a057c30d0606283a056c02f080d029e09480ae803f007c05b800a803f007c053800a803f01fc05980bd0086079405680cb0a12007c06bc60101a300fc00d40cb815a032c067c03f0c65032e05980ad00fe06f205ec0f1005a02f2044c089003600cc1a34035806a06fa013c01b00661402007c027001d03269e2800e8137026c00740c7a2d6003a05fc109001d02ae29b800e81531bac00740a587ee003a04ed38b001d025e8cf800e81274504007408b9f8e003a044c577001d02162c8800e80ff1464007407d8af2003a03dc51d001d01e6381800e80df166c00740678b32003a02ec595001d016e2c9800e809f157c007404b8aba003a017c4b1001d00b625b800e804747e400781f122be04c407391cc803b1ae4007401b8c6600dc31540119aee393c0a28e44801f007400785b3001e04dc008400f812e003c1c283c107ba025a007c097001e008c00a801b064600b4042804e8047003c06b401b821e003c075827520fe0a0a007c097001e03ac011802e801f003409b820d01a2006c11c819701d603fc02583b1001e00b402e830500b501760e08def01ca372a00dc137003601748f48097005f07040168137005e003c6a1823701160c2c03f405b9a8600bc075802d0616016c08b823a80bb03ac0e0802f01fe012c1d8800f026e0344383802f01d600b402792b500b704dc06887070782012c016830b060a350c101823b03f60afc97b404f81d64ad418583051a86016c11d402f826e0344383800da64203bc3818217026e00348e6807d01260172006c1370e061c0410b802f001a00b416c8feb0ce20c14715807d1f7e3fb2017d07f0dce1c0c017806f0ec61904380802d00fa085c0fc804f00f20b6c033849300f619c4295853101a61a54102883301fa057c04440678e06085c067833a809f085c381807d0e0200b4017804f0dce01bc320813723b2019c136900d0c3208e471386990c6612ac418406f8e061c04016807d026e085c185830500de013c033406f842e041a033c3bf0aea1c0c03e80cf056208ec806838304720bd417785ef02d60984369916f13a1013e1228373059e47648e182b0809302fc02780f1132612dc024404f81fa03c452a80bf22c631a48ec8c03009e2b2c25b92fb02520234350404f817e458c0788a5518d2476460180670eb6042459a819f017e03c452a8c2d04e2013a033c0bf1d924e0463284b70015013e2588c5c80930124014c02918d101265658a550092086c05f86490226300c094808d053e051c3a286712271012625880be8053458c05f4027a2d61bc43f186b10a1d002e01480270016019c0558387035e12f404c806f009e165c0248e6880df002c0d785190962009c1c381e70221013e24a850719920e8a014c00b005204c40138067015614641c390f30afa06bc0c285430d3a0d341158f5706320e848ab4049801601240d785190962009c1c381e71c8901260d78027070e013c1cf83a30016019c055851921e612c4014806f20fe04c402481a10a160632037c4bd0015013e013800b096200a412c91b3026212f4024c1290122065400c8b5118d213bc6104027801614642588029035e009c1c091bd039243840f484bd0086)) (q (ReplayFast.packedGroup 6 0x3962005c00b0025001e017802d00320274003802d003241fc00a808d00f207e4106800f1afe41fc10680210035003e04b80cd0cc202ac04e8079004e007c02e800e804f41fc06780d123ce0e2411e83df00ca038200fd07f013603ac05d80ac803300b402780270076024c00880a5003e00e40518da7009a02a400c8048804f007c01681f900a2028c0138015011a019c6d380eb1aed01460fc805101b201a40c4803580ce373a00fc03500c20d9c05f80bd003e1d6a05fc057017e1eac00fc767003e4a02030c035076e030402b805b00c100d61d783b7002a0de406089bf00ae00b42ba84fb006a4bec60a403f807e039a058c01d07c902b607f8107015a0322007c423009e126c007403f80b602c2000c9b3000100f6000803f0079000e001800080cb03c4032402181e20082044c03f0111036e01f80da80fb0534000400f80fa003a006c00d000103b6261800081d703c407a40e9807e03ea073c03f039a0002061c03f018502c601f80b1000103960789394811b023400040e1807e0aba06fc03f01c10376399800080ef01dc00040d587e60002066c2470001032e01f80f90001004e0788012801300240004033807e00ca063ced70001030677d8000817f378400040bda0da000205dc0f1241502e68ec8000816f1c2c000408b80fa022a05ac0f1017502ce07880c0815f043400040ad82760002051c0dd0001020e0418000813f00fc5a84099807e2e4a039c03f00e5024601f8b3a80eb00fc590406f807e2c0a02dc30d0001015e01f8194808b068c0314037800203c405f80411ef5005e0788017002500d600080f1011a0304018cd7f00ce35da00fc191003d009e0788001002a36b401680f50145009600880671cb5005e00080f1011a08340cb8d77004237d2000c01701e20004017802514aa00b40568062804703c4013401781e2027a000c03f01e200d4000802f002e00541bc8091079a00940118037140a004c2ad80450b4e328407e87ab087607cc65487931a36413c08182bb1aba28ea011c03f01e200d40178017002a0de4048819901fa241c0118a3a800300fc078802f002e005404883cd004a000401a8031209e0ee45248023023e281201ac05b002f264c00b4027808e004a00bc07d005e013c0138017007601bc01680111e15009e01f80f10132005c04883cd005e009401a8303015e009c022836d022a28ca01ac0f101320ebc0f683cd00ea00bc012805707aa1eac3d68743215602cc078803f1d921d9c0488223006902ce01f80f1079a01d404c83af01220f543d8871d0f563b245078671228a1bdc34b80130d9206040944099807e03c4165809113ee27ec1818671005a04a42044017807e03c401780d30122009405980170772026402b8993033e02ba04cc0f1059602da00bc03f01e200bc1e682cb01664bcc00b803b012200941db80b506320e049478fb111e202e41bb89f904be454c247815f0d7627ec50290a70aae45fc0c886c50d86004c8ab8099049102e601f80f10122241c0cf89fa816b00fc07883b7005e0f3405980d3012200941d78057044e0c2418180f1005e0b2c1b38319251e0404066803f00fa03c4017800106ce0244027819f0a9a00c451084d3047a0ca2059c03f01e200bc0698091004a02cc05a83b701720ebc2ad8057044e060c181836d0eb628cc764825a817300fc07880b501660b2c04889fd04fa4bec4fd40b581e2034c165802f004a0ee405a8227016d02d6078836d13262842059c03f01e20b2c069809101660ee405a830901e20b2c017802500ae02de4c989f6816700fc07882cb012200bc01283b7016a0c2402b8a05007e03c404882cb076e02d418480b2816b03c4017802513f222b451140b3807e03c41db82cb012200bc012805713fa27e4360812480b703c4017805b004a01ae23d802d00c70064054405b807e03c4031802f002a0de404883cd00ea26fc4fb890713f64bec4fc81250d761b044fe80f300b601aa031c07d01e20f2423f91e90322048c0314035a35e00d204cc0990551026e08580bc8057026c015405d80ba433a056c04f06550266027818e812b0fb458e4087807e2da2042c03f1621010e01f8bd2807341fc021401d80720072013c03f004d007e01d801e810303c4165407f86d605fa03ac3bf01e20ee4509401f803e07a201ec03d25f203e202dc02d002101560d68d1a80a300fc01680f1004a06548ec8c010086005404681290b761a82021c02d007e06540218bcb02c600ec3198e58808f00b4005404393262e2c0788025007e06548ec92fb180100de0788a5513de34fc502403181e2044c51d830314a9009e0e380f1012201d40658094803b03c4387400386f20f5c3d887af0fa21d5438d808d0252073c00186e48037011c01b80f1003a006c6fe81c1018200c401382a103820304136802b093a01c44618e691c3a38c47078e71056636b2018c1c1006e03c400e801b0062010c223802a806300c46fe403781e2006c6fe8037008e070406082ad0061011e00d801f020900de00d80f100be03041568037007e0152018ce41038a3752013c039054e030200ec01b008e02b200dc01d0076009c01f8031003639a2018c01d00ba00ec30880510062329c05a405182c202a2013c051020a050c6fe401d803a016c75c80271b2a055c0408eb6804f03dc06a401d810a) (q (ReplayFast.packedGroup 5 0x2dc006400f8006001c01e804a800b0004003800501aa0ee497486f710ae216c3a187950e3a003c074808700e6020411e806f00960ebc05b80cb00ae339c062400f8002001c1dc805b07aa0ebc00780150ec629ca007c0070772016c1ea83af072a03b41b392e901aa02045788af5033e08f412f8af300be0b9c1268119056900161dc92110f55000e000907f020900060168001011a00c2000c0010006013c03c808a800707040598d43000300040cc802d000e000c017800101fa01145c54003800e03f40178001000601ac02b4001800e0014000800f15ee024400880130ae20f2468d82bb0436214401f8053162900460078007000247a457b400f801e000400b809f00b632dc0084017801e47a400986cf08ee0852007c007000203f4001806e800b001c00081c1000a03f4007818915ea01ec01a8dd4801f001c007800501fa005c039800380b600b40014017800e003c00280fd077201fc016808c801f001c00280fd16f605ac0178b8b01323c94069802d011a029a002c199001e0014008400f801e00468f48012801f11dc1bc800f196e072c02d80de800b00040e08b35164601a42b886cf06e61b0400283932339003e6b68750800300b404680310382000400b808d005e02cc0fc80eb004a0aac007801105ad003e0078024802f47a40038001005a023401781f9038203f40b48031000e03ac0328dcb1b36016c03e400f81a2180c01980cf003635fc010806d003a0aac1e4835d1186425a000c00f0052005c3a987430001005e0078029002e1d7c000c0010019005e003800f005205a40638043013215643f080170142004c11e81f307920c640dd835700aa401c1284017800e1f843d0800f005205a40618073039e072c1d88f27062a1b04071808306260cbc0ce90ad00ed003e1bc83b9018200360178056800f00b40038081020a001c006800e800f005c003801f004e00b401280cf201a02e497d8094804f00b400f8017000e0234013802500f202c46bf402582520092013c129004e00960128e68804f00bc06b8f5d0056018c013805b166500ae59a805900b649aa013c00300c62cca012c12900ce396200fc017005a041400cc129007600bc72c8e6301b6009472e868b1c49005e003801701d241fc04080470026006403a80af2475006683f80470026020404893811c16217c03987b50b7603540424017800e070400c801f005a02346a18016803f02441bc83b7038200b4046809f00fe01cc2ba80dd00ea16ec00bc01701090066006802d001f02340e08031008200dc05a80e5003601c401784070056184406d854100ce003a00bc0b3019e023a007c0170112) (ReplayFast.packedGroup 2 0x11326000c0028001005a1b3c005400180020412002c005005a000400180070132006454640058002041400380050102003c1dc800d0ce22bcc004802f16e1003e0038081000a199c006805b001e035477283af25f22bc2007c0030f563b248c48022801b001c002866700de0ebc00787ad0e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33479 : (runProg 6 (evenMask 217) (s33479,get4 s33479 0) p33479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h60 h63 h64 h80 h86 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u86 Z1535 86) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4758,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z141,Z4007,Z141,Z141⟩,⟨Z1000,Z4915,Z1000,Z1000⟩,⟨(R u104 Z1951 104),(R Z5796 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u103 Z2829 103),(R (R Z7551 u44 44) u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z295,Z4176,Z295,Z295⟩,⟨Z1209,Z5068,Z1209,Z1209⟩,⟨Z2225,(R (R Z6306 u16 16) u80 80),Z2225,Z2225⟩,(R u126 Z3305 126)⟩,⟨⟨Z499,Z4456,Z499,Z499⟩,⟨(R u91 Z1442 91),(R Z5240 u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4785,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z5568 u106 106),Z1800,Z1800⟩,⟨Z2661,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z173,Z4033,Z173,Z173⟩,⟨Z1023,Z4942,Z1023,Z1023⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5994,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2871,Z7688,Z2871,Z2871⟩⟩,⟨⟨Z334,(R Z4227 u106 106),Z334,Z334⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5111,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2290 u106 106),Z6362,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3339⟩,⟨⟨(R u91 Z541 91),Z4556,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1490 93),Z5279,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z922 86),Z4822,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨Z2734,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z192,Z4087,Z192,Z192⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4985,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6086,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z374 u16 16),Z4294,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1356 u94 94),Z5152,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2318 109),(R Z6470 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩,⟨⟨Z565,Z4606,Z565,Z565⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5342,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2522,(R (R Z7080 u16 16) u80 80),Z2522,Z2522⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3919,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R Z4869 u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1864,Z5720,Z1864,Z1864⟩,⟨(R u126 (R u86 Z2778 86) 126),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R Z268 u22 22),Z4134,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1164,Z5024,Z1164,Z1164⟩,⟨(R Z2157 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z463,Z4397,Z463,Z463⟩,⟨(R u91 Z1410 91),Z5199,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2359 109),(R Z6670 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩,⟨⟨(R Z612 u80 80),Z4734,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5385,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),(R Z7232 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z4763,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z156,Z4013,Z156,Z156⟩,⟨Z1004,Z4923,Z1004,Z1004⟩,⟨(R u104 Z1963 104),Z5803,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2841,(R (R Z7577 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z305,Z4199,Z305,Z305⟩,⟨Z1219,Z5078,Z1219,Z1219⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,Z3317⟩,⟨⟨(R Z508 u106 106),(R Z4527 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1450,Z5258,Z1450,Z1450⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6830,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4790,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨Z2673,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z177,Z4051,Z177,Z177⟩,⟨Z1030,Z4948,Z1030,Z1030⟩,⟨(R u103 Z2021 103),Z6030,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u104 Z2878 104),(R (R Z7717 u44 44) u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u103 Z341 103),Z4234,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,(R Z5120 u106 106),Z1327,Z1327⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6398 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3357⟩,⟨⟨Z545,Z4568,Z545,Z545⟩,⟨(R u93 Z1496 93),(R Z5293 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z928 86),(R Z4831 u106 106),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1852,(R Z5633 u106 106),Z1852,Z1852⟩,⟨(R Z2757 u22 22),(R (R Z7450 u16 16) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1128 86),Z5003,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u104 Z2072 104),Z6106,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2999⟩,⟨⟨(R u104 Z383 104),Z4369,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1390 91),Z5160,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2324 109),Z6498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩,⟨⟨Z579,(R Z4655 u106 106),Z579,Z579⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5363,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2526 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z982 91),(R Z4884 u106 106),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u109 Z1905 109),(R Z5734 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2789 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4148,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1172,(R Z5038 u106 106),Z1172,Z1172⟩,⟨(R Z2162 u44 44),(R Z6206 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3201 126)⟩,⟨⟨Z472,Z4404,Z472,Z472⟩,⟨Z1424,Z5204,Z1424,Z1424⟩,⟨Z2382,(R (R Z6733 u16 16) u80 80),Z2382,Z2382⟩,Z3462⟩,⟨⟨(R Z616 u80 80),Z4740,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5399 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7277 u44 44) u64 64),Z2575,Z2575⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,Z5546,Z1774,Z1774⟩,⟨Z2628,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z161,(R Z4023 u106 106),Z161,Z161⟩,⟨Z1008,Z4928,Z1008,Z1008⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7636 u44 44) u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z317,Z4204,Z317,Z317⟩,⟨Z1254,Z5084,Z1254,Z1254⟩,⟨Z2239,(R (R Z6330 u16 16) u80 80),Z2239,Z2239⟩,Z3321⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R Z1465 u124 124),Z5263,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u104 Z2466 104),(R Z6849 u44 44),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,Z4795,Z898,Z898⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,⟨(R Z1037 u88 88),Z4970,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6046,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u113 Z2921 113),Z7755,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4239,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1335,Z5138,Z1335,Z1335⟩,⟨(R u45 Z2302 45),Z6414,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3375⟩,⟨⟨(R u91 Z550 91),(R Z4595 u106 106),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1506 29),Z5303,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z958 u27 27),Z4849,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u104 Z1856 104),Z5643,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 Z2768 126),(R (R Z7455 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z244,Z4106,Z244,Z244⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),Z5008,(R (R (R u86 Z1143 86) u88 88) u94 94),(R (R (R u86 Z1143 86) u88 88) u94 94)⟩,⟨(R u104 Z2082 104),(R Z6122 u88 88),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u91 Z3041 91)⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨(R u91 Z1394 91),(R Z5174 u106 106),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3432⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R Z1628 u64 64),Z5368,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z4894,Z991,Z991⟩,⟨Z1930,(R Z5754 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2796 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4156,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1196 u88 88),Z5057,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6246 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z478,Z4408,Z478,Z478⟩,⟨(R u60 Z1428 60),Z5226,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6782 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4745,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4777 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R (R Z7420 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z165,Z4029,Z165,Z165⟩,⟨Z1015,Z4933,Z1015,Z1015⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5974,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z4215,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5106,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2275,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2275,Z2275⟩,Z3328⟩,⟨⟨Z534,Z4538,Z534,Z534⟩,⟨(R u29 Z1475 29),Z5271,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u104 Z2478 104),(R (R Z6886 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z4817,Z907,Z907⟩,⟨(R (R Z1844 u40 40) u44 44),Z5611,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2693 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z188,Z4072,Z188,Z188⟩,⟨(R Z1041 u88 88),Z4975,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6062,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2942 u125 125),(R (R Z7822 u44 44) u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z354,Z4272,Z354,Z354⟩,⟨Z1349,Z5143,Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R Z6450 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩,⟨⟨Z556,Z4600,Z556,Z556⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5334,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2517 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z4854,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,⟨(R u126 Z2774 126),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z258,Z4124,Z258,Z258⟩,⟨Z1148,Z5016,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z441 65),Z4388,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1404 91),Z5194,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2336 45),Z6586,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3439⟩,⟨⟨Z605,Z4694,Z605,Z605⟩,⟨(R (R Z1632 u16 16) u64 64),Z5377,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z4910,Z995,Z995⟩,⟨(R Z1946 u40 40),(R Z5770 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2817,(R Z7494 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u86 Z290 86),Z4171,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1200,Z5063,Z1200,Z1200⟩,⟨Z2219,Z6278,Z2219,Z2219⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z488,Z4451,Z488,Z488⟩,⟨(R u60 Z1432 60),Z5231,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3493⟩,⟨⟨Z671,Z4752,Z671,Z671⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z715,Z4759,Z715,Z715⟩,⟨Z1736,(R Z5535 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z146,Z4008,Z146,Z146⟩,⟨Z1001,Z4916,Z1001,Z1001⟩,⟨Z1957,(R Z5797 u106 106),Z1957,Z1957⟩,⟨(R u103 Z2832 103),(R Z7556 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,Z4191,Z300,Z300⟩,⟨Z1210,Z5069,Z1210,Z1210⟩,⟨Z2229,(R (R Z6309 u16 16) u80 80),Z2229,Z2229⟩,(R u126 Z3306 126)⟩,⟨⟨Z502,Z4515,Z502,Z502⟩,⟨(R u91 Z1444 91),Z5241,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2435,(R Z6818 u88 88),Z2435,Z2435⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4786,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2664,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z174,Z4034,Z174,Z174⟩,⟨Z1024,Z4943,Z1024,Z1024⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6002 u44 44),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2872 104),(R Z7690 u44 44),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u103 Z335 103),Z4229,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R (R Z2291 u106 106) u124 124),Z6366,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3351⟩,⟨⟨Z542,(R Z4563 u106 106),Z542,Z542⟩,⟨(R u93 Z1491 93),Z5280,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,Z4827,Z923,Z923⟩,⟨(R u104 Z1849 104),Z5620,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2737,(R (R Z7444 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4986,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R u104 Z2068 104),Z6090,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u126 Z2979 126)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4295,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),Z5153,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2319 109),(R Z6478 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3397⟩,⟨⟨Z567,Z4607,Z567,Z567⟩,⟨(R u93 Z1581 93),Z5346,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3922,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,Z4870,Z972,Z972⟩,⟨Z1868,Z5721,Z1868,Z1868⟩,⟨(R u86 Z2779 86),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z270 u22 22),Z4135,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1167,Z5025,Z1167,Z1167⟩,⟨(R Z2158 u44 44),(R Z6186 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z465,Z4400,Z465,Z465⟩,⟨(R u91 Z1411 91),(R Z5201 u106 106),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6698 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3456⟩,⟨⟨(R Z613 u80 80),Z4735,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5386,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2556 113),(R Z7235 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z722 u94 94),Z4764,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1762 u106 106),Z5542,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z158,Z4015,Z158,Z158⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨(R u104 Z1965 104),Z5807,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2844,(R Z7612 u44 44),Z2844,Z2844⟩⟩,⟨⟨Z306,Z4200,Z306,Z306⟩,⟨Z1220,(R Z5081 u106 106),Z1220,Z1220⟩,⟨Z2236,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2236,Z2236⟩,Z3318⟩,⟨⟨(R Z509 u106 106),(R Z4528 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1451,Z5259,Z1451,Z1451⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6833,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3510⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4792 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z5599,Z1821,Z1821⟩,⟨(R Z2675 u124 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z181,Z4052,Z181,Z181⟩,⟨Z1031,Z4966,Z1031,Z1031⟩,⟨(R u103 Z2022 103),Z6034,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2880 104),(R Z7734 u44 44),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4235,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,Z5121,Z1328,Z1328⟩,⟨(R u45 Z2297 45),(R Z6402 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨(R u91 Z546 91),Z4572,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R Z5294 u106 106),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u113 Z2509 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,Z4832,Z933,Z933⟩,⟨Z1853,(R Z5634 u106 106),Z1853,Z1853⟩,⟨(R (R Z2758 u22 22) u62 62),(R (R Z7451 u16 16) u80 80),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4103,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1131 86),(R Z5005 u106 106),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u104 Z2074 104),(R (R Z6110 u16 16) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u104 Z386 104),Z4370,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1391 91),Z5161,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2326 109),Z6510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3424⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4656 u106 106),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1593 93),Z5364,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R Z4885 u106 106),Z985,Z985⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5738,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2791,(R (R Z7481 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z282,Z4151,Z282,Z282⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z475,Z4405,Z475,Z475⟩,⟨Z1425,Z5222,Z1425,Z1425⟩,⟨(R u45 Z2383 45),(R Z6763 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3463⟩,⟨⟨(R Z617 u80 80),Z4741,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5403,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1786 u39 39),Z5547,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2633 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z162,(R Z4024 u106 106),Z162,Z162⟩,⟨Z1009,(R Z4930 u106 106),Z1009,Z1009⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R Z2862 u64 64),(R Z7639 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4210,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1260 29),Z5102,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2240,(R (R Z6334 u16 16) u80 80),Z2240,Z2240⟩,Z3323⟩,⟨⟨Z513,Z4534,Z513,Z513⟩,⟨(R u29 Z1468 29),Z5264,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2469 104),(R Z6863 u44 44),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),Z4813,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5604,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2679 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z185,Z4066,Z185,Z185⟩,⟨(R Z1038 u88 88),(R Z4972 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6050,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u113 Z2927 113),(R Z7758 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4240,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨(R u45 Z2303 45),(R Z6422 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3378⟩,⟨⟨Z551,(R Z4596 u106 106),Z551,Z551⟩,⟨Z1553,Z5329,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4850,Z959,Z959⟩,⟨(R u104 Z1857 104),Z5708,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u86 Z2769 86) 126),(R (R Z7458 u16 16) u80 80),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨Z247,Z4107,Z247,Z247⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),Z5012,(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,(R u91 Z3045 91)⟩,⟨⟨(R u1 Z408 1),Z4380,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1395 91),Z5178,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3433⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R (R Z1629 u16 16) u64 64),Z5369,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4904,Z992,Z992⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨(R u63 Z2802 63),(R (R Z7486 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4163 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1197 u88 88),Z5059,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),Z6254,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z479,Z4428,Z479,Z479⟩,⟨(R u60 Z1429 60),(R Z5228 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2395 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4746,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4778,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1791 u39 39),Z5555,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,(R (R Z7421 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z166,Z4030,Z166,Z166⟩,⟨Z1017,Z4938,Z1017,Z1017⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5978,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2867,(R (R Z7677 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨(R u93 Z1286 93),(R Z5108 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2277,Z6350,Z2277,Z2277⟩,Z3333⟩,⟨⟨(R Z536 u27 27),Z4539,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1477 29),Z5272,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2484 u80 80),(R (R Z6902 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),(R Z4819 u106 106),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u104 Z1845 104),Z5612,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2694 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4079,Z189,Z189⟩,⟨Z1042,Z4980,Z1042,Z1042⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6066,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2946,(R (R Z7829 u44 44) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z356,Z4273,Z356,Z356⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z6454 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩,⟨⟨(R u91 Z557 91),Z4602,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1567 29),Z5335,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z968,Z4855,Z968,Z968⟩,⟨(R u104 Z1861 104),Z5713,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u126 (R u86 Z2775 86) 126),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z260,Z4127,Z260,Z260⟩,⟨Z1154,Z5017,Z1154,Z1154⟩,⟨(R Z2133 u106 106),Z6154,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z447 65),(R Z4394 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1407 91),Z5195,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2338 45),(R Z6630 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3451⟩,⟨⟨Z606,Z4695,Z606,Z606⟩,⟨Z1639,Z5378,Z1639,Z1639⟩,⟨(R u113 Z2552 113),Z7221,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z996,Z4911,Z996,Z996⟩,⟨(R Z1947 u40 40),Z5774,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u103 Z2819 103),(R (R Z7505 u44 44) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z291,Z4172,Z291,Z291⟩,⟨Z1206,Z5064,Z1206,Z1206⟩,⟨Z2220,(R (R Z6294 u16 16) u80 80),Z2220,Z2220⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z491,Z4452,Z491,Z491⟩,⟨(R u60 Z1433 60),Z5236,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2412 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩,⟨⟨(R Z692 u16 16),Z4754,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1724,Z5516,Z1724,Z1724⟩,⟨(R u49 Z2591 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z4761 u106 106),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1759 u106 106),Z5536,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z152,Z4011,Z152,Z152⟩,⟨Z1002,Z4917,Z1002,Z1002⟩,⟨(R u104 Z1961 104),(R Z5798 u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2835 u127 127),(R Z7567 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z302,Z4192,Z302,Z302⟩,⟨Z1211,Z5074,Z1211,Z1211⟩,⟨Z2230,(R (R Z6310 u16 16) u80 80),Z2230,Z2230⟩,Z3310⟩,⟨⟨Z506,Z4516,Z506,Z506⟩,⟨(R u91 Z1445 91),Z5242,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z6828 u64 64) u88 88),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4788,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),Z5573,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z175,Z4035,Z175,Z175⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R u103 Z2016 103),Z6014,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u104 Z2874 104),Z7691,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u103 Z336 103),Z4231,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z5117,Z1321,Z1321⟩,⟨(R (R Z2292 u106 106) u124 124),Z6378,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3352⟩,⟨⟨Z543,(R Z4564 u106 106),Z543,Z543⟩,⟨(R u93 Z1493 93),Z5281,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z926 86),Z4828,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u104 Z1850 104),Z5621,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2746,(R (R (R Z7446 u16 16) u44 44) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z194,(R Z4095 u106 106),Z194,Z194⟩,⟨(R u93 Z1082 93),Z4987,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z2070 104),Z6094,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4296,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1359 u94 94),(R Z5158 u106 106),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨Z568,(R Z4649 u106 106),Z568,Z568⟩,⟨(R u93 Z1582 93),Z5347,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z7107 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 Z979 91),Z4871,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1871,(R Z5732 u106 106),Z1871,Z1871⟩,⟨(R u126 (R u86 Z2780 86) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩,⟨⟨Z275,Z4136,Z275,Z275⟩,⟨Z1169,(R Z5036 u106 106),Z1169,Z1169⟩,⟨(R Z2159 u44 44),Z6194,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z466,Z4401,Z466,Z466⟩,⟨(R u91 Z1412 91),Z5202,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2364 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3458⟩,⟨⟨(R Z614 u80 80),Z4737,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z5397 u106 106),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2557 113),Z7244,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4768,Z724,Z724⟩,⟨(R Z1763 u106 106),(R Z5544 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z159,Z4016,Z159,Z159⟩,⟨Z1006,Z4926,Z1006,Z1006⟩,⟨(R u104 Z1966 104),(R Z5838 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2847,(R (R Z7617 u44 44) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z308,Z4202,Z308,Z308⟩,⟨Z1221,Z5082,Z1221,Z1221⟩,⟨Z2237,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2237,Z2237⟩,Z3319⟩,⟨⟨(R Z510 u106 106),Z4529,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1453,(R Z5261 u106 106),Z1453,Z1453⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6841 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4793,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R Z5601 u106 106),Z1822,Z1822⟩,⟨(R Z2676 u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z182,Z4054,Z182,Z182⟩,⟨Z1035,Z4968,Z1035,Z1035⟩,⟨(R u103 Z2029 103),Z6038,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2883 104),(R Z7748 u44 44),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨Z547,Z4575,Z547,Z547⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4833,Z936,Z936⟩,⟨Z1854,Z5638,Z1854,Z1854⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1140 86),Z5006,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u104 Z2075 104),Z6114,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u104 Z392 104),Z4372,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1392 91),(R Z5172 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6534,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3427⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4659 u106 106),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1606,(R Z5366 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z4889,Z989,Z989⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5739,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2792 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4152,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1193,Z5043,Z1193,Z1193⟩,⟨Z2209,Z6218,Z2209,Z2209⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z476,Z4406,Z476,Z476⟩,⟨(R u60 Z1426 60),Z5224,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6780 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4742,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4774,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1787 u39 39),(R Z5552 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2639 60),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z163,Z4025,Z163,Z163⟩,⟨Z1011,Z4931,Z1011,Z1011⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5958,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7642 u64 64) u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z328,Z4211,Z328,Z328⟩,⟨(R u29 Z1261 29),Z5104,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2241,(R (R Z6342 u16 16) u80 80),Z2241,Z2241⟩,Z3325⟩,⟨⟨Z517,Z4535,Z517,Z517⟩,⟨(R u29 Z1470 29),Z5268,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u104 Z2472 104),(R (R Z6868 u44 44) u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),Z4815,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5608,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2680 u124 124),(R (R Z7435 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z186,Z4068,Z186,Z186⟩,⟨Z1039,Z4973,Z1039,Z1039⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6054 u88 88),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2928 113),(R Z7776 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z347,Z4264,Z347,Z347⟩,⟨Z1347,(R Z5141 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z6426,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3382⟩,⟨⟨(R u91 Z554 91),Z4597,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1555 29),Z5330,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z960 u27 27),(R Z4852 u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1858,(R Z5710 u106 106),Z1858,Z1858⟩,⟨(R u86 Z2770 86),(R (R Z7459 u16 16) u80 80),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z249,Z4108,Z249,Z249⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z5014 u106 106),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨(R u45 Z2084 45),Z6134,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z434 65),Z4381,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1396 91),Z5179,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2333 45),(R Z6574 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3434⟩,⟨⟨Z600,Z4680,Z600,Z600⟩,⟨(R (R Z1630 u16 16) u64 64),Z5373,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4907,Z993,Z993⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R Z2810 u39 39),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z288,Z4165,Z288,Z288⟩,⟨(R Z1198 u88 88),Z5060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z480,(R Z4443 u106 106),Z480,Z480⟩,⟨Z1430,Z5229,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6784 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4747,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4779,Z776,Z776⟩,⟨(R u103 Z1796 103),(R Z5566 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2648 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z167,Z4031,Z167,Z167⟩,⟨Z1018,Z4939,Z1018,Z1018⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5982 u88 88),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2868,(R Z7682 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z332,Z4219,Z332,Z332⟩,⟨(R u93 Z1287 93),Z5109,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2286,(R Z6354 u88 88),Z2286,Z2286⟩,Z3335⟩,⟨⟨(R Z538 u27 27),Z4553,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5273,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2490 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z920 86),Z4820,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1846,Z5613,Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,Z4080,Z190,Z190⟩,⟨(R Z1065 u22 22),Z4981,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6074 u44 44),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u60 Z2950 60),(R (R Z7831 u44 44) u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z359,Z4274,Z359,Z359⟩,⟨(R Z1354 u94 94),(R Z5150 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2315 109),(R Z6458 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩,⟨⟨(R u91 Z558 91),Z4603,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5336,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨(R u104 Z1862 104),(R Z5718 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u86 Z2776 86),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z262,Z4128,Z262,Z262⟩,⟨Z1155,(R Z5022 u106 106),Z1155,Z1155⟩,⟨Z2145,(R Z6166 u64 64),Z2145,Z2145⟩,(R u60 Z3067 60)⟩,⟨⟨Z455,(R Z4395 u106 106),Z455,Z455⟩,⟨(R u91 Z1408 91),Z5197,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2357 109),(R Z6638 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨Z607,Z4696,Z607,Z607⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5383 u106 106),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2553 113),Z7224,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z4912,Z997,Z997⟩,⟨(R Z1948 u40 40),Z5775,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2820,(R (R Z7511 u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u86 Z292 86),Z4174,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1207,(R Z5066 u106 106),Z1207,Z1207⟩,⟨Z2223,(R (R Z6298 u16 16) u80 80),Z2223,Z2223⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z496,Z4454,Z496,Z496⟩,⟨(R u91 Z1440 91),Z5237,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3496⟩,⟨⟨(R Z693 u16 16),Z4755,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1729,Z5517,Z1729,Z1729⟩,⟨(R u113 Z2602 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z4762,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R Z1760 u106 106),Z5537,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z153,Z4012,Z153,Z153⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨(R u104 Z1962 104),Z5802,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2840,(R (R Z7571 u44 44) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z303,Z4198,Z303,Z303⟩,⟨Z1218,Z5077,Z1218,Z1218⟩,⟨Z2232,(R (R Z6313 u16 16) u80 80),Z2232,Z2232⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z507 u106 106),Z4519,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u91 Z1447 91),Z5243,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6829,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4789,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨Z2670,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z176,Z4036,Z176,Z176⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨(R u103 Z2019 103),(R Z6026 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,Z7699,Z2877,Z2877⟩⟩,⟨⟨Z340,Z4232,Z340,Z340⟩,⟨Z1322,Z5118,Z1322,Z1322⟩,⟨(R Z2293 u124 124),Z6386,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3353⟩,⟨⟨(R u91 Z544 91),Z4567,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1494 93),(R Z5292 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z927 86),Z4829,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u104 Z1851 104),(R Z5632 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z7447 u16 16) u80 80),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5002,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z2071 104),Z6102,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4298,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u91 Z1388 91),Z5159,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2322 109),Z6494,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨Z573,(R Z4651 u106 106),Z573,Z573⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5348,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2525 49),(R (R Z7157 u44 44) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z980 91),(R Z4883 u106 106),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5733 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R (R Z7477 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u86 Z276 86),Z4147,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1170,(R Z5037 u106 106),Z1170,Z1170⟩,⟨(R Z2160 u44 44),Z6198,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z3195 126)⟩,⟨⟨Z471,Z4403,Z471,Z471⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6730 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3460⟩,⟨⟨Z615,Z4738,Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7276 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4770,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z160,(R Z4022 u106 106),Z160,Z160⟩,⟨Z1007,Z4927,Z1007,Z1007⟩,⟨Z1968,(R Z5843 u106 106),Z1968,Z1968⟩,⟨Z2853,(R Z7633 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z314,Z4203,Z314,Z314⟩,⟨(R Z1224 u22 22),Z5083,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2238,(R (R Z6326 u16 16) u80 80),Z2238,Z2238⟩,Z3320⟩,⟨⟨(R Z511 u106 106),Z4531,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1456,Z5262,Z1456,Z1456⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6847 u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z4794,Z883,Z883⟩,⟨Z1828,Z5602,Z1828,Z1828⟩,⟨Z2677,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z183,Z4056,Z183,Z183⟩,⟨(R Z1036 u88 88),Z4969,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6042 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z7753 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4238,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1333,Z5123,Z1333,Z1333⟩,⟨(R u45 Z2299 45),Z6410,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨(R u91 Z548 91),Z4576,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1503 29),Z5299,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u27 27),Z4834,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u104 Z1855 104),Z5639,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u86 Z2764 86),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),Z5007,(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨(R u104 Z2076 104),Z6118,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4377,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1393 91),(R Z5173 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,(R Z6542 u44 44),Z2329,Z2329⟩,Z3428⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4675,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1627 u16 16),Z5367,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z4890,Z990,Z990⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨Z2794,(R (R Z7484 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z284,Z4155,Z284,Z284⟩,⟨(R Z1195 u88 88),Z5047,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u44 44),Z6238,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨Z477,Z4407,Z477,Z477⟩,⟨Z1427,Z5225,Z1427,Z1427⟩,⟨(R u45 Z2386 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4744 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4775,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u39 39),Z5553,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2645 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z164,Z4028,Z164,Z164⟩,⟨Z1014,Z4932,Z1014,Z1014⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5970 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7645 u44 44) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z329,Z4212,Z329,Z329⟩,⟨(R Z1278 u27 27),Z5105,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2273,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3327⟩,⟨⟨Z519,Z4536,Z519,Z519⟩,⟨(R u29 Z1473 29),(R Z5270 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2475 104),(R Z6873 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),Z4816,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5610 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,Z4070,Z187,Z187⟩,⟨(R Z1040 u88 88),Z4974,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6058,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2933 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z353,Z4270,Z353,Z353⟩,⟨Z1348,Z5142,Z1348,Z1348⟩,⟨(R (R u45 Z2312 45) u61 61),Z6434,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3384⟩,⟨⟨(R u91 Z555 91),Z4599,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1556 29),Z5331,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z962 u27 27),Z4853,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1859,Z5711,Z1859,Z1859⟩,⟨(R u86 Z2773 86),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z256,Z4123,Z256,Z256⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),Z5015,(R (R (R u86 Z1147 86) u88 88) u94 94),(R (R (R u86 Z1147 86) u88 88) u94 94)⟩,⟨(R u109 Z2121 109),(R Z6142 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z440 65),Z4384,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1401 91),Z5183,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3437⟩,⟨⟨Z601,Z4693,Z601,Z601⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5375 u106 106),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z7209,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,Z4908,Z994,Z994⟩,⟨(R Z1945 u40 40),(R Z5769 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2816 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u86 Z289 86),Z4167,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1199 u88 88),Z5062,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z486,Z4445,Z486,Z486⟩,⟨(R u60 Z1431 60),Z5230,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2409 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4751,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5514 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4780,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R Z5567 u106 106),Z1799,Z1799⟩,⟨Z2651,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z172,Z4032,Z172,Z172⟩,⟨Z1019,Z4941,Z1019,Z1019⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5990,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u104 Z2869 104),(R (R Z7684 u64 64) u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u103 Z333 103),Z4220,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5110,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6358,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3337⟩,⟨⟨Z539,Z4555,Z539,Z539⟩,⟨(R u93 Z1489 93),(R Z5278 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z921 86),Z4821,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1847,(R Z5618 u106 106),Z1847,Z1847⟩,⟨(R Z2731 u125 125),(R (R Z7442 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4982,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6078,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u60 Z2961 60),(R (R Z7832 u44 44) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z365,Z4276,Z365,Z365⟩,⟨(R Z1355 u94 94),Z5151,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩,⟨⟨Z560,Z4604,Z560,Z560⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5341,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z4864,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1863 104),Z5719,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u126 Z2777 126),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z265,Z4133,Z265,Z265⟩,⟨Z1158,Z5023,Z1158,Z1158⟩,⟨Z2156,Z6170,Z2156,Z2156⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z459,(R Z4396 u106 106),Z459,Z459⟩,⟨(R u91 Z1409 91),Z5198,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6658,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3454⟩,⟨⟨Z611,Z4733,Z611,Z611⟩,⟨(R (R Z1654 u88 88) u94 94),Z5384,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z7231 u44 44) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,⟨Z999,(R Z4914 u106 106),Z999,Z999⟩,⟨(R Z1950 u40 40),Z5779,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2823 103),(R Z7546 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u86 Z293 86),Z4175,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1208,Z5067,Z1208,Z1208⟩,⟨Z2224,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2224,Z2224⟩,(R u126 Z3304 126)⟩,⟨⟨Z497,Z4455,Z497,Z497⟩,⟨(R u91 Z1441 91),Z5238,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2421 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩,⟨⟨(R Z694 u16 16),Z4757,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1730,Z5532,Z1730,Z1730⟩,⟨(R u113 Z2603 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33479 ok33479)
