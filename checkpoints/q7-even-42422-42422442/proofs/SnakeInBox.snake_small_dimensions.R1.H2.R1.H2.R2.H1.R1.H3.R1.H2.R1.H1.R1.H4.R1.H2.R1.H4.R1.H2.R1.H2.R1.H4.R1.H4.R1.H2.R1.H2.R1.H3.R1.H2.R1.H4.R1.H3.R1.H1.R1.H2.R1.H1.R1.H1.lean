import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664315427) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 139648446742558) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 1130504672546062372) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 9002758795676143108132) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731907719) (lf 139648916504606) (lf 9731907719) (lf 9731907719)) (node (lf 9002857885867424759972) (lf 1144037461124431968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130537660042870852) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805189939383) (lf 8707800052675719594040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 936828446616682632) (lf 918844288233209928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 140754334695542) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 1062977069904658536) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 900815592649981998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 882790748511567884) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 7231952416195958210572) (lf 16443547813) (lf 16443547813)) (lf 3440987))) (node (node (node (lf 1335435) (lf 10469531678) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 918829991964803118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 882796796832153638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723298000) (lf 1044953871812460580) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13624500363) (lf 1135001675037114412) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1144014369366392862) (lf 135801968418983) (lf 135801968418983)) (node (lf 1540295949585891398) (lf 140750777180230) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2072827) (lf 8560181070686570725444) (lf 2072827) (lf 2072827))) (node (node (lf 10537312389) (lf 1008923970718318659) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 1144024264971239496) (lf 16980091037) (lf 16980091037)) (node (lf 2883681) (lf 8560036922513145774088) (lf 2883681) (lf 2883681)) (node (lf 3162407) (lf 1153056760912593012) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 900819990696493110) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 1130485979371716622) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 8781388847497343172622) (lf 16577847527) (lf 16577847527)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 105563585798208) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 918834390011314230) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 1130538757541249062) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566549) (lf 9002839861568947552294) (lf 8389566549) (lf 8389566549))) (node (node (lf 112710479093893) (lf 1144009973803499566) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 127557845606504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358953199) (lf 1153049061109858372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10256777031044682629126) (lf 10470162510) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325175) (lf 828747552714588168) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 9076680864566774104072) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 1008916277358231624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023300) (lf 1130534357884059662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726059) (lf 972868788909555732) (lf 15906726059) (lf 15906726059)) (lf 3441021))) (node (node (node (lf 2617434119) (lf 139648446742595) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 109961632399432) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1130534360702631992) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 9076861025044543668262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96216999387275) (lf 954870335600754742) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1130538761970434152) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 9076870049835984470086) (lf 3162371) (lf 3162371))) (node (node (lf 1777813) (lf 123154966773790) (lf 1777813) (lf 1777813)) (node (lf 1663171) (lf 1098963530357309448) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 140751984984072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357)) (node (node (lf 466983) (lf 1144031962760986710) (lf 466983) (lf 466983)) (node (lf 119310502109321) (lf 1130533258775068692) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484301) (lf 972878684648570902) (lf 16980484301) (lf 16980484301)) (lf 107213927612460)))) (node (node (node (node (lf 286739) (lf 117657408553027) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 864785696924631084) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 118758262923300) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 7674674287159932289060) (lf 16040960233) (lf 16040960233))) (node (node (lf 110510650499205) (lf 810742501865848876) (lf 110510650499205) (lf 110510650499205)) (node (lf 9002857885867424645268) (lf 819749693805658142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 936857584546742342) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 1062968271664152632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 1144024269602144328) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 954868679756595264) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 8559964864919107715080) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 140753059381352) (lf 3326223) (lf 3326223))) (node (node (lf 1581213) (lf 1008901983707070510) (lf 1581213) (lf 1581213)) (node (lf 8412670170696942895236) (lf 1130517865075179532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 972885281047347212) (lf 7047274567) (lf 7047274567)) (lf 3440993))) (node (node (node (lf 1089541) (lf 95667980976163) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 1008901984512376878) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 936839992360697894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1108004266595762212) (lf 1990771) (lf 1990771))) (node (node (lf 1207006484530044932) (lf 878300895061114926) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9076653869361651925158) (lf 1144019866924613662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 138003206504528) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 8560226106682844512324) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 1135030259721961539) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 85221278965768) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 7231952413996934955016) (lf 15101321425) (lf 15101321425)) (lf 3309863)) (node (node (lf 1351717) (lf 1008906381753581622) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 828747553117241358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 972885281181564942) (lf 16577781927) (lf 16577781927)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13087506510) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 1008906382558887990) (lf 4362461229) (lf 4362461229)) (node (lf 123709085556937) (lf 1130511270958104632) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 1153029267886997542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7526974222789667537028) (lf 864790095440904244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115288719541) (lf 900814488709169196) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384981) (lf 138005085618292) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 8560226107782356140102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429642887) (lf 138548935262332) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 891797947497889800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 100617059360903) (lf 1144026465202847820) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 972886381095862292) (lf 68726792478797) (lf 68726792478797)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 95668450738206) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 1008918477186793548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 891820488761327684) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7674728341350577111096) (lf 8523800679) (lf 8523800679))) (node (node (lf 95667176464522) (lf 1144021519950659638) (lf 95667176464522) (lf 95667176464522)) (node (lf 2056381) (lf 900815588220796974) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1099008061853302892) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1062968273274765392) (lf 3260675) (lf 3260675))) (node (node (lf 1515657) (lf 810742500590780460) (lf 1515657) (lf 1515657)) (node (lf 55531042086981) (lf 140747891343368) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1153049057083326472) (lf 7315693637) (lf 7315693637)) (lf 3244369)) (node (node (lf 7046897703) (lf 94568469331998) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035209) (lf 1130494776001740822) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 1044953870872936470) (lf 130307497500845) (lf 130307497500845)) (lf 98965710725172)))) (node (node (node (node (lf 1204357) (lf 138549405024380) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 963864888726962220) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 1130533259848810532) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927441) (lf 9002839860469435924516) (lf 16040927441) (lf 16040927441))) (node (node (lf 1138699) (lf 918828887084204067) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 819750793317302302) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 1044943975603830854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 8707908139066776682552) (lf 7986815033) (lf 7986815033))) (node (node (lf 1243022085866012676) (lf 1144026468625399884) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953559213) (lf 1144019866924728384) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 972867688592605192) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3211543) (lf 1108019663248212084) (lf 3211543) (lf 3211543))) (node (node (lf 1581201) (lf 864790094165835828) (lf 1581201) (lf 1581201)) (node (lf 98531217821735768226848834) (lf 1062934733606715404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 1062968268711362572) (lf 7449927719) (lf 7449927719)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 98966986522676) (lf 4630585349) (lf 4630585349)) (node (lf 7449468943) (lf 864790094971142196) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 1044926383417786406) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 900827139535339566) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 123151745400862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1130533262801600592) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 1044953873959944260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117110136348821) (lf 10470162462) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 1130481580922486792) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 8707691939896383438856) (lf 17248821469) (lf 17248821469)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 918839886764146752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 891797947900542990) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1044953870336065550) (lf 15638257865) (lf 15638257865)) (lf 3252619))) (node (node (node (lf 1105927) (lf 117658213859395) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 918839887569453120) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1130517868027969592) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 1153035864956862502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 963869282075697204) (lf 1171471) (lf 1171471)) (node (lf 105565532897460) (lf 8265060173910305767468) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 17181925592) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304359002337) (lf 1044953874094161990) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1237141) (lf 98965710602270) (lf 1237141) (lf 1237141)) (node (lf 17248559289) (lf 118757658787848) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351)) (lf 3260743)) (node (node (lf 819750800901554310) (lf 138548129792078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 1130504671472320532) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484331) (lf 1071975468502990868) (lf 16980484331) (lf 16980484331)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 105564055535646) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 123155772080206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 118760410406980) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 1153029269094957112) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9731956877) (lf 963875879145463872) (lf 9731956877) (lf 9731956877)) (node (lf 2056383) (lf 7822284277342989189172) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 140753327317100) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 140751985573968) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 94567664304172) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 97926681115943859833552900) (lf 698139315498287116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1153055654153191432) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 860197) (lf 105563585773598) (lf 860197) (lf 860197)) (node (lf 8560226109437932765320) (lf 118757658902550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438324303) (lf 1108004265656238102) (lf 69826438324303) (lf 69826438324303)) (lf 107214598701110)))) (node (node (node (node (lf 1204359) (lf 139648916652158) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 810743600907714606) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 140748495478820) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 972886382169604132) (lf 17248919761) (lf 17248919761))) (node (node (lf 11476770955) (lf 107213927071788) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 1008901980485435422) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1130534361642156102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206715971502136) (lf 1153055657374416952) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10537312403) (lf 139651063988302) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 918844280381472840) (lf 12685058205) (lf 12685058205)) (node (lf 139653010940118) (lf 1153011673687425032) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440927) (lf 1153055660595642472) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 1008905282241953844) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1098963530625744908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 1153055654421626892) (lf 16040927463) (lf 16040927463)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 100066027659318) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 1135006072613863476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1071947981182058534) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 7231952430489609371686) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293082253) (lf 954870335063883822) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1130537660848177232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 1108004268743245892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30238650327059) (lf 100066028290102) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575607) (lf 738675560167014408) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 7674728314962298044424) (lf 17248821457) (lf 17248821457)) (lf 3375425)) (node (node (lf 810742502000967812) (lf 1008911879311720512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1044920335231418382) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1153052356020912142) (lf 7449976939) (lf 7449976939)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 138549405122684) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1008911880117026880) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 1130531062167699512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513980596) (lf 140751985229862) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 43433863667727) (lf 1144021519816441908) (lf 43433863667727) (lf 43433863667727)) (node (lf 1007677) (lf 7084369475098456277038) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638600) (lf 1130534363923857512) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249050849) (lf 140751985492038) (lf 17249050849) (lf 17249050849))) (node (node (lf 1777815) (lf 112159850332190) (lf 1777815) (lf 1777815)) (node (lf 614467) (lf 1062934733338279944) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1044953869933412360) (lf 1990891) (lf 1990891)) (lf 3162443)) (node (node (lf 319525) (lf 1135023663994601556) (lf 319525) (lf 319525)) (node (lf 119311039013061) (lf 138003206012948) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307900154029) (lf 1153055654958497812) (lf 130307900154029) (lf 130307900154029)) (lf 10939924510))) (node (node (node (lf 13356032135) (lf 13086867486) (lf 13356032135) (lf 13356032135)) (node (lf 103915996881045) (lf 1008923974744932438) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 1062957274601717828) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 135805995245751) (lf 9076689898154307928120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731940489) (lf 1135014321366990912) (lf 9731940489) (lf 9731940489)) (node (lf 1400987) (lf 9298167918430513791028) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 1153051260938453072) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 1144008873016803372) (lf 1269907) (lf 1269907)) (node (lf 125908377215173) (lf 747682759690207244) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 972867688861040652) (lf 16443613413) (lf 16443613413)) (lf 3490135)) (node (node (lf 466953) (lf 116558702215198) (lf 466953) (lf 466953)) (node (lf 5302231115) (lf 1071941933532561430) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 7305658340891777351716) (lf 17114718443) (lf 17114718443)) (lf 107215269789760))))) (node (node (node (node (node (lf 90117) (lf 9664315459) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 783720903631814700) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 882795697320525860) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 1153012775078117412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110510650499207) (lf 139651063988254) (lf 110510650499207) (lf 110510650499207)) (node (lf 9002857885867424759956) (lf 1144052854287220860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130538759554515012) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280365782) (lf 9076734934150581715000) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1543675923) (lf 109956397858851) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 918839882334961728) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 972854494452875272) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 1071984269159415912) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580369010710) (lf 918829991159496750) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8412670172896167502018) (lf 1130511268005314572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7674674273965792755724) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 1597579) (lf 13087506462) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 95667981238318) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 1130511269750145062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753462198480) (lf 1062968270321975332) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7453250302387237781643) (lf 1135014320024813612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505322663) (lf 105558351282206) (lf 135802505322663) (lf 135802505322663)) (node (lf 1540278906820018198) (lf 140750776918086) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2089211) (lf 9076689904751377694788) (lf 2089211) (lf 2089211))) (node (node (lf 12147990677) (lf 1135024762163740739) (lf 12147990677) (lf 12147990677)) (node (lf 9298023808193998979228) (lf 9298167936022699835476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 23623114832) (lf 8707610875103090622472) (lf 23623114832) (lf 23623114832)) (lf 3211559)) (node (node (lf 1368227) (lf 918834389206007862) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 738675560569667598) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 972868788506902542) (lf 16040911047) (lf 16040911047)) (lf 3309933))) (node (node (node (lf 10000375941) (lf 107215269888064) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 100066027749430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632502292552) (lf 140748629696550) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389566517) (lf 9076626837863919976486) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835717) (lf 1144021519413788718) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543157) (lf 864785691690139692) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 138004280311912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887647) (lf 1153051260133146692) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10256777044238822162438) (lf 116558702706772) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325167) (lf 1130504670667014152) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 1153029265873731592) (lf 843811) (lf 843811)) (lf 3178821)) (node (node (lf 1368103) (lf 1144024266179592264) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023240) (lf 1130537656418992142) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943819) (lf 972878684514353172) (lf 16040943819) (lf 16040943819)) (lf 3506557))) (node (node (node (lf 4764917767) (lf 139651064234110) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 1008916278163537992) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 1130537659237564472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1153052357631524902) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 963870381587324982) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 140754334580840) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 1153055658313941062) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 138548129792030) (lf 12416360585) (lf 12416360585)) (node (lf 1728707) (lf 1130537656016338952) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 319497) (lf 1135030261064368224) (lf 319497) (lf 319497)) (node (lf 128106595131529) (lf 1071941933398343700) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 972885281718435862) (lf 16980484269) (lf 16980484269)) (lf 95668451541038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831580246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 918828892453175340) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 138003206144036) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936173) (lf 972878685588095012) (lf 17248936173) (lf 17248936173))) (node (node (lf 13490004101) (lf 878300894926897196) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 918828887084204062) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 1130517868967493702) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050110474928310) (lf 1071975470918910008) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7748434236364146507923) (lf 112161125417036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 963875879145553984) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 1071986468182671468) (lf 3178773) (lf 3178773))) (node (node (lf 1843357) (lf 1135002773273673774) (lf 1843357) (lf 1843357)) (node (lf 8412670172895966150788) (lf 118757658820620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 972891878117212172) (lf 7047274535) (lf 7047274535)) (lf 3473761))) (node (node (node (lf 872488965) (lf 95668451639342) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1135002774078980142) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1130517866820010022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 140751985213476) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 819750800632234030) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925142) (lf 109956397858846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 1044949473161969744) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756220) (lf 8707800059272789360708) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14295670933) (lf 1144037459110920259) (lf 14295670933) (lf 14295670933)) (node (lf 4362592287) (lf 698134917183275016) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 7305739390291907379208) (lf 17248821471) (lf 17248821471)) (lf 3326247)) (node (node (lf 3557138469) (lf 1135007171320184886) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 1130504671069667342) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 972886380693209102) (lf 15503777959) (lf 15503777959)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 116559172567124) (lf 13221666949) (lf 13221666949)) (node (lf 532527) (lf 1135007172125491254) (lf 532527) (lf 532527)) (node (lf 14027432137) (lf 891813891691561016) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 972886382303821862) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7527046280383705464964) (lf 900827139937992756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 918828887218683948) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 138005219836022) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099197104318) (lf 8707800060372300988486) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429905047) (lf 139648446890110) (lf 14429905047) (lf 14429905047)) (node (lf 12953575609) (lf 1130512367248523272) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 127005875364007) (lf 116557896908878) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 747682760227078164) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 972891878654083092) (lf 68726792429613) (lf 68726792429613)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 107214061027358) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593222676) (lf 1135019266753396812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 1130512371275055172) (lf 16309215443) (lf 16309215443)) (node (lf 8523800663) (lf 972885284000137272) (lf 8523800663) (lf 8523800663))) (node (node (lf 95667176464518) (lf 918839888039215168) (lf 95667176464518) (lf 95667176464518)) (node (lf 1564851) (lf 954858784151945262) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 1071975472529522768) (lf 3293443) (lf 3293443))) (node (node (lf 1777801) (lf 819749699845537836) (lf 1777801) (lf 1777801)) (node (lf 46734412128261) (lf 140754333794312) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605)) (lf 3342673)) (node (node (lf 7046750217) (lf 95667980976158) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 1130504671606538262) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 1062968269382451222) (lf 139104127393965) (lf 139104127393965)) (lf 107214464483380)))) (node (node (node (node (lf 1335429) (lf 138548129792067) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 1008900885000749100) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871749) (lf 1071946881670430756) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248936145) (lf 9076626836764408348708) (lf 17248936145) (lf 17248936145))) (node (node (lf 1006739467) (lf 918828892922937388) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 864786790262095902) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1130531063107223622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 9003056044246666379320) (lf 7852597305) (lf 7852597305))) (node (node (lf 1243039680132456466) (lf 116561319460942) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 12953559197) (lf 8265096213702441074752) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 8560027915313891016712) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 140753864687732) (lf 3277079) (lf 3277079))) (node (node (lf 1843345) (lf 98965710815284) (lf 1843345) (lf 1843345)) (node (lf 98530627489893313900199942) (lf 1130533258238197772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 1098997065730392076) (lf 7986798663) (lf 7986798663)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 98966516031540) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 918833290499686452) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 1130531060959739942) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 9003074047650059616292) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 918841538044854318) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 1008922871206674462) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1071971070926241872) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 1062968272469459012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136283269) (lf 94568470151212) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243487) (lf 698139315229851656) (lf 4228243487) (lf 4228243487)) (node (lf 141302345441489) (lf 9076626821371245559816) (lf 141302345441489) (lf 141302345441489)) (lf 3391803)) (node (node (lf 99517413499013) (lf 105562780581952) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1130512367651176462) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 1062968268845580302) (lf 15638241481) (lf 15638241481)) (lf 3424633))) (node (node (node (lf 1006706695) (lf 117660831678550) (lf 1006706695) (lf 1006706695)) (node (lf 12282405043) (lf 105563585888320) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 118759605100600) (lf 15101206729) (lf 15101206729)) (node (lf 139104664330421) (lf 1044953871946678310) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603750411) (lf 1135006070465912884) (lf 25840603750411) (lf 25840603750411)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 1062977065811017832) (lf 15101272277) (lf 15101272277)) (node (lf 141304359002305) (lf 1062968272603676742) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10134659209) (lf 100065222246430) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231151800) (lf 138003205914632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8707800026287440527368) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 1035927981531652258) (lf 139647641436238) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906183) (lf 891797948303196180) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726093) (lf 1098997066267262996) (lf 15906726093) (lf 15906726093)) (lf 116561319460899))) (node (node (node (lf 13355835527) (lf 107215269134366) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 139648446742606) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 138003206406212) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 972886383511781432) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956873) (lf 1008911876090257472) (lf 9731956873) (lf 9731956873)) (node (lf 1466539) (lf 8265006135112823734324) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 140754334613612) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 9076843033735778336848) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 963864887921655852) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1130484879725854732) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1153056753664835592) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 3825508361) (lf 109961632350238) (lf 3825508361) (lf 3825508361)) (node (lf 8560262138234951729288) (lf 138003206029334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61030076637231) (lf 140751985098774) (lf 61030076637231) (lf 61030076637231)) (lf 105562780467235)))) (node (node (node (node (lf 1335431) (lf 139647641436227) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 819750800162471982) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 140754334023716) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248886993) (lf 8560181053094384680996) (lf 17248886993) (lf 17248886993))) (node (node (lf 13624254603) (lf 954870334929666092) (lf 13624254603) (lf 13624254603)) (node (lf 101717107859607) (lf 1144009971319816222) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1098987171132375110) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 1153056756886061112) (lf 1024123) (lf 1024123))) (node (node (lf 12147925139) (lf 963886874261880899) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 7822338331533634011208) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 1153056760107286632) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1135006071808557108) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 1130537656284774412) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 972858892902105102) (lf 16577798375) (lf 16577798375)) (lf 3342691))) (node (node (node (lf 9463472261) (lf 107214598799414) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 1144013271868620852) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 1130534359494672422) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 972878685722312742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479126669) (lf 963877534318641198) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 1130538760359821392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884832141422) (lf 140751985475652) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 47830836371475) (lf 105563586428992) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575599) (lf 1130493675550572552) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191888) (lf 972885280778911752) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408193)) (node (node (lf 1026919682631049378) (lf 1135012668878323776) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 1130531059349127182) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 1153055654555844622) (lf 7315742795) (lf 7315742795)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 138548935098435) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 1135012669683630144) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1062950677531951160) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 8707908129171172032550) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9961448981879698046982) (lf 864791194952532022) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516123) (lf 819750794927980590) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1099005862830047336) (lf 680011) (lf 680011)) (node (lf 17249050817) (lf 1153049061244076102) (lf 17249050817) (lf 17249050817))) (node (node (lf 14563860617) (lf 9664315422) (lf 14563860617) (lf 14563860617)) (node (lf 680003) (lf 1130533257969762312) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1062968268442927112) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 3825524773) (lf 1144030863249358932) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035269) (lf 1044920335634071572) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484325) (lf 972867689532129302) (lf 16980484325) (lf 16980484325)) (lf 9664225310))) (node (node (node (lf 7305658333200028598407) (lf 116561319460894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460757) (lf 1135024764311535702) (lf 134702859460757) (lf 134702859460757)) (node (lf 1531287650685304852) (lf 1130533261996294212) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140204310323415) (lf 1153030368606601272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114908697043081) (lf 1144019869408149568) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 140754334629998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 1153052360450097232) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 810743600102408238) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 1130494775330652172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933)) (lf 3539287)) (node (node (lf 860217) (lf 117658213859358) (lf 860217) (lf 860217)) (node (lf 99740291179273090748661770) (lf 1130534358420930582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 972868789983297572) (lf 16040943791) (lf 16040943791)) (lf 109964250185800))))) (node (node (node (node (node (lf 155653) (lf 13087408206) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 810742501396086828) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 891802896575283236) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 7231952429390097743908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490004103) (lf 783720904101576748) (lf 13490004103) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 783720896249823262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 140750642962500) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050111280365750) (lf 1153035866164822072) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3422740499) (lf 109964249645128) (lf 3422740499) (lf 3422740499)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1152998479547695112) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1099005866923688040) (lf 3211535) (lf 3211535))) (node (node (lf 1288063580369010702) (lf 95667175931950) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 7822338331541218279556) (lf 891797947766325260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 972878683977482252) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457))) (node (node (node (lf 1597587) (lf 94568940011564) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 954858788983832622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 891803996086911014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753462165712) (lf 1071975469576732708) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1155085) (lf 1144008874291871788) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 963875879145439262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540295949585891350) (lf 140754334302278) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056435) (lf 1153030369411907652) (lf 2056435) (lf 2056435))) (node (node (lf 14295474325) (lf 1135024766928781398) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 9372081013107238862932) (lf 1564735) (lf 1564735)) (node (lf 23623114832) (lf 9002758780282980319240) (lf 23623114832) (lf 23623114832)) (lf 3227943)) (node (node (lf 1400995) (lf 100065222443062) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 747682759824424974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1153012773601722382) (lf 16040911015) (lf 16040911015)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 112163273539660) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 954863187030343734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525640) (lf 140754334040102) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852433461) (lf 1153022670817132582) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 819754092724666420) (lf 112711552966797) (lf 112711552966797)) (node (lf 466997) (lf 8265006130714777223212) (lf 466997) (lf 466997)) (node (lf 123709622509781) (lf 129756868862060) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099734106334) (lf 1153055658179723332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429642899) (lf 117658214334550) (lf 14429642899) (lf 14429642899)) (node (lf 1144019871287656622) (lf 882790748243132424) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)) (node (node (lf 3691372583) (lf 963882480107700300) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 1130538755930636302) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 972885281584218132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 94568939094046) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 1144024266984898632) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1130538758749208632) (lf 14430150867) (lf 14430150867)) (node (lf 8523800691) (lf 1153055656166457382) (lf 8523800691) (lf 8523800691))) (node (node (lf 783705509597364358) (lf 963877534855512118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548459) (lf 9371810776238875213870) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1071986464089030764) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 1153056757825585222) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 139647641436190) (lf 14563844233) (lf 14563844233)) (node (lf 1613893) (lf 1107970729612066824) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (lf 3178833)) (node (node (lf 860199) (lf 1144037460319125600) (lf 860199) (lf 860199)) (node (lf 128107668971721) (lf 1130537656821645332) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906480301) (lf 972886381230080022) (lf 15906480301) (lf 15906480301)) (lf 107214061830190)))) (node (node (node (node (lf 1106053) (lf 123154966773827) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 94568469610540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1044925283906158628) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960209) (lf 8560118002699601379364) (lf 16040960209) (lf 16040960209))) (node (node (lf 13490069641) (lf 819749701120606252) (lf 13490069641) (lf 13490069641)) (node (lf 31339772698647) (lf 94563234840606) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 118760544624710) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 1098997068683182136) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220629) (lf 112163272900684) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 1008911876090347584) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 6789140484234552836104) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 1108015265201700972) (lf 3195157) (lf 3195157))) (node (node (lf 12953297041) (lf 1144009972528431150) (lf 12953297041) (lf 12953297041)) (node (lf 1630279) (lf 1044920335097200652) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1153035863212032012) (lf 7986864231) (lf 7986864231)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 95667981148206) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 1144009973333737518) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 118758397141030) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896979) (lf 8707908128071660404772) (lf 7986896979) (lf 7986896979))) (node (node (lf 112709673787531) (lf 864786796906020910) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076626847213796245654) (lf 1008916274136809502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 1130531063778312272) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436586065690684) (lf 9076734940747651481668) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99516339626117) (lf 1144052852273938499) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 1130480481410842632) (lf 8523358271) (lf 8523358271)) (node (lf 15101305049) (lf 972878683709046792) (lf 15101305049) (lf 15101305049)) (lf 3375413)) (node (node (lf 29140078338053) (lf 1144014370574942262) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 882790748645785614) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 972891878251429902) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 116561320050772) (lf 13221798021) (lf 13221798021)) (node (lf 532525) (lf 1144014371380248630) (lf 532525) (lf 532525)) (node (lf 114912724066449) (lf 1130512370469748792) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706483601589) (lf 1153030367398641702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7527046286980976582794) (lf 107214463942708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 17181638811) (lf 15101272279) (lf 15101272279)) (node (lf 9408965512754617893054) (lf 9076734941847163109446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782145171) (lf 94567664025630) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559225) (lf 936833943771676680) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1153030365385375752) (lf 1876163) (lf 1876163)) (lf 3211591)) (node (node (lf 127005338427527) (lf 117657408553038) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013063) (lf 1130494775867523092) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792233005) (lf 1044953870738718740) (lf 68726792233005) (lf 68726792233005)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 107214463729694) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 1144026466008154188) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 936856485035114564) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8560172056890246201400) (lf 8523800631) (lf 8523800631))) (node (node (lf 95667109314694) (lf 954868685058244672) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564843) (lf 963865983540903982) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1108015261108060268) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 1098997070293794896) (lf 3326211) (lf 3326211))) (node (node (lf 1777849) (lf 864785696119324716) (lf 1777849) (lf 1777849)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9076861008551869251592) (lf 7852564549) (lf 7852564549)) (lf 3195219)) (node (node (lf 466981) (lf 98966515908638) (lf 466981) (lf 466981)) (node (lf 8560262142083443769540) (lf 891797948437413910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298226494919463764140) (lf 1071975468637208598) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 100066498052150)))) (node (node (node (node (lf 1597573) (lf 138551552508028) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 1135001674567352364) (lf 7315234853) (lf 7315234853)) (node (lf 112713566560397) (lf 1130537657895387172) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 1153022670682914852) (lf 17248919785) (lf 17248919785))) (node (node (lf 5033287691) (lf 918841537910636588) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407855654) (lf 95662746484766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1062958374113345606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862825528) (lf 1153049060304551992) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10182981059645083369476) (lf 117660831105102) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980123837) (lf 9298113881832055013440) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 8707601867903835865096) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 140753998905462) (lf 3359007) (lf 3359007))) (node (node (lf 1843393) (lf 954862086713409588) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 1071941932861472780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 140751985016844) (lf 7986798631) (lf 7986798631)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 107214464581684) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 98966516121652) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556239) (lf 1062940781927301158) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 9076861023945032040484) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 95668451000366) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953558581) (lf 1008923970718318622) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 1130534362313244752) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 1071975471724216388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7822230220957683957892) (lf 95667981778990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341871) (lf 698140414741495816) (lf 8523341871) (lf 8523341871)) (node (lf 15101272273) (lf 1153022668803866632) (lf 15101272273) (lf 15101272273)) (lf 3522875)) (node (node (lf 125906229502117) (lf 954868683783176256) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 936833944174329870) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1071975468100337678) (lf 128108541542600) (lf 128108541542600)) (lf 3449251))) (node (node (node (lf 1543577607) (lf 123155772080195) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 954868684588482624) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 138003206307896) (lf 14027399313) (lf 14027399313)) (node (lf 134705544077493) (lf 1062968270456193062) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43432789794827) (lf 1135014320561684532) (lf 43432789794827) (lf 43432789794827)) (node (lf 499763) (lf 963864884029276204) (lf 499763) (lf 499763)) (node (lf 14564368585) (lf 1130533264412213352) (lf 14564368585) (lf 14564368585)) (node (lf 17249067233) (lf 1071975471858434118) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237129) (lf 105562780467230) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 1044920334828765192) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9076734907762302648328) (lf 1892547) (lf 1892547)) (lf 3342663)) (node (node (lf 1035923583015338118) (lf 963886878154211412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 936833944576983060) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 140751985082388) (lf 15906726061) (lf 15906726061)) (lf 10470162499))) (node (node (node (lf 11208417415) (lf 109964249595934) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 1008922875233304660) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1044942876092203076) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 8560181064089500958776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466523) (lf 9298023803242437673012) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1099009161364930670) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 1153049061915164752) (lf 3383707) (lf 3383707))) (node (node (lf 253979) (lf 1008900884195442732) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 738675560435449868) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 972858892767887372) (lf 15638241477) (lf 15638241477)) (lf 3408215)) (node (node (lf 7046897701) (lf 112160655638558) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443769480) (lf 1044920335768289302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 1153049058022850582) (lf 69826438094895) (lf 69826438094895)) (lf 105564056191040)))) (node (node (node (node (lf 1597575) (lf 139651064135806) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 864786796436258862) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 828753601303609382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144976) (lf 1153030367264423972) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11476787339) (lf 1008900880973979692) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 1135006070465789982) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1130537660177088582) (lf 65426781003799) (lf 65426781003799)) (node (lf 1040507) (lf 7674737355146901635140) (lf 1040507) (lf 1040507))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 963880277192065096) (lf 12684992669) (lf 12684992669)) (node (lf 23623114832) (lf 7231871349203642138632) (lf 23623114832) (lf 23623114832)) (node (lf 3522847) (lf 9076870070726705397868) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1144013271063314484) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 1130538755796418572) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 6125057700878335901710) (lf 15638257863) (lf 15638257863)) (lf 3178861))) (node (node (node (lf 10000343173) (lf 105563585773603) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 864791194482769974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 1098969578946330662) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 1008901980485607470) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 140751448268880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884832141374) (lf 8707908145663846449220) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 47832447049751) (lf 109961632940104) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 747682759421771784) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 1026915284114751620) (lf 1144019868133081152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 1062934733740933134) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 972859992816402452) (lf 16040960235) (lf 16040960235)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 138551552606332) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 1144019868938387520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130533261190987832) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 9003056034351061729318) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9961593105863866925062) (lf 900827140072210486) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1007679) (lf 7896026214343152943150) (lf 1007679) (lf 1007679)) (node (lf 1558312546783019034) (lf 1130537662458789992) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 17248821441) (lf 9076861042636729712710) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220745) (lf 116557896908830) (lf 1220745) (lf 1220745)) (node (lf 1614019) (lf 1071941932593037320) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1098997065461956616) (lf 1990851) (lf 1990851)) (lf 3375437)) (node (node (lf 2617548809) (lf 1008923973939626070) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 1130531059751780372) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 9076536757075279380502) (lf 15906676941) (lf 15906676941)) (lf 13087408158))) (node (node (node (lf 1122313) (lf 117660831105054) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1144031963566293078) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650685190164) (lf 1071964473856475204) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 140204310323383) (lf 972891881070002232) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14026940557) (lf 1144019866924638272) (lf 14026940557) (lf 14026940557)) (node (lf 2056347) (lf 900819986267308086) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1130538762775740532) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 1153055658985029712) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 819750799357165614) (lf 10537312397) (lf 10537312397)) (node (lf 125908377247941) (lf 828747552983023628) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1153011673955860492) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 860169) (lf 123155772080158) (lf 860169) (lf 860169)) (node (lf 15772262603) (lf 747687708499165220) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 8560036937906308562980) (lf 17114718439) (lf 17114718439)) (lf 112159850332227))))) (node (node (node (node (node (lf 90119) (lf 116557896908867) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 819749700650844204) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1130512369127571492) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 7305739405685070168100) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731907717) (lf 878297596391964716) (lf 9731907717) (lf 9731907717)) (node (lf 9002857884217955877012) (lf 810742494416699422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 140754334285892) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280234678) (lf 1044953873154637880) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5570224147) (lf 963880284506996808) (lf 5570224147) (lf 5570224147)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 972859992011096072) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 1108013066178445416) (lf 3244303) (lf 3244303))) (node (node (lf 1286289) (lf 963865987433283630) (lf 1286289) (lf 1286289)) (node (lf 8412634141899923931268) (lf 936833944040112140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 107213927710764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 963865988238589998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1130512369261789222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753327947984) (lf 1098997067341004836) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9887797121270128132100) (lf 1144021519279570988) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 1008911876090232862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 118761215713360) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 972891881875308612) (lf 2056427) (lf 2056427))) (node (node (lf 12147925125) (lf 1144031966183538774) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 9371954913417183887446) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 1153012773199069192) (lf 15101321433) (lf 15101321433)) (lf 3260711)) (node (node (lf 1466531) (lf 963870385479794742) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 1130494775464869902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 972878684111699982) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 10469621827) (lf 13221601413) (lf 13221601413)) (node (lf 385069) (lf 963870386285101110) (lf 385069) (lf 385069)) (node (lf 1513262256791060552) (lf 882806692436803640) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329169461) (lf 972885282792177702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6346382602072256233604) (lf 878301994975412276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532537) (lf 7527172396562072010796) (lf 532537) (lf 532537)) (node (lf 119311441764553) (lf 138004548747372) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099734106302) (lf 972891882009526342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12282159239) (lf 123155772473440) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 972886380290555912) (lf 1892581) (lf 1892581)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 1135019265948090444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 140754333843470) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 7674737328758622568468) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 107213926793246) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 112160655654988) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 140754334187576) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 7305793459875714990136) (lf 7986896983) (lf 7986896983))) (node (node (lf 79174434898054) (lf 1135007169977540662) (lf 79174434898054) (lf 79174434898054)) (node (lf 1548443) (lf 7527172397661583638574) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130534364192292972) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 1044953874765250640) (lf 3219847) (lf 3219847))) (node (node (lf 14564139157) (lf 783720902826508332) (lf 14564139157) (lf 14564139157)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 9076842994153359736840) (lf 7047258181) (lf 7047258181)) (lf 3211601)) (node (node (lf 3825524745) (lf 1144052853481914492) (lf 3825524745) (lf 3825524745)) (node (lf 119311039013001) (lf 738675561106538518) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127590605) (lf 972891878788300822) (lf 139104127590605) (lf 139104127590605)) (lf 98966986424372)))) (node (node (node (node (lf 1138821) (lf 123158389719136) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 954857689472204844) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 1062939682415673380) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248936169) (lf 8707691955289546227748) (lf 17248936169) (lf 17248936169))) (node (node (lf 900799099506311300) (lf 864785697394393132) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508519) (lf 1144008871808172062) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 138003206422598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 1108004267937939512) (lf 7986913337) (lf 7986913337))) (node (node (lf 46732801122323) (lf 963882483530252364) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559221) (lf 1135012667535769664) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 7674584199774221926408) (lf 16980353181) (lf 16980353181)) (node (lf 3162391) (lf 140753327816812) (lf 3162391) (lf 3162391))) (node (node (lf 15101075613) (lf 819754097892048948) (lf 15101075613) (lf 15101075613)) (node (lf 47834058006599) (lf 1130531059214909452) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1044953870201847820) (lf 7449927751) (lf 7449927751)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 107214061928494) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 819754098697355316) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 138003206160422) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395719213236274) (lf 9003056033251550101540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95118293049483) (lf 900815593925050414) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 1008918473160097822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1062963871671484496) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 1153035866970128452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117108525670533) (lf 1144052856904466556) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 698136016694919176) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 8560117987306438590472) (lf 15101305041) (lf 15101305041)) (lf 3391797)) (node (node (lf 55528894341157) (lf 900825488254632000) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 1130511268139532302) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 1153035863346249742) (lf 860233) (lf 860233)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 117658684194902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 900825489059938368) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 936849887965347896) (lf 15101206733) (lf 15101206733)) (node (lf 139104664461525) (lf 972891879862042662) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7527046286980976582788) (lf 954870335466537012) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953526453) (lf 7896125292435443646508) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 17181638779) (lf 14564384969) (lf 14564384969)) (node (lf 17249067261) (lf 1153035867104346182) (lf 17249067261) (lf 17249067261))) (node (node (lf 963870385950048390) (lf 95667175669790) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 1130517864806744072) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 972891877848776712) (lf 1876131) (lf 1876131)) (lf 3227975)) (node (node (lf 127005875298439) (lf 123154966773838) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 828747553519894548) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429720636300764741676) (lf 1062968269248233492) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506559))) (node (node (node (lf 10134610055) (lf 107214597963806) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 117658213859406) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1130517868833275972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 8707746009480191049784) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 963875884313002048) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564827) (lf 8264961099116549947444) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1130538762238869612) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 1108004269548552272) (lf 3416479) (lf 3416479))) (node (node (lf 14564139145) (lf 918828891647868972) (lf 14564139145) (lf 14564139145)) (node (lf 97926681115941660810297348) (lf 1130481581190922252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1153051256106614792) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 303113) (lf 100066027552798) (lf 303113) (lf 303113)) (node (lf 7969930299079227113608) (lf 1130512368188047382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1098997066401480726) (lf 1957999) (lf 1957999)) (lf 100065222352950)))) (node (node (node (node (lf 1138823) (lf 139647641436195) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1144008873822109740) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 1107975678689460260) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 972885282657959972) (lf 15906709713) (lf 15906709713))) (node (node (lf 9597722763) (lf 94568939372588) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 954858784151683102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1130533262130511942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105818168) (lf 9076861034940148318264) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1243039680132456452) (lf 138551552344142) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 12685058221) (lf 8265105220901695832128) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 9002749773083725561864) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 9076861061328427384936) (lf 3408159) (lf 3408159))) (node (node (lf 123158188490896) (lf 963869285968166964) (lf 123158188490896) (lf 123158188490896)) (node (lf 98531217821732469624815622) (lf 1130534357749841932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9076861010750892507148) (lf 6912794663) (lf 6912794663)) (lf 3228003))) (node (node (node (lf 2483200005) (lf 100066498150454) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 1008905283047260212) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1130533259983028262) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1153055656032239652) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 107214061289518) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825655861) (lf 7527055302971760164908) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1098992668690514000) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 1098997069488488516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 98966516662324) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1130485978969063432) (lf 8523341855) (lf 8523341855)) (node (lf 17248821465) (lf 7305793433487435923464) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 125906229436549) (lf 963875883037933632) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 1130517865209397262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9076861011850404134926) (lf 1925227) (lf 1925227)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 123158389817440) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 963875883843240000) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 1044936279022436408) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513980628) (lf 1071975469710950438) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 43432789794823) (lf 1144013269854871604) (lf 43432789794823) (lf 43432789794823)) (node (lf 499739) (lf 1144008871808450604) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 1071984265065775208) (lf 15101272265) (lf 15101272265)) (node (lf 17249067201) (lf 1098997069622706246) (lf 17249067201) (lf 17249067201))) (node (node (lf 1515671) (lf 109960827043870) (lf 1515671) (lf 1515671)) (node (lf 581699) (lf 1130531058946473992) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515)) (lf 3457353)) (node (node (lf 1035927981061849222) (lf 1008922874427998292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1130517865612050452) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 9076861015148939018260) (lf 139104127639757) (lf 139104127639757)) (lf 13087506576))) (node (node (node (lf 13355901063) (lf 112163272884254) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 1144030864054665300) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531287650685304900) (lf 1130531062973005892) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204310421687) (lf 9002902921859335503928) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026940559) (lf 1135012667535679552) (lf 14026940559) (lf 14026940559)) (node (lf 2056371) (lf 8265096207105371308084) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 9076861048134287851600) (lf 3178761) (lf 3178761))) (node (node (lf 1286299) (lf 1135001673762045996) (lf 1286299) (lf 1286299)) (node (lf 112713432342661) (lf 1130493675819008012) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 6125057699778824273932) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 7046733833) (lf 10469621790) (lf 7046733833) (lf 7046733833)) (node (lf 8560262142083443753096) (lf 1062934734277804054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503516619794991923246) (lf 6789149506826970382372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105562780491840)))) (node (node (node (node (lf 1204363) (lf 10940022814) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 900815593455288366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1130504672680280102) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753462198504) (lf 972891879727824932) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13624270987) (lf 1008913530458210348) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 1008906378532012062) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 972886384317087812) (lf 1007731) (lf 1007731))) (node (node (lf 117110136283283) (lf 1135023667417153620) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 1135017065582280776) (lf 16980091053) (lf 16980091053)) (node (lf 23623114832) (lf 972868788104249352) (lf 23623114832) (lf 23623114832)) (node (lf 3178789) (lf 1153056760375722092) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 864791193677463606) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 140754333827084) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 972867688995258382) (lf 15638257831) (lf 15638257831)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 105564056289344) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 900819991501799478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 1130537658029604902) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 8707691956389057855526) (lf 8389566579) (lf 8389566579))) (node (node (lf 95118293049477) (lf 1135014320159031342) (lf 95118293049477) (lf 95118293049477)) (node (lf 466999) (lf 7822230229749414133804) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 140754334384208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832075838) (lf 9076843027138708570180) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10256632915856606773254) (lf 112160656195660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 1130494775062216712) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (lf 3522881)) (node (node (lf 1026919682161262724) (lf 109960827093064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 1071941932995690510) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 972867689397911572) (lf 15906726091) (lf 15906726091)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 139648916750462) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 918844285615964232) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 1071957876786708536) (lf 7718215763) (lf 7718215763)) (node (lf 9298262528114529304756) (lf 1153049059096592422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9961593105864873598982) (lf 107214598160438) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 94905178124558540946620442) (lf 9371765740242601426990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1108013062084804712) (lf 1827037) (lf 1827037)) (node (lf 1157564759124213952) (lf 1153051260267364422) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1515669) (lf 117657408552990) (lf 1515669) (lf 1515669)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1108004264716713992) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 7046750245) (lf 1135024763506229334) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906181) (lf 1062934734143586324) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 972868789043773462) (lf 15906676909) (lf 15906676909)) (lf 94568939913260))) (node (node (node (lf 1188989884648439812) (lf 138551552344094) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 1135030261869674592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 1130534361507938372) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 8560226100085774745656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14026940553) (lf 1144021520621748288) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150015983770) (lf 9372080996614564446262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 140754334679156) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1153056758496673872) (lf 3195149) (lf 3195149))) (node (node (lf 14832345229) (lf 864786795630952494) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 1130504670935449612) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1153012773467504652) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 7046897673) (lf 138548935098398) (lf 7046897673) (lf 7046897673)) (node (lf 13758980235) (lf 828752501791981604) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 8707610890496253411364) (lf 16040911023) (lf 16040911023)) (lf 112163273441356))))))
set_option maxRecDepth 524288 in
private def p28415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1206244848086df0d541b747b586360bfa3c0c6c10d051abe2bc86ae8537068c14d477789ba1ddc3da878085370a6c7b0447988f240543b847ab8b5240623d2c0791ee11c9625990288e131cac2a287370f350e66282849281bf08b42cb819b06ae10dc80987a50f561ec439b874f0e4a1c241cc81c7027a037a809c4371ffb16e42fb479f8f721e7a687d0311a1d1c0e3db87029c3f1ec43d24e09842e15a420690328e5315d43944d0f9c3e38240b58d0e9c1307e47044729890a404a06dc1030066036a376c6310d050456132847502291b962c7843707290e961af859d07ae0e9224cc1a31ec1125624a84e10931036e2cb806503360d5c049822d1ffa1bb437586e50e6e1e0c3dc87550e521c141cb81c7027a036a1c4c35d0711411e1ca904581ba1c1c3a7504389e213ac25c504184a60c3c13f503f85e608ea81ec561041217ec120503b85ca08ea81cc59f206f0f8c80f503582861d0c387c7b70e1d40ae1ae8047205540ce2dc85cea06305b470f502f8206050a816c5550aae009a815c41f070d107620e841509f540a625684faa04f05f402180c8a04b0a8415182fe8f2b1ee43ca854483af068c0eb50238df201fa810c59d0792407e2ba85b48e8b1d1403f501d8ea617dc3c187a8a03708bc2fb5019853a075a809c35d20251abe31886af0cad3f1e10482fe8e8b3f1c3a250138096404a80bc59f1f4140563df87870a3d404e1ef8388a023012c0b8500f801a00742bf84830711403627584208f83156430344c186be0f2c3e044bf897e13a42604f7980f23de2805c4c92013119425e50078c6215fc2b05003a006050a802c57f09063f0a39fc35d0e7d400e3898750a003164c24f8396855f169c03683a6855b0ab417582ae9fd700ec0778fea9fff15cc2da4ffd80b6024c00547a78cae095c32d47078f621c1a1d0c35f07411c9e39387138f4e1c4a144c07307490a1614482e305093d8603c8f609ff7049428484929583129c1d04abb95822bd41868aba95830c1c181830515813fe627284df06821b22330c1a1008a06e232dc6610a96196a58ac6430c8a2c52240c48109f53fde04b80c69feb18c432c4ff38c6215fc32c4ff1867e0a9a7f7c55f004d364e7f78ee69b0b36146c986931b1d3fbe77686931cf93fb609882829fd7025c065468b8d461a8436f46878d0e154c3454fe986763dda7f3c35d09fa13fc1c547358fa20b7c3a087348e631ed43984fe58b421b043424fe38d0a1a0c15284ba853f0a7c25d4fe1812e03227efc17b02ee03227eec4670c753f6e04b80e69fb3069410180269faf006c2b04fd58b2e0e561ab83949e233c443498e8e9fa70d5c03283969fa3094c17f4fcf8d1e3a1a7e6c1a30b4a15827e5c2e709f53f26116898493b327644cd864113292766321864513b13f1e3dc86f89f8b3f043b2474b8e961edc37b47c78f8e1f243b74f9d80323e725f2c20104750986631826117c93f0e1ae83e10f8301041c447bd8ac21a9431b84fa8ddf1ef437787870a411ece3e086970de31bc43d9436d86aa0db21c8c35707213f063db874a8c671a943194fbf86aa159c1dc836c8c6718cc27d4fbd8ca61ad2067c3f9081d0336066800f019d3eee35185170cfe1b227dcc175066603640c24fb78c9e19242b046bb8d3a19ac35d45cd861a17343564fb58f1a1e3c39e4fb3867a1b2a7aec4a51eba1c6235bc50b0d6d3ec635086b50d6e18c42bc85609f5f068401f858104ee06fa7d6c04b07091b9e00586e70dc93eae2e18402875301dc1d44fa98a461afc7d3cf2d0f090ea61af84b70b4e0ea27d2c3430d993e8e2ba83829f43068c14d81d69f3f0d04363448788fe121c27d42358a36065a04ec09d046a03927cec01f01cd3e6e12d82fe9f33094c1544f979cfa3b9c3488eee9f0b05dc7c246cd8d461b321d1c35f07453e561ae81a1009a009a7c9c46509f53e462bd841b07151c363dc870c9f1f0c3c0cb4bbf97822efc27d4f8d8b0601341c347498f061d227c5c6310d110e8e25483cd07453e261e78f878b3a3e02051c17b0145027e04f80e69f0b13ec17481809f070d7c1d14f8186be0e927bec5ab04793de61af8f7c8e2b3de438a4f7f8bde090237ac6f50e293df62d583a49ef716a40eb4f798f921e12094c11d0252009a7bbc20104813dd628284909ee70d7c1d44f5f9ebe148a7b8c35f0b560ea27b7c465092d3db63a387018f621c023d0c7b10f413dae31886569ed313fc2114f678a020c6c7b2c6a10d6d3d8e3dc87449ec316ac0eb47738f921dca37ac6f50f0a148a7afcf350f0d1de63c787789ebb1bc43bb4f5b86223d2a363c6a30d8d3d660bd80e68d57190c18586aa8e5b1f1c3e4872c9eaf080411e4f558a8e1a127a9c5a10d093d4679687ba9e9f0ac417982449e9b06940d382fe9e97080411247218e421edc3a14f4987fe13ea7a3c6a1063e17ac35c4f458d361aaa7a1c067011e003c0734f4180de039a79fc95706911cbe3df872e9e7b0d841b184fa9e77094c79cc201062e0bfa4abcf350e751e4e4df80d912ad1cfe2bf838881d71edc39040e981d2005c07546f38de61cfa371c6e30f26151279bc46509253cd63df87bc9e67019c0734f318e723cbe3e487148e371f3c3c7871a9e5b1f243e34f2b862e0882794c7c70f921ce2793c1750656060a792c3fd08413c8e2e282f909f5) (q (ReplayFast.packedGroup 6 0x35b40f181ef1cc238d42cf8ef78aee16d276ece971e2e00348428d6d03c607bc7308e350b3e15dc76e8ef71e1a0f942da4edda10a35b46db90891db90f3e1e78288a11b1674845c3d30b6942267c383d31e193a5e84281fd1ad9375e2d581d49b6f163c02c802b085a33be3a5839499db42146b68ced0dcb07bc71a405380a61b92676d0851ada33bc74b8ced03c63982677d08503f235b2676cf1d210a35b40fe8ced1e2e422477b4ceda10a35b46778ced03fa3c5c2bb9065037e014403c807104ea3b746db8dd7076a00b4372c6e50e971d2c03f50898c363c7a843c581037d42160b58f0ca107094c19f82aaa103123c83fc4df097941f62a38f80a0f7151c0de5079862e3d2a83bc0bd084941d60958f36a0e705140855071807e01ac832506f8aee06f2832c59f0aee415e0eb81d5037e3cec0de50418b0606fa81bc2ed0449401e2c181bc874b01b41d2442b80da0f5c0474425884a138c2154df98bca18826edc2390f6116de8038dda80bb017481b42a58b520a947c540db8f0a148202ec16902ba036c046805d0b6e01ac2cf81d707d6343c6fc842f1c160b141638993208226ca6fcc0db0b6e16b46fc45b782d205ac2db504586720d4a7b8c0350812381a7b6c5210e661e1a703c4450ece1d947b18fc11c0d368602f86e5046241122dbcda101b616dc02e4e2984a609fa713c5a903a936860b48da09c0b096c7ee4da19c0a3682712c2090ac116de02f8d0f085e0e340d183ab07da382c71086910d2616247148e271c560e542d4878320ca1d3c2db8e251c3e08c42fb4e1b891a0e2a702c05d00d63dc26fccdf91c360fac70c4df987aa0f5c710405d80ba40da3aac7af1e4504fe2b48093006a085c0538f6d06d901760b58dfb01b60eac6fc81691a1e0d5c0b587b707c6165c82b813f0e9a1d443aa87130e5601726fcc0db02d21edc1eb8df8827f0784702405d80ba066c0b4815502ba382c6ed8dbf051a040c01c81c7027e1b9a836c47100720dba835c16b07d941a628086b0a0cf13f424850658c621e02831c4ff08413f167e28444a0c3047c0854f23806a3c8a82fc56d06dd417617082b0a0b7010481cc575070d3f8e2cd85b481b705ac06d803b01f205a458d8fe2a00f127c7144d9f95da04f456d4b1b80d6023a481c1a30b4a075c013825902151ede3db8e0d03ca37da06dc16b01b51f2623a8b1a8f3714f41b640db9b3e343c06d879b02aa1f24803815d1bb6016c70c8e171af236fc1ab842f006a024c204810312051ee627884228f5f1da43a3479b8f5e01b43cd8e170772388206dc16b1b3e05ac82d87b902aa057482e8d791bb636fc06d90391bf5417682d90071c31240e48186e70ece111282dc16b0f9305a43e48e0aa03340641ca5059891a1cfa829c06d1f0540de0b58d9ea00f01b43cd47b98f7240e40b581691fc540062cd90369fc7382c0f08dfa9f7f06040cb47b99a1e3efc03687b89f9f0ffc0514c07980a301c27d4f4f867e3d3a7dfcd0f1f061ee60b587b89bbb0a341478ddc9c0f0db429e83949bf337e40f08e069b4336847034fbd8b120e523b5c72b0ed53c8e2048fbe9bfb15ec1c34da183f6386a3e4c1fb1c411efe217842d1b411ee670c83b31c411ede0fd81e11bf91ec62d281d48f5f38641d68e168f5b16ac1d3479b8b3a0e9a3ccc5a91fc51e5e0338f8081bf017406f478f8d4e3c8a3c6c35d20a51e0e1ae90068eff0d5c800477d8d1a3f3a2e6c69b0b991d063508fbc819f10f4067418582ea06120d8c19903610dc61aa8370830705d40c141c78336071a1cbc357072d1af634e86bc8d571a6c355439386ae0e4a356c69b0d591afe34e86be8e3b1d0438e476d8f1e1e323b1c78f0ec51bae3c186ea8ea71e0c3a947618f5a1d823abc7ad0ead1cce3df873285bf1efc16f475f8f7e1d7a317c7c90c5d13763e484dc87f71ec41fd47698f621da2231c7b908c51bfe3dc86fe8dd31edc37446e18f6e1b82317c7af0c5d15163cd85448eb71e642a247598f2e151226ec77d09b91cce3bf84dc88c71db423143fb8eb60fea374c75907f50b7e39982de80171ba400546e18dc2002a375c6eb0015415e2cb8065085e0e5282ac5a307411b9602f86e485130d7c1444fdd8d4a3f727eac0651fa93eae1b08faa8d6f1a8435b4fad86ba3eb27d9c6a31f650e8e03b83a29f230d747c84fa386ba3e8a04ec0710139042e0bc810a8c771a9431d420d834a0832362c6a30d891b2635186c88d971a8c36541d5834607520e9c1a303a5100e1b08402830305dc0c041c1834207020dfc1a1037d06ee0d081ba837b06840de41d1834607421c2c35d07090e2e1ae838a8b8b1a9c2e246b58d421ad2359c6a10d651ac635086b0874f0d7c1d3425d834e0972237c36308dd06e60d081b88d731a8435c438786ba0e1a1c1c35d07053dee03a8f7aa02f01d480b4fbb86823eea7c6c35d1f193d1e2858f469b3b017c0328d9ca0a710641c3505185e60bb4154504f804e15540ea422988ca12e2111c22305ca08a2826c3cb1f0104fe069813ea09701b47c050498b463e02157c3d506be129c157502b8af640aa79dc33f1e751cde03587aa8e571cdc395503187fe109a814c29905fd1e062d087809ef7068c1528f7aa0331b9c3a6501583460a742d481d28f57068c3d54ac18b4e2b02809c4771ec31e1c3b8c7bf0ee1) (ReplayFast.packedGroup 6 0x7b40b48c5ea2ab2d7401f8c12910f221c02680411671221e5a2803f1805021e443808722aa2ce48af81fd03aa167c6065155810e221c8af81ef03e207542cf8b54a29f03dc0724087910e021c5ba81f103b22e348278b78912f05ec8aa408789ce13e4433804108520b9c17c8225110e453c8a88041010e300c2068ab7045e225c5fe4087808207c40ec8087081a31d48278c20810f021c4b7514f982607c40ec914ea2d303b45df488790ce00fc4438b5d03c607f48a7cc3919ae413e2cf81d4910f139c27c817b02f23e542148867007e0b9c17c8225110e2cac0f18b7903aa167c0fe8b8c910f05ec10b8887081a2adc44b80ed22cd225e55b84ef05de07542d486cd15a617d45654887968a078c61081d50b3e07f463a486785ce0be41129145112e0b9c17c822502f20bbc0bd914f22a2224c4338241047a068c013835d110e459407b87e0910f45441ae8b91181e31e420487e1195e03d40f78b5890cf45440bc817b110e219c672822f186a068c8274867910e05ec076817902f6459c0d1802706ba219a8a8d16922a22e428a7c89705ce0be411284f902f20bbc273817b08520d7401381a3047a454c8b3888722d2453c5c851698426085c6075167a2ce08c41168c38a2cf13e427784e709ea2e941178bbea2a705ec076514f96f22db45ba822d042a221a8a2c17902f6451244bd14f05ce0be4112817902f6225c10a821716ea45160de81a10a9a009a44bc2e705f208948a9914f228a139c27c8429112e3d6444980f722c922561958348912705e40bd8893112a009a8b2d1650816101c5c05165970e1034636516381e63d6244bc2f902f20bbc0bd823b110e219c013889710ca458c449486791322254433916381b22eb42068b6ca28b0b9c17c822522a605e40bd8f95228a45868ae83e322bf457c0ec81ef1679457e5fe81e3167145768ae81f103ca2ff28aecc0d03b230c28a2c2e705f208940bd817906ba009c2a7915309f2139c1c38427228a07c40ec8611186145160bd81791f2a2ff48ab817b02f20d740138f9505de45145d1822d110d456e07a8f58a2af03dc7ac514f85ce0be4112915302f205ec61a914f004e06848ab514f85ce0be41129153186a453c8abc1d9181d455607a80e4a2a713e40bc84e702f6068c013835d0a9a10a48a98b9122aa06f4607515586ba31e41098895081232bc0f8861119a5454e27384f906ba10a48a98215112a45548ab915983e22e328abc4e709f20d742148215112a45545c084070c222e1a8aac35d081a102c636835d0c2632128a9c54d06ba454c10b8895081a06f46015153837a2dd2443c17902f6221c4428026a2a308545ba514f8a9a06f23a0c50706361d020ddc277037545362e985dd0ac1452e2bd8579091d452635391478b8613ea8a2c1a5034608ea1bbc44b06ee0fda8a1c44b0bc2142c23284c706e644cc2478f251f6d45062ed85d10ac144fe32586510ac144f685b8fa70a4144ee2a985470cb944e61fb83ef0b3a3dca89bc5e1085144d60c09059084944ce2d8913187360fb2897c57f20b20e24896c0c1030144ae27884eb097944a60c28ec98e2a1482754c4c9223135467548d5107623b22893c5bf0805449619086b4a203143c880512382460a12121cd151c5a07ac6ff423f84860bb411f51219ebe173288fc5e10841447622e84dca2371b5488bc601222d442e33f910aa23304942485051a0a208f234bc2c30d2d445e1a186caa22b16040de51138b52074a888c46d0215443e18a8f64a21b138425e510b82960aaa884c3370d7d09ae18481ab058a09aa883c57d03791cd634e866d04a21cd435e4f7f81a23dfa882c57d0375440e2c0857d0d7144061908f64a1ff07247f850fd8bbe43ee2ea8560a1f30cb486d50f7865a1af2323c30b0c8e3d123e3c45d0cd611ec3e386bca1bf0c7c86f50f3816a43ca87ac20106860902879c0ab004d43c62758426a1df15ec1c450ed89e2109a875c12b09251c663988718a1bf140486f50e98afe0e1a873c5a503a543963008343047a438e0388240a1c33cb435f50df8db2433a86ecf351e89436e33586bca1b3087c86bc57d037d43560918282a1a7119425d46978c8a1a5a868c071004d433e2f18f64a19b1db428e50cb8bca432605e8224a18f0cdc35e90c58e360612861c5a7074143062fa86bea17f0bcc11050bd8c823d1285dcf511e891d8e3b187cea1730cec12046738ce61af285bc3310cda1af23bcc7790f9d42d62d3904aa16716040dd50b1880613ea857c1370cc60aaa856c577037542ae03b8f82a0530cfc8148244a15315dc853c03f03791ed632e865704a61ed2852c5150d91428e0399048a14315dc6b6505f88ea417a84fc58307b21e326edc0711bb5427602281bca127160c84944a989523dca78ec0491e39426e2c1804d20ad42660ea8f3b03ad3e8603a8fa0a12f01242c0827d037d3eae26783f69e3f011c1c24f178b0601341c54e9781363eaa372c6e51d2e3c5c3078f1ea12b15642a4865ca12701341c4509181e23f6a847c57507b61e3282cc04b20b11e36023878ca11303dc07350858286126c7b94f1d8aee3c3613a81be9dbb01dc7c343cf8b3a0f3a730c12b050538d61fe85c49b2f094c1554d6d87be16d2676c59d07923ffa372cf1d210a35b46768e971e2e38d476e8d97008a1b9271ac3ab210a))) (q (q (ReplayFast.packedGroup 6 0x12a45b0805900ae01546128bed202e2d960fc8c4a96c300ac03f4ab79826317c78e8be289532e345aa8cab192212a41da84f902f205dc273817b03de30347ca842307e2297a254c17902f610245b08c74805303dc6d08b5516ca03dc4488da119562d540bd817906be2adc0d18027005216ac63a83bb03de30340248bdb09522fd47be828b093112a62d584a919813df602a810300fe1bdc38790848153015403f86f90dfe02a26d0c0871f0e0f4c30a8ccc99db2e640434c3d829605c25ccc61516d12ade5cc8ab7010e2f2e2b8908d16a12e660438ab70ae2078c8468c2c96e318245ca4ad5985230845fe840904262b1a55bc0f715a9224655b80f716522d5454582f905de2dc4448824103c6375c6184b71879a330255bc0f716522a2c17c82ef19222adc5b84b8b83f2315a5b8c0f716522d545458cd7171a05ec5b28c750762221c8a78bb896cb05e40bd8b619f2a2b3256acad516a92ca630b8086959f00ac0188b80956f455c1204a8b8c1a021a017c02f00562dd238fcb49075e2d1207bc0f702f205ec38f8a8b1f2a2adc1de83bf18d92ade5a683b916892a2e0fe87a28e3f07f438f808691230be4177817b01da3df414440f783fa03da433c5590bd91c7e30c8b6881ef03dc5a881e5167a16ac7c084cf1ee503de38f8b5d10ce2d4459585ad010e2d244438b2f11221864173817705de03dc29a819702da0d4a448cb4916ba2d1459584f909ce2d3421183f1081210b458c4887812610dc6d0471f8e3e021a433c17902f63e543d1c1f116711c7e3058b688e0316f47e646fd8366087a374c17902f615747f745bb8af60f6420b8386886705e40bd902c86e310244b74087810e0dc41f5cb59079f05ac6624371810e0b9c17c822510ce004c00a8371078b07f4669437183de303c2bb84f905f20bbc0f181f9186a316c2cf81d5079e15842e28ddb207905ce2bb859d21163312043c86705ce0be41128087078a05cc1b884e7008213e421483eb042e10cc2068ace88670104638437182e60f145a841b18126029a0b9c2e705f208944338087078a0fac27c84e702d605cc2138b4d042e102c5674173878a0b9c17c822510ce021c0b58b2907d6085c01484f902e6139c21c81b106ca0d542b4840d0852224429a915715a22cbc28f8093027e1e1405383ab0dfa1c04824874716920dc43d186e108c213742dd84330dd106c617382f9044a219c04383c502d60fac0148887168a066402583d9166606c41ec904916920d5c3d19157165e024c38f47a382f6017c8448b2e8ad707c43088b54836315ac0d482170362457c0f882670b4a2d547ff8b608e3f2ccc38f86e10206056459a43eb9656010401f803d22a22dd40f88b8d0b321e8c5c583eb1ffd1e8e5b88b7517020b9c27382f509ea2e64143849722d50f161e280870f1e07f45c68599171a219c009801505ce0be411282ef03c607bc0fc8b7916ea1e8c0ea85770ab240f23c7c17b01da08e40f18b78878b021c43382e705f208943c78a8b078a2adc0fe8bb922a608e456ac1e318612ade0fe8ab718ea0134566c1ef18192ade1d8813e878b0f140fe8c90878b13e427385a31f020eac1e283cd08522adc8ab8217175a103422a896e956f04fc6384a8b8f1e2b5455b84f909ce109c3c7821700fa021c43382e705f208944b78101159a034410b8a8b00fa05ec3138bcb158e2d941fb853715a203b48948601066e2b4a5e5c3ab077e428c6484b65809a05ec076823922b92ade27c84e7084e1e3c10b807d010e0b9c17c8225071a2b54545896f0202034456683b5158e189c1fa853715a244a41998337156e18045694ad588162b360fe8caa8f1f07bc3c7808715aa085c43382e705f2089427c817909ce13d40bd8f95009215dc21481f916ca06ec24b81e318422f2c61e840d08ea2b325b2c1e318391e3e0fc878e95ab183c60c478f810e166410b886705ce0be411281d515aa17ec3c7413f881a04fa56acddb00fa184417382f9044a13e427384270202343c205896e8f1f376c2cc801502f205ec7ca85771f9a0f3c5d48c47081a04fc314c3ab0b690f3e17a84f50f5633b2043c8670026005417382f9044a13e427782ef09ce0bd427a878f010e08f456a81ef03fa07e43d183cf1826335c3148c5e8f470bd427a8b75171a2df4314c5770b3e1eac8aa43cf89ce13e443384ef09ea1e3c17c82ef010e08f456a81ef03fa07e45b28429048200a4009801505ce089410b86290f4645b42069165079e31a28b6c217159f05dc50547a398ea10344b780f70c4118a63148c750ad2382420683b10e931e8c3a4836c8c53163c1ab82170b72167c5678bff188e15dc2b48e09081a15843ce88910c521b8a567c59f05ea13d480b87ab159e15dc8aac56119db06ec31d4acf89de0e3427a84c318062f9c60b840d093e2b3a5b2c013002a0bd427a804d16ea30345ff859f0aea1eac2b0863b1ffe33b41d583db180a36dc6874ad585f20bbc043823d09ce13bc27c84f50f1e219c009801505ce089417a915522da2cac10b916f06ca221c0f881ed16aa2d042cf8575202e1eac2b08b3516ca18ec7ff8ced07b60f7c5a484bb169a127c2168ad4a2df45b4595821705ce0be411284f902ee139c2148b45081a282a8b6c2f905de021c12080f302f60be4177808701ce09028b5c47504ce2afa8aacb5d22aa) (ReplayFast.packedGroup 6 0x15f401f81bf18ae009c7d7827519b6125c5ed847511710226594802f805e02240538086805f00a401781a30f3603dc1b880a903770ecc1dc8c6881530dc407b802f011216940ea822b015217bc01481a30f36070c0dd8c690dee162402f8093085e411a0ddc17b02f200bc0d181bb004e02a427c84e700521e6c21184090ffe023448041bb86e203dc043802f0052068c3cd80890c12376c054803f0376102479187470ed211140f88ba3085e30121b8c02f0052068c04485a502f205ec1af802701163e020ddc03f0a7903de0438029011218240b58cc08153022404380a90c122e32054c02f0112376c5b6802903461e6c5c0817902f60ee4054803f004e0d7c5c2842f120a023440240a983e22dd2044c78f005200bc0d1817902f6022465580a906be009c01f80f383e2343a054c78f011232ac6598029005e068c3cd8c6d170e05ec64483af110e03cc5da4089805200bc17c82ef02f6022401f84330e950226014802f0f1e02a427c84e703461e6c211808705f20b9c10f80f7037616ac3aa853d06e202247c041bb89f2139c21181bb159614f420487548a7b31d40f88c02837706ec29e840906e2022456383ad0772324229ecc69085a31f207bc17902f6009c449854d0ab617b444c8625087a1b6444f40a9841e03dc05486f881ef00fc8a240a983461e6c07b80a907722e341098c0c8153068c27784f50a7a02a42d58755042630340fd8bff05361eac7b98f8107aa12f229ec79b01ee14f43aad15916e914f61098409181a304c3aa853c8f1f00a401782f905de05ec2cf874b83aa0904079c0f301cd1be65c382131a1d03de3a58b80800f1024003402f805e3d6401780f3005102a627c84ef09ce13d45c28213180d00be05480870f1e0bbc17c823b02ee20ac01780a900521e6c07b83ab22ba13e427784e709ea3e1c37c479b82f205ec1ae8041004d03de07b82f9005e0b9c054821f005213e427784e709ea108c8ae879b07ae1be637c8c248f37457427c84ef09ce13d47c38ad50df3076460340f7815203da017c0a9005e03de5bc81d916e900be17782f901ee08ec27c86f905ce02a410f802f0052021c273879b0f7e108c4598409115e22d41098ac701120dc245acbfd1b3a2e8c2cb842f012608b482348af82f205ec0138893115e242a3dfc2ef05f208ec3cd817902f60104013878f0f7d22be109842f17451efe8b088ae8f3705e40bd83ad11660104013879b0c12459c44288b504261efa459cc03175a3084109842f045a2ae2448c3ad18e91e6e17382f507560ecc8778c0d1982120c242821319b62f6c143826711111be607b86f88e97084c60146f985f202a404384f909ce0d74211802f05de08ec37c874b0f1f459c304915c815300bc014808709f20be40bc82ef09ce05ec0d08f95007e108c01380a901ee08ec37c874b22ce18243c78c31174a30841d9842f00be3dc23c7c22d03ca2ee23a5c8b3116e10242178bac8df32de45b684a9885e08b445b40f7a2c600a2054c35f00522e1463484090ffe03cc1af8c2505f20bbc11d8bb1045a22ca02bc1a1007e009a017cc29005205e427384f502f600bc02b81e503b207846558d0f189e06847ca803f1e3a3ebc0138c6d17aa32dc24b8475117208b40798bb4814f182c65e405785f20bbc079823a805f3d646148b8700520be40bc82e705de05ec11d8bb5045a1f943f18027007e087c687821312cd00a644880f7005212a401780870c2a32f2017c78f005e015c07b8891005212a404380a70df21d2c2048b85015206ea3a5cc69085a182463e46f98f1e00bc053889101ee00a4254808709f205e427784e709ea05ec7ca86090e9610b40f78c12837706ec5c2402f82f205ec0178f95159d029e3c78029014e2e141da8891010e03dc25486f90b1e2dc237cc05919dd029e07b8891005212a402b8409014e1e3c63483b5010e182437c40a78f1e224407b80290952021c17c817905ce05ec7ca821f02f605e47ca84f909de139c27a874b0c2a05ec0bc8f95076a029c1098c18814f05ec0bc8f9515920f7c0f78c08800f0eb401a84451ee21d9c00386ff014d015e02b878f805203dc4488ced0951015e01484f902f213bc27384f502f6015c1da83bb18d23e543a5c1ef180d015e448808701ee00a4254817902f6015c5c2805903de2dd47ca8acf1702182470381bb885a2e52054c42f0f1e2db202bc1ef0056224407b8029095213e427784e709ea015c603805903f21d2c5b0405780ae224407b8029095206ec01581e303f23094625901701522fb20ddc02b00b21d2c0dd46f798fa1bdc5d641bb9122015c07b80290952021c0fc81ba8def376c61041bb80b205ec0bc8f95005606ec37b8ab717a63f541ca879b18412f4e216842f0c1213e417c84ef05de139c27a817b047a45a255bc05902f605e47ca802b202e182437c8f71085a02a45fc46f99b6e31f237bc0590e8906ee02c817b02f23e540158c4703c630740dd90228a7b10b422241bb9ec61bfc1b681b10a7a2ea41ca8ddb085a317a02bc02b1122021c07b8029095215c4107821300ae1be437b86fb1ec63f043b481f916c218240bd81791f2a45140248ab7088a10b46258c6917a606ec82f8c9a956f31f455b8c5f20be06ec67a4b6189f213bc27384f5180e2ffc02c915f202e1eac5f3877f182d015e44880f70052)) (q (ReplayFast.packedGroup 6 0x1efc37c861701ee0eac36582c90d0e0e7425d874b1ada078c5bc8c29184a3dc461041d383a61c7e04388010f1e00cc014807502ae04e20e9c6151002021c3c7803303a6167c38f413983c604e20e9c8010f1e00a4006906f0ae206fc00e808700660bbc17a882905561d5417c82ef00e2074c3048240905306842b882f509ea09dc31d90fa8f1f01143c74801810e2e640f7861518311efe17c82ef202a438c3d5417382e632aa3c7c57d043a06f2043c16b0f1e05a4629880100d61efc035817702f600a40438fde9003078461647bf81f200a23c7c00d007600a21f5c233086e367c54a43cf88ea2baa0b9c891192100be0bc817b005d021e2f280c68107127c57640538106014c657817319a60f94662408387d607f4669808318f2021c0068053195e423c17c82e7044a07bc8378c0e8107021c028800d01060f3c0358b5903fa07bc0fc8cd3181e316c2bb8829037d0f3e61a83cf1055020e1e78b59077a0ec46698c95198a2004043801d001a020c61a81dd181d021e0438cd302e707f41f540fd85f20b9c0bb817b019203340228220810f021c0298caf02e63e2464a80fd1eb22ef421b861119c912a61d8839482e7014c657817316b23e2464a8029211e31e41d880fd137d05ce043805781f600ec0474053887205cc3c78b9100a60be4173822101f2015a0b9cb5900a607bc607408382f205ec0d18079004d015e27c817709ce05ec06680c7008e1082029c78f172210e427c817909ce05ec0228053186a015c7ca84211fbe020c077882a81071e3c5c8817b008a05e402b81a1004e0d7c64a8053186a0be41778bbd047612a202bc057110e2fda02bc7bf192a015c0298c3505f20bbc09b8173177a10bc11d80831f9105ce0338172910f014c61a80691055020e17c82ef01a210bc116807b0476020c57447bf80da05ce5ac80530f7d015e02b8b59076a0efc64a817319a520062bb908c80af015c1d5878f1722011417382f500da32541d983ad19a631e466285770e52403c0df83c582de0a0a02bc78f172201140d0817902f63e54400802680a705e40bd8053078a2d6403580571f2a20061af8c79075a32521e2c05302f205ec1da83bb192a31e403c8f9480a72004038806b00f20f142cf805321423312029cbbd16b2325463c803100a633943078cf0905300c478e827717be33a43a2905e878b0f145ac48018f1e2e4402281a102f205ec013835f192a20045de842f120a05ec0bc81a10f1e2e44022802709f20d7c21c8c95177a10bc2738f9508423f7c07c8b5903f2316c3d586e51052405c1f8482986be325427784f509862fdc24f891490031e3c5c8817b008a10e427384f902f23e5421080f11fbd1e3e052878f177a20a4400882b83c62d62414cc3500e200a2400c78f177a0294033808680af05e40bd80568f1f02943c78b59100210bc64a806d010d20064008c3501a20be40bb82ef047608b451148018f1e2d64052806b010d1e3e0688439014a05dc03e87bf0052040403c878f19291efe0f18c348f3709d4249479389ae13341d0478f885e250207bc0f7005201c40338033027e1d5630a871e8e97078c614842d18491c7e0f18c428df3078c61c46f79f7215ae798834881ef03dc30b81770dee065c29a81690ad600ca37bc0f70c2e03fc019816d0ad707f4660453d80f2375a1b8c7ab097903de1b884ef05f205dc1778029048203dc035901502021b3429e893509f213bc27384f5049625544de80d90bea2efa29ec985049626ca07bc2f906e20bbc12081690066040407b443382ee065a07bc1e322ce2e9461c80f718510dc61b8816d0c1618340bb84ef09ce14ec0cb8029010204021b8c0290c12019c0388033027f078c0fe8c30827307e460e40338052003417c82e700662cbc038813f02722e6409fc02900662cbc0388371167900ce0148033169201e459e813f06e307945aa413f80662d245e5802900662d2403c82f9001a0b9c09cc22520de457a07bc431130902a620b8224806703dc1188b5d00662ce42b58b2b1672084c17382f9043e03445a68101085e25c2019c0a901ee08c45ae802900ea2cd45a883571656024c068805102722d542c481611666040c019813f169a040421783b31002406209fc0f704622d745a8838d165610cc09f41398052003417c82e720de182411240f782720be406882ef01ee09045a88371086700a400682f905ce16ec11290070ad62ce21b8cb2b01ee0be406882ef048204e41c6813f968a18343088b5916aa1c7c09f4139805202a407b81c900ea2cd45a883571656024c0688051169a0404217895b1002269406e81390e0a1b9c0b08033166503de06880f7169a040405340f7805202a403a8b3516a20d5c595809300a205845998103006603dc373870501ba10dc5ae861316d103de0bb882881532d441c680d10052056403d40a7885e2612044c793130100be2a6854f004d00a6014802f007e02240fd81f102d22ffa017c089005e00a40fd80a7011e0f9c0b48c52814f00bc07f8028811300a4044879b014d022604481a103464572053c0a7151600ba053c089005e00a404380a722b6022466b82f905de09045dc82310112335c5c6802f00520be417388971bae07545dc8c91086610dc01f821f181a084c55c40a799ae31d417c817905de139c27a817b186208f4117915d03c2) (ReplayFast.packedGroup 6 0x5f46cf500f802e00340655007804600540634ffd866e060a7fdc31b0ca6141c35c4ff7866e06127f7c37f02663dd27f6cf11007e09fa7efc1e91a4d3f5e1cd83f49f97081c0588fce9f9315dc2b982849f8f17bc068823e9f53131c23283731ee906de0db82849f4f16a43444f9396921afa7bfc1a5034608f27bec20701cd3dc618c8b5d0262367a7aed109066e4312798c241047a01c47ed4f1184fe36740de4ea980ce3f6a746c6a71f8d39a6712807504752dd63528b749c4b090411d85a503ad386e2828f928c7f18fc371412d8a1a0c640964dd78c623d5432b47798ef212826dbc46d09f536861418d9d0c6718cc32b4d9f9b3a427413f4c07866e3cbc7968c069b3b09fc2c0828289b71d7c3b8840f09b611da5dfc253177d35b6140857d1749351628585e10d713476796889099eb011c7fb4cf18a0a1082677c5a70d091296337845d027a1292676c5a90d0933a61298ab8986b0cf461a45d38bf2174a672c4f309ca1242566c5e315991efe337845d0f7d337e033806b0475336e0a390fe99af0c5c13e821d0301334e19d86db06a533163698352996f07e40fe81e31c7932ce0f08d1c97eb065c5aac31717e92d066b481f11a31074e0e98b5503f62d02657c4f509de12ea655c3af1a8930c619b8c309937349c0f28d68992b094c15340938126087a648cb4303f62d5a644c657050131f633690c6985b30b46934aed8a122bb2237c46f09f5302619b8673027a302263cc33521b531d613782fe98d3391469381f31c0530c6100823b1eae03442f78c310309317e19d8c3498b72de462bc59f0479313e0da87069897439c88986c6988f01ac7134c43848208ec2d28c3980d6075a61ac6d706a530c638d9108959f177c5674b5d8a122d72616cd1903be35a2614c3071e89309633f86cc9843080418d85e30d7209dc1104c1d8cc622422e9c5d31c6930660958284982f137c88b4c138bca088a607cf3d1f611ade2f086b696932d243e84c0d893212fa08bc149073a12fa089c117000a044a604c71b0305301e44890af0305301627084f10851300e0d38ba297ff08041a186010df22de42d48f5697db0cb45f64bfda2123dfc0c24bf9881a39a25fbc4df21e12fd60918b8c97db1eec3e2880190022d225f3c067011d2e360628b8c97c713242328ffa97bf3cd43564bdb82f2095479c412d825a44b25eac44b1bf12f4e32b828297970a144598494977f0c647f64bbd862e0bcc137821e97730bcc17282f917092ed617982e505012ec608d8026975b095c31d4ba984ae2e961408283009206f25d1c255004d2e6683583f0972b0c5c79c8f4d04ae15825c8c50506e62ca42474b8d8a1a06025c5c78f050d2e1e31e8286969b19f45a64b79847a2de41204b859e9a389417f4b8180e60fca5bec0710f552de603881d696eb095c17f4227844e0a1a5b8c2ff1e9a08142b04b6d836a088a5b4c047071518de31b856096cb0fdc1f6806d1ee52d860d9822284db09b417f4b5d826206025acc6050ac12d3633b856096931bcc1a44b4589aa446259ec32b03092ce618e80c504492cd63018e34966708142e24b2f827a060a595c37309aa2baa594c4f108412bb618b8131018a0602575c12b0929089e179822695ab09bc1134acf862e06d4566c20104412b2e2fd85ff0ac12b26286913495830eb47b848998d3a3ea2414c50b113105ce2bf8828827304e40b94ab98682442a55bc4651d512a56285913695170c6486a469f876a36da317c69f0c5d118e1ad846287f70d641fd4673866219ca314c06d0c5112ae01c905e854b12ac152490b8aee06fa480c35f15811dfe031877e917310dc2c782311ff922d6788868d0d223a32254c57f095122ce0269006915f143c892489f87c6416a3d6c0790f592266350841708223f2c7b24897866e3cbc79688910306198c09b84bc825f04bc0c0489384624422448c3370d79221e28a83410d9120ae27f844f0a7520a61c1850d225d20067978f2d03060a4435e47bf9eba060a3d1c5210eab3e9c35e474b9f6a148a38fc23d0482025c8684707862e42fc1404705860e42f237fc5e504491bee2f586b68df30d0c30086c68837104c20d84fa8c530f4402b421b8afa086c0de44a98096386a13ac06b0b52426a041c17902f6020a0ddc00d1f0106c66468c71075a329a09fc155097904e60dd8c89075e31b2049c5e50191021e00e8fd681070684022802680ff19fc261403380a600ae09c8033027e01fc3c7802900f204e4019807f0f1e00a40e9813f00e201d417c84ef05de13d40fe8c9117ea2ee4043802b0f7e090466b84c319be08c40414087992210dc2178cd70c1a32aa03fc1fd159900ce09c808700662d543c787a2805716f409c82f509ea04fc2d281d31f4207f40f78c9117722fd4606835700b215f43c78029171a0074006802b01263f340df81bd04ea09dc1078bdb0c76040c80a822b01ba1c1438386ff0dce1d3c37d81b10a8612a403f840518ea0eac7c641d383fa2e2a09cc60910021e3c04380330df204e40fc8c5e8273021c400878f00661be4014813900f22d940e9862900e21d2c21b871e8c53166c2b886288e9707e45d4471f8b1e021c400878f00661be438f802b00520144677471f83f22df237cc1d30b361c7c2b888010f1e00a400681bf00a2021c01984ef05de13d43048fe30c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x48969128c54a467323c1d78c72a463160432b522f82d6330a916cc4d00ca307a915c69118a948a62d08606a44f1a9c35281a106ba160c2b052258d22332a911cc9318ee0ec45ab5221a126112478b4d79842a35e28c5c06b2315487e2bf8f3680030eb42038569072a00041b647b98a0a1ee424b520b865a482a90ec4510bca188a90dc76d0a41486615e908aa42f09dc8235213a4263b6290ac2f505de0a9a634cc6903ce076c68c5211a4223b62909cd6107623aea908cebb075a3bc2907c0bb08493f4e2cb8fd28e93103401a87491c111c8639081c696932d2487b4e3f8a26434a274c4e90a7537fe6ff8d151a62076c6914dff9c7e07cc0f38dfe9c7f383c0ee8e3ea41b03e42124f3789fa131479b520b860e14843d187870f223cd43798c290d1e0d22904c25305963982903c3031c6948162f086cf0d61480e18a86db0d6d48063358eeea3ff0d0c36351fd8356343a8fdc59d074138d62928fb52225175e2eb8e34a3f30cdc86d51f78606442a5a2c50916892cd61048b34a1830cd48604f7f85f200cc2e382e704491c7e7bf871e8e6b0cc439a4e07875a381a627c573189d43868708520a3eb34ec1dc8d588c67144431951f38502416413f4e579cae368c1178db4a3e3292c89e8a82a3df0c347a251ed84a605840ac828323d70b8415550738b9a282271cc11b20e534a6426864110b932ce6598e3903c634a2659c1f9196533c62428cf0a3d3120c14151e78b9a25b28d0d1a1129d479611181b50b69478e00b800d018d47862d58560a3bf124c2488655008e0e1a5b4c3371131107e20f8b68a3bb3dec25c420b84161712695cd29075e34aa73ac1fd03f239b673683b11ce9089e1138384a3b7470c8e2cd3b238a35621d3c547074d433686687ce8eab1d5429150e1a1c21e128ecc24d12f1475e17582e10501471e0d091c6a3ab143c35c51d38fbe091c3f151d1865a22628e7c2f304a62de25aec31916b942fe06481b3217e408a830c46920c14736234814ea33b095c8ce51cb877a3a9a8e4c5e31ff5324664881f903fa31628e1d1c31d620ec476851c7834a08828e2c3af1a8d470e1db83bd1d3d470684984248f4f15fc3d3507388da41ca8dfc337225146f60a58c94a37746ec0fc81fb1ab146ee69681fd1d0d46e68ca8620a36f15cc2bb8280a36b15d41c451b39bc23a3c1498e3aa36325e44c682491379089e0268226948f19b452351af86a21b7a8d6c31b227e1ae2690c46f1b4132de65b8d2103ca07ec68d4d21996e34840f08d2e88df095423748678a96219a237c2f704ae11ba8d5d1ab1a3e076468851ab83de078c6fd51a98a1a10828d3c1770dbe1a2c28784faa34b04dc8c440b7816e009a830c25520c1468e2be90a6a0e7095483951a192fa2cbc4c3519f929a09344aa519d8c9a3f728cdc2eb1fb92dc618b8b7088ef1dc423b519988d619d425e4bf997f23a028cbcec71dce0edc6a751958af60e0a5b4c57b16d136860b0816d1b41464e17582e1050d2ec601e8bb0809f049c027519181fa00a28c7c305060e28528c6c06d231700fc04751899d92060a139c03f17cd09b6139826ca30f461c8c481df03ee347a8c4cd1103d637ea8c3ce211ab2077472951858afe195a113c317008e012c1135183a2de25528c0c2f305ca0a1a8bfc317036a15cc110870705e6057c143517b84aa45ea8bec57d050945ee08d810aa2f301bc0388c94a2ef05b42485165965e267a4b3c96722c92e8e7a68ba305fd45968b2897e9caf08c41168e56a2eb154c2a38656991306840d38c88a2471e9c891517380de019c0b85171929e092c4aa4c898abe153c6444f3f8e0a0c1c79f516f929a09244a7516d86561c562918715030945ae199912895130af45444a85849609345425169865644a28b3c2830c622f4e6ce8bd292cf092c126896692ef0c1418389768d1315742aa8688a2cb091c4b64bfd9e5a3cbc100833f17f904d600c800d026944162ae854d0cb9198645991050cc21092871c4e721c600ca7a8cf510d592c8e7ed818095f3160432c4af795ee2c8c57c4af78c862bda55bc509156d027604e9024a2c7003c00680e6a2c306fc00c854b04b918de79e863709f5457e1668352a2bb18e412e4297865e0a5a8adc17513f9423684687ca971b0c745c647278e4e071a097c509063a02fc097509d867e427257bc64115ed42ce85991050d65456618386aca2af11ac27d47bd8b4e1ef259cc5e5167145562a987c08df70c7c37d5153863e0bfa8a8c1bf0445453e2bf87b4a28b3fcc2494b238c8a2c8a31ac6350cb144de33f900a95df44dc57982bd15dd44de16182b915f544d612d82a884d30944134512f867e3d5a7c9c32d1f2544b67978f2d17f944961819112a23300ec0645113865a442e1618348a1f7178435850078e723cb486d4a9586ba0d848038a94a1cf18c434250e38b8e443a612c341184943562ce8560a1a3072411d50c584b20bfa857c045121542867988f4aa13b3cbc7968c0705e62ff284dc577044542363978268a1170c9c1a44bfd866e2ff2597c32f165d42262a38658a10b07dc74a4719809a410214bc13d052e1c640c1506b8ae6196282fc33b06a5416e1128221208f0114843502d8f6e40b481ec1f103de34ba816c1ed0f6d408e022804304fd2c9e336866f164d2d663018b58a0330a0c0248280a02b) (ReplayFast.packedGroup 6 0x30ca395cbd907ca332c6618c410e6e1caa5eccbef02da0f946618bef17b231060fe8b5297df0f945f7922b19852fbe1f283e782d6324207dc567055218643098c5d192231843a481e507ce2dfc60f80fb23152f667d7868d19911dfe5b581eb188916ee0248f0c87d7338c3468cfe87cb16ec1f283eb0aee0aa45f788e918e633243bf8bd91e3a1a3c62a477f89561d0c7e0877f17e6078c0fc8c2f202e31525f7c5bb07ca13cc1f5838d0d4a13b43518bef0f32078c6174bef8c36340256ec63f0e8523a635286a1212e339432b45bb87d6186c77b859f0b17078c62243eb8c2e492c2bb838d0d4e0bec35284ed05e213cc01f83e9215218441cf8273011e01a48c58245010e166c1f5439f85f60ba456e42a98756162c2dd82a91f1a0e7c3cd861b11d11e6e3cd83b5076231ba3cdcb4f075a2d1a1cfc58b07560aa47c6839f0b762d2c9278c6a855316ec2c5839f07560aa4849879b0dff13dc27284230f1e1082154c2a90b760124095890a855316ec2bb83ab05d2139435086a305ee13cc2da85990dfe1e3c8578bef211e188c1548493050614dc8d742a98b760eac2bb85b50b32166c2cf858b073e13b417882f709e609dc24182a90972310464f923d189931065a983b519512fbe2dd86ff0f1e162c1cf84f709ca10843cdc61b24751bfe27b84e50dfe22cc211861708511bfe17d82e90dfd16ee2dd858b073e0eac17482f72446324c38c9093247e120c24286288b77162c1cf83ab05d20bdc2dd8719212604ac5f783b70f36323a5f7c12b0b760ba417b8b530f37120c314c16d050516ee9208b4b075e2d1a2c5c39f007e162c2dd890b0e3218a4649879b24652b7607d82248f3701ac613816f03d23132314c5bb0e3200fc485858b00d60e7c3148c7702d648ca314c3af0c5116ee178858b00ce01a4035801d073e1a9c17d86a505ee068404085bb1766309c5f7879b192615dc2b0823b0b3608b41588c9f052625f23cdc58b073e01ac61381e9189a05bc3cd45bb8b1601ac2dd83af18820acc0f482e905ee30bc611816515b9310617482f70f3605bc0b28c4915bb4014141479b873e0eac27284f3246631548498faf0f3516ee2c582f100ce13b4034806b073e0bec279823b0b7618a42cd859907d7130c0b482f105ee0ac41f58be903c22faa1f5c3eb174e07845d543eb87d6307c6208c3b093e0a441188adc87d70fac0f08c608c5305a461981e118b116ee2c5801d0d4e1a940d085610aee48ba2c5c03f073e16ec2a681bf0756023c1ae855501fe0eac17482f7074648d42c58fff192631dc1d68cac8b770eac01f808f05f613dc17482f70c52320467b85bb213e1c6267bc03f07560e7c27b82fb011e18a4640816b0745320602b80f5014518a601f83ab011e0bdc27981a1004e33dc07f85bb875600fc047839f05f60ba464083a398e6323c1d68ca8873f0eac2dd83a3007e01b48c6835f05f613dc0d0839f0c5203d40518027247238e4829523985f60ba40dc81bf0afa089267bc15b02ca042a1cfc3ab073e16ec1d18cf7249205ac91c5249875616ec1d1918d05f60ba4640509fa00a162a67bd18d24ce0bec1748c77190322cc8658f8c8b770e7c93385bb18ee2cde93381a10b06478493445bb873e0efc59b88b3244e3204348868d2492495465c85bb19913206276835f0342139435384f705fa160c3de88b3199616ec65d4b378d4a1a8c6398adf24b6320a56fc6910d1a312492a8c808e1333e43468cf68a8b31ec30c8c86874706841cf8b470b0613b41af84e50d4e13dc17e87bd16ce499c5ab83ab21262d4c241868d16c50e7e1af86a705f613dc35282fd09da0bc427286a305ee06841aa83a30ace0ef42a291e10f7a15842c385a3213e014403b807300da0e7c59b82b1048a2cc459f8b6716be0a4c119819b15ba2b6c56f81c70be219c4384509f87460ef40d0854523c20eac1dc909f24db079459f509f83420d7c8f082fb09ee0bdc279803f231a06f4395815b02ca042c01390f3014603d40f28c2a8e570794617458b82ca0f122a2c3a3077a0eac2c0857d0a8e159c1aa828920fa014403b807900da2cdc59f8b5316b62d8c598858b213e2d7c2dc82330a8a49745b34545833618ac14985450e56071a935c35f05f613dc17481a10c52028c11280271c7206e21d1d267074648bc5ab4bb185f613dc17b84f301ea03ec05180271762042c0ad8cc2a4cf06842bb90d487470eec1d58cad19860e8c933849924d3078c6195267a4ba0bc417b8f79056149963098ca4a4c73f3431051e18d4e1a941af91e0a4c3184c5b542398b4a1a9c351842f0c0e08e459851e9a12612148f4525f8d4a1a8c2d48682a4bb1a94351925a99df1a943518ceea4b7169c2538682a4b31a3465d5257993a1a3464f45bb809a0bec17485baa4ab1a94350827715f1494e1a8868aa13f1a9c17d82f10d46168c851823b0c0d16ee84f85bb0449494629c8ca8a49f0eec645924d8c363292925c61b16d5435635386a506be4352921c5830d4a1a8492152498d421a349158c63090645d2923d1e921254916206836ca487120c32b5241876e0ef4635523f99860edc5a9523d85f60bc411e86a3184e3264147822f15ba19ac56f523b994a23a664383b116d52396474866b11c948e663983b9195148de25d8686a46b48d41d983b918d548d664583af18dd)) (q (ReplayFast.packedGroup 6 0xc6568007197207f40fd81e5169e3144615873724b1001e0fe81fb169e3ebc628400381f600042a285770002014407d82a90d4e0bec35282f109ca13cc0d08cb1000632d42c785b9000e15842cd859f197630ac02c8b89047a08bc0f181e1169e31441c88faf1e3a2edc65c8bd7092e10dc1e74059833615a41ab85f30e863f0437186671fa5001e00a906f000203ec6588003196a16e42c780510ad20d5c15482fb05d2139435084f3044a001c6288f1d242e2f5c24b8cb908ea12ac48f87d315b9001e00e82fb05e207e40f08b4f18560e44120904e8007000407d860f197d000602882a9000e000c304860f00b2101c0008bc71bb6162c6228b6b03c205a463340598c1e33ca001c0510006101c204805919aa1e3c5c74059800e0144001840900b21e3c3058b9e80b30144001840702ce07ec0f28c5d186e1cdc7d786e50d1a33aa001c00701f61bfc154805900061e3c5c78239072a2dba001c059000e014407d838d05520f9466a8b8f00022eec6ed8c3303c607845ab8c5901de2b7c13940018ad2017c21784451c0e1d9c3b280030f3e3d8c7e08703000203742a082470b9d0f96003805905520e541f2842f1f8a1dfa1f2c2a503fa07ec5988bab0e6e3ebc5e2868d17850e5607d838d1bb60e5402281e503fa07ec59f8c1f00ce03bc592439583ca2dea11cc38d0729016602c80510726029400380fb0dfe0aa431383e503fa3c8c0fd81e50e8e1da422284470a361a2c1f58ddb0b4a08e45d58c39007e0b2491c43eb86a2307a1f2c0a505f60ba411286a50d4633545dd85690be6085c6ed874315a630cc7e08fd3093619ac3c08ce080b3001c30580fb0dfe15f40038059188a078c62281e516ae0aa40f281e118b23ebc2dd8cdd07d62f742b68ce08727017c2178ac0854b2eec0f28ba680b31a946ed8701121a10bc5e3400780a203ec37f86a70d420684152805919ce1e3c2be85ed172e083c2048007085e2f041c98b5f07ca33640fd81e518c230ec7d787370e110f9630a8cfa87270e3435284ed09e607f40fc81e319b2318461d90170b3e2df42618bfb21fa33e424f890e80b30a9402882a90ad2101c1c98b5f00b200c43a2836c8727014420385c7054a03ec37f83930c410e562178b9916310e4e15486a705f61a9417481a10aee42a42c9842f178208941c8c06701de3f6a152c0fb0dfe01441c68391085a0aa435386a509ca1a8427981a107261e3c2be85ed041e0f941ca90fd120a24341f8840903f62dfc2dd8faf092e0a945cd847512250e56028842d0f1e03ec37f86a70d4215f42f6820f07ca0e5420481fb03fa07945bf8b2d16f63ebc2d48b9b0d1a2e721cac42d01f61bfc2be838d05522c641f683f1007e0e540df43e5800e2e3a1cac4f705fa0ba427684e50d420bdc26a8da0872703ec37f80510c420e46216858f05521a9c35286a3034215dc1c98561010e2464486840708120f941ca81d5045614fc1c8849b0cd6497c372453f880e00540df82a90d4a1a843a6874f1ec6387c2fb853f0b9233ac84b865720da0a922e4c6a1122e0aa42558641054a04ac489439585f60bc461b823d045e22da1c9c42d0b3e15dc15486a705f61a9417881a10b62164c203840907ca30dc11e822f15d101463958c7700a231ec30a8c8680a303ec637863f18fe10b431f8c7f0b1e03ec1c9872b18ee15dc63786ff05521a9c35281a10b26172420587a917061d4c04b839500a201645a380ef01cd18fe1c98ddb1846078c0f088e88b931cac63b857701f61bfc15486a70d4a06842c985c90b0e16642cf8c7f184616e480d45c98d4e1a943508561010e245c2e48c870c1e31fc2c785f7045608bc8278c228b272c64486863e87271cac63b80fb18de0aa45d7842f072622e43a7439380be1a9435183950726161c2c9849b0d06320a45cce1f117231fc3078c868e5707ec0fe81e518922d1c611806b0f561caa592c08f15bf05bc1f648e9989205a45a3477f80be10bc7de472b95be320a31fc5b10ac117ce01a92448a8b185465f43e58f1e18545cf42a5880e10245f0878f16e5059e0fe8b5a81f7059c152854501f61a4c62a40fb854a15142f9816707ca1a4c07d8c488be7151415281670d26319a2a2c3e502ce0f9e1f38cc2854b059c5ec83e505521a9417886a10d460bdc1528c771986316466e8ce10b02425c5ee8657007211c42a28cd50ad20dbc3a18fc10be630cc0f38fd316ae126c39545f38d42160435285f28a8b186467142a5854a159c2b28544854b0a9466485338b0223a2152c1670a66425c2c0858902ce2f6415486a50d4218fc6328c4917a200e432b847106de1d0c7e0877f054a497c5f5849b00c60e5a3bfc589071a0aa417886a305ee48b460f839703d6126c5a1872b8d0e056c153463f83fe07a431f816b167d18fe2c086a50d4205ac5b385f38cae132492f453383f6318a0b3cbd907ca1cac92a816719ba33f46408c3f03d605bc5b141678e562f640b385331a01059e395925507ca0aa43bf856d02ce2f722b6cc770ada320461980650b2e066c1ab84e50d421a8c279810d08ea12ac24b874301d63f045f78fd31faa168424d8cd90d0e0a2c0e385f50be618fc592477f99021dfc0fe816f167d320635286a3188316a414e86848eff1dfc299c53324a51dfe0e1816f0efd2fbe35286a30d061a1424d829d1fa6) (ReplayFast.packedGroup 6 0x32a400088b300a200c400380010e3209dc62a8f8d07ba0f6c5a981ff198500c600088b3000e00c42c185bb09ca13cc2498f1700a3106420b80508063000445982fb05d200c478b8419015100c6000871905d20bdc730400780021c6417482f702da001c1ec91e8800f00c40018007195900c60b680010e320ba417b83df0e52491a003c0030062001c65c4031a4860002003c16d0006314400092270e3222cc17482f70c7a0a0c24290931e2e001c65a85a10d2232ea003c5ad0bde2f52001c0010e320ba417b8007000600c48028485078900c60188001244e01642d485a700fa001a02cc031244a0162018c003000e00042c184e509e63ebc018400380023c5c2c180071f86000c06e88b281eb07940fd8c1e80b3001c000805907c60f846614059800e000c000871911663e34849805902560ba417b8283200a03762f28cc680b300048498f8d000e160c2798faf0b7605bc1cc40078002001c02c80dd166e00049138c930b3e059206ec1fd00b3000438c80dd04ee001c5a58b6324ce01645ab40dd800e00042c181a101ba2d2c93391e124da2d5a06ec0070002037459b81f91899001e1c684390002489c2c1835d0d4e1a94003859f1f9a03d41fa8001116610e46fc8f8c81eb000491380070b3e324407a8001000e489c2cf805f03fa338a07ac38d08721a9c000835d0d4a160c0038fcd244e167c001871911660ba435086a305ee2d6c2f286251f1a3c5c1fa84d10906121436f83510505017e29b9252800f0aa40009227000e017c07a859924d103d600181e3186e30ec3c7869f16f5017e17d82f1167e2d5c2cc823d16be10b411785b115d1001e0fe926c800700042e3835d0b06000c02f800716ae10e435386a503ca498c59f400780be000445985c705f60ba4112922701f6001c2d2816701ea324a0b3c007000222cc2e382fb05d208941c892270b4a017c0b3842f0549059e0009227000e16842d288b30b8e0bec174822501f60e4407c815505e20bec11d84ed05ee13cc26182b1134a059c053822d12b6273409e8be882cf2e9c5d082931789001e2e3805f000d03ee00088b30796463405e8f8c80bf000445985c705f60ba41128003244e161c02682a909da0bc435182f724ce16642cd859f01f60f8c44f9093017a023c139806920160ac40b3805f047310bc2168bc082cf2c745908afd18122aaa07dcb4b16be2cfc2dc842d045e40747ea407d89da0bc435182f709e6055415392368007171c00184390002489c03e92670b46188203ec00111660bec1748225244e0aa403e85990b3e16c47c680bd137e03ec216816583c6309a07dc1e3187501f60fe8cc280a30bec1748224806316ec2494003800200c4001871909ee0bf417484ed09ca1a8402883731a410146000803109aa3c5a018c2e90002424c241871905ee13dc2e384391f1a33c431440038002133c26490928003000401880790b56499c028807d000610e47bc8fab1ee500c6028800124ce07f49344001800200c464981fd00a100c6028800118d600c400182a901f6325c2b4840706da1d1c3d08167041e40cc0b28c9882cf0004635800301f6325c203805100620aa42b4836d0e8615dc1aa86a70d4a0684856906f002a15842cf8167184e32740f382771899014600184390dfe000415486a705f61a9417481a100a215dc9338c6b169642a407d8c97044a101c0b28c990b260e440ad41658c1e329207dc00124ce185465240518002014407d8b4a82b710c45d940fb8002324c07d81fb189903ee000816f191d03d60f28c2680a3068402880f501f62d6c2be91e124d903ee0b5853306be1a9c27b82fd09da13940d08cc7199215f434687bd199503d6028835f000610e437f82a90d4e0bec35282f10342335463b8b570f1e15f45c791e10ac2102461985a319b208f41178ae7011a260a028c051245e03d40b58c7281eb0bc417b80f5093203ec157815b02de0aaa07dc0f500da16ac7b980fb03f6315207dc4ed09e60a6c1b840f58006101c2e3835f08721bfc15486a70d4a068431085a30ac216040f28c2f187e139427983d502ca2f3424b87c880a301441af86a70d4a06845ab8b5f0b4615842c08b6300b31a345b3925d16a501462e385ef0006001e21c86208007000400180590b8e014407a80fb1926001c5ab40fba4ce2d2c1f490a90c220e7c02fc05f193103d60288003000203d407d8c9282cf161c2cc859b0b3e326464f8c270b7218ac0cd86e281f7000492640f580060144933807d1922078c07d8c3280a3014400181fd000203d4003926116bd03d69328c9880bf00fc2f782a905f60bc48c58be7184e2ecc12282331301014600180590b8e017c028803f00da0f448c680f5073e49ac1d381bc80a301440fe8b4681f713b427985ab093201e414d829d1f023dcc1e684bc80a3000c02f80590aca0aa43a480dd03fa2cb490b8b6300a21a346408b6681bb16b4648405f800207ec0f281fd189a309c5a587371f5e495a02cc00100b2325c30c8ca480b306841af926700b233542be91e11866078c5ab803f00da0f448c68bb1037d01660d0805123c215f47bc83d102cd01460f281fd167e001e1e880ff2319000e0008c8b24ce32b400180011916499c656835f0d4e13dc17e84ed09ca06842c087bd24aa32ec3488c50800732e43468cbb24ba32a2000c00101f6))) (q (q (ReplayFast.packedGroup 6 0x10666a184191a991bd643186f511310f161b0835d08720f148d486fa8dff03447ae46fb804a218c2f790e10deb0cdc41143c58bca171c21c83c5004a17bc37a85bb103a205437d87cb1e6a1ab418687e08df717bc88487dc8deb218c42e882710460c347a891088da31bbc35646c3866e438234bcf8b0d9118a631486971e361a3c74a46978d1a1a4c74d46299d323c843488f1888330ebc6b443e5814a04021cac8e50cda19bc4934393800208821b8c8f923a224ba154c00105f60ba4110417f862a3312076c899066e1f7206ec3b71a71032e28f807f8ec21e2a012c07f004a1b3c0c391010bc60c8435b850f002a008c065818102461062012c07f01ba16ec1548025049a1f8206ec07f01ba061c3ff40dd80fe03b428480dd0da103b6012807f0d8601fc07680dd804a10f4291878507ca18a479780dc81db0e5426f801d0046445c076854d0aba195c012807f06be0d740bf8371122e244c45b864106523b147718d990d2e36ec1c9852286e30dc403f4395872a1b4603f80250d8721e419589170a421a5e18387870f223cd4379870518521aac90c8349122618f446688df05662efa2c1c3430b050e5603f81770d460e5479e86c30c5310f401285230f0a3cbc1f2887f22da3ee406888bf21ea093445143e5887a148c3c38f3506ba0d8c183870518521aac31e83e510f621b4098849687cb148c3c886f30b9d0e5603f854d0aba142432b83718a12137c21e85230f221bcc3c486f10f0a3cbc01286a306e2247c43f832b030a3ee406888bf068618047d2858321ea198c17988a30d2e0c1446a889505662a2a1b8c43d0a461e4437987871e6a1e147978177060e1c146148371243221ec1f288e11f72061c79d87e486e31c142e6889a80ff009429087870f223cd4379807f10ba0c1c38286ab1852486442688350c7a20ec09592090c520c5c1b8884480ff01fc42985210f221bcc3c380250d9e0e54422884907f21b4416c82d706061ccc41a845d0e822132368c8230b9f0b1c44a43958b9e1bec54a407f804a01fc41d86d110ba1b3c1ca46d186ba0c1c90c873b1e6a1b4203fc51706be0d8c03f46d18e0a1aac614884d106a18f42648aea872b145c88b83948d7f10f4291407f829601fa333c30f059e30d2012c0250322199a001c1f10005199e01281871085156e37a8fb8841b190c1858f5f1e8903fe2f09100804b1fe433388150aaa007435f802503ae180407f823e804b0cf418a8c350dae438c0c48023002a480c06486a3059e156c2a68025002a157401181bf04ba0bfc10685e304451afe18a82cd1869199e33386a90dae15542a6801d002a157416782cd0fd606fc32c81d70c861a7e71b81d91cc9199e61a83130fad18fe16f87f88a1b05dc2868f3c8c530d741b18505092d17de00090568be70c7c2f186b28b930c7c8674419a20222bc2f191050b92049420c45cf88a20f1628583c48a5b04ac29645c98642143c00a8023019605840c045338a6639b469742a986c20d742f282a88b770d841ae850d08a202ec211459581762d722c9c1251719162e28385878db6178c88745838c0209022b6c9571129159628680bb0301149e19685268a8b0c840c045418592411229fc1bd050914ce69583b7077a399a296c35d06c6194c28384968a53203c0c388568a4f0c0c80391128957094415c866f052d11d670081e31a2d11162ca81c688330d741b184178a0e12421f5c6a102ee143c79e43e58c82190c46743dd9d5e10346c643db86720a9a1ecc43d22410f5619a90e0879f0cb43d143cd826e198c25f42df83121f5a154c50d018a10a202cc193031601640ca87f880b3016422982a90daa145429d84fd05be0f32154c2a910c50f362ae854d0cae34a478942a9865a0b1c15487d10de60d24183830510ba437c41342a9865a0d7c1b190f721b6198c1548852878b0d841ae911e873f436c35f88bb0bea24521cac24b105d0dc62e6882685bf140428a86d10a750abe48885cd114d016607d80588553144c25c42a583e20764729429b8a2612ea0d8c33b17c9067e28085130a7503fe00e802301cd03ee1d5854d0aaa0d7c0d8819f06be06c41ae8e9f002a007407d83ab011e0ee407f8ec68363005400e80fb0756023c1ae81b101fe0a6a14ec2131b210a6e14d8ea7075e3b9a14dc3b3075a3ac20d8c3ab0aaa15342da40fb86ba0d7c0d891c301f6186c90941b181f60a6c30d81b085370d741af921285270c3c61a41b186be0d748e240fb86be0d7407d8d3b1a8e0eb46a740fb86be0d7407d83b507763a7a07dc35f06ba3a9c1d88ec681bb180443f8fb9117d02a6484890510ea10bc2168f5c80a301441af836106c602a40b285370a4e14b41d68ca1194a13ea054c35f06ba037405480fb036103761af835d074610e406e40a986be0d841ae836301524844297852909f501461af836106ba0d8c028843905264844298852b074606c427d429386ba14dc293852d190e321479e4273877a32aa0cfc5b51da1067690d873c82df0b2c8de4167833a067c16f407d88aa01f20b2c5350a6e149c2968cbd197e3cf207dc539199903769288cd080a3037429c852f00a103761ae8eaf18de31b4054c52b0a623cf203ec35d06be02341f7405983261fea028c35d190a321c2948f3c8063194c9044007892243a4249400383da39fa000c0070006) (ReplayFast.packedGroup 6 0xbdc02f82e904fe03ec17d84f709ca13cc10f861504260d7c1b0889f092209942b98261157a2afc1b38c7284c30004130426589e6139424886a100020bdc174827f0d4a197c30d826704c309846008c1504ca2f22133cabd111243541d1426184c2098c1338bd086c3139427984ed09ee3e1417d82e90002087c07d821314160d7e30d842686bb07b40ec8c1e85bf017c1f342138002084c1af8c10842708541098b9282c7000417d82e9043e40ac198405f82c60b7c02f80fa85bf05a40fe800103e22cea02fc05f1985058e00a80fb00021a9c17d84f70d4a0ba427282df0346167c2b086151ffe15d4307861b044210841ae816306c20d8c02f8cc686c700041b1805f18150d8e10a8ac703de101c2068b4f1fd62e221b0c05f18e5058e27284f708420d846378c7b06c63fac0b1840b17050d8e3cd8f7918d50d8600a84e509ee108435286a7034615842b18c8106c232c465c8cbb0c5632d40008d0f03320d542dc858d0dc61e747048b8903de3fac5a74361875a0eec1b08b5b0f2e325a1b0c40702c6017c5a9416380020ba427281631fd60604505821506bf085c5bb435d85be03ec17d860f05e20904827806b00be000460581ef16a50b7e07d805f185e00040ec8c0a82cb166c34140fb99a205b40008c1b03da319a079c5470d0503b623284c5091d02de00a833f0402094c79d8bdb02f63dfc811802722f24342054c04d116641e48204059802a02b405b4051802a15f43804025802a020c0144023804600946c584071b110096205840d1d4d008e7748d9108123aca00ec2d50691005600a8529004a008c31f8051065a005429491a50152016400e8663030e01443368023002a14a431f9169100a03b403e87f08153016433180230c7e00542948051003a0cb48c481370cda02a403e883a8153005429485210f0a3cb41b8401d81e60074028866d11ba02a446340f38046007402880f301f6056c48280a91199056e860871b1f7103ee00e88b1015222a2079c023003a18fc028832d002a14a4079890511960c0c8709169086238d2079c0230c7e014400a8529015214843c28bfd049a222a054c0150a5218fc02883031c6a10fc42481871009008e011801d0c7e014419680150a5221d429087a30f0a198c0548f2d029621e421f90c110d601f4903886c80fb0b2c8414023803a014400a85290c7e008c43a887d0a4e482c07d886d10fe14b426c40238046016602880150a520f3c31f40238046005429480510c7e482c4928395065a14848b491890f0a034409b8f2d0a320e7c1f5833f0e55008e3358050803b18fc028832d002a14a434e835f06ba05942aa801d00fa13543d1852121c201643c28175231245a40118435086210dc0b084dd1d3a371c24e84731239008e028866b1229007600a8519100a008c00e80e7002a14a416f836106c6056c0cb850d234e03cc3948dae8aab059431f805106be0d7426783ef0aaa43dc3e7876d002a1d122aac35f0cc6055425f4165802a14a431f805106be10e422a85230f0a3cb487b866302ca133c25f83cd029602a20b2c80b0c7e43e402840a980a219b4437405980a219ac43e4051903a061c431401580b20054028405980b214dc34440518e6e014448440158aaa157402c84cd0d061cdc00a835f00a2059443a89070cd6431c48280a908623b82344c059099a005434447458a4214a231fc2df1086061c31f473789ae0162344c5150d111cae3c886f30f0a3cb400a8f770aaa157434182df1086218c120832d21ee0bcc1ca82ab05660d241828826879b3cbc7968f27079a43da394c01506be3b3c21b8efa82b700540ad4709a2d208c487047078a2a1b12344c6cb0d8a0d04344470386821b2a164c339059105fe19e817e8df70cec7ab46c38172087a306d0cd216d15363698fb285930b246cb4541985a07740fb8e5e85bf064416f43dd83fe07d468c43c58f6e0e4e0f681f103b238f21b8c84910c64304417433185f60e4a11cc3b3077e34da0adc15b047232d421b8bb682b700541af8c9902b6322a076c7e501b21f7200ac0ed002a064c29442af9bee078c68640ed802a14a402c805109ae1fea00ac5ef002a0abc19880ed23a21fe2076c2af002a17bc0764331855e00542f781910e050abe00a83c50bde1b0c43c843d10ed03ce3ff843d1009005601280150e5223fa00ac02501e6182c40e824b049a230c45383710a9a005483c915081e700941e2891101e610f448c40f3866215542a6801d002a32f465f82af1dea0794728905701e50abe01283c51222148c19887871e6a0d743048ef9055e0f7440e83718172218a198c025078a150419888ff0df6184c3068611087217bc39587870f223cd437982af06e20cac441437191fe155400e886302ee44041b883071e8a0d2431e82b30e0e000484c81fb03c2397a157c2af0e1224ba395c4390a45150621c85ef16d20cc421c85ef23a221ca198c6fb0c2610e401285ef0a821ca444c8337066221ba394c18910c5150618785408df7184c3068439004a1bec46c8709041a24ba37dc5ef08721bec076c19101d91bee21c80250bde1ca447f86fb11311ca62f780250872474446c830305861d2c44a88828e13440443146f5842a35f22ddce3103ca380a1e2c6f50b760f140c480250bde2074381c899065a1bee19b88728deb00941e285ef0de9)) (q (ReplayFast.packedGroup 6 0x446a1a7c7391e5e3cb41a5402990b200a434f8837034e06841a7863d0c82212c0958287062e0934412434f860e0d3c614469f805220dc42c830710621aac1a7c7c50de64862014c859103e0d3c427814b005215b441840298346069c0d082cb192a0b84014456d860e0b0c2b686aa869f207c42c834f059620c43de82b3060e225486e873a8c7f1b5441545458dde30a21a7c49b10b20c1c37d813706560b1c0c1434d827a1efa1a5cff71f8e4422189c50b240906760ce83488573180411e42b78a26131429d423180261fd2108c50f0a89004e009833b067a08c410882cf0026157c19e83390aae1a1415b81a3034219b415f8e4303b2384a15bc0130672223419c833b048e22aa108c01304220cec434824710c90846009833b067a0844118c8a5048e2302108c013032205d419c833d0aae157c0d0868506961f9c3f682110fbd08be118822f1b490846336830905721cd41088e128027004c15b83130322153c2af86a10cb206843d487e703563052189c1a1056e153c2af80130d42196431f8c150346076461f42b780260ba435081a703420b3c014c27f02563222009c1a5034e004c18a87b68037068c0d0869e80270d34009801b0626209200dc34d056e004e0d2801b034e0bfc0bb801300510ade1a78313069a0adc00981a1042e1bd2010c2170f9d004e009802101f2031a3e7c2151af50d3615b87cf061e0d343ee8313002600843eb47dd8a9e157c32c81a3034218fc23a47d7842e1f5c0c880c68faf068c0d08215055e07846bb47d39a32078c70147cf834a069c3dbc2ff03221eda3d0c1a3034246aa15bc033056e3d3223ac7a108e91f266fd81e51c410f6e0d181a107b516ee0d181a10b751ef6321885887b738bc0f28e00856f0c3c1a6834f0f7a1f240c881a10fbe05540d583db0fda0adc70a47c9869a06840d183c5034a37fc304823d0322474a3dec1910fcd1ede009801b004205dc0638028805706940d38311238e00ac17f47a99022190c3f347a183de076469240938622004c0d281a10042024c8e343db8346069c1ed479f86560cb4440479d8de622523ccc4490a751e5e12687de8ecf1404415844f0bc243c22dbc5b71c311bee2ab81a30abe069c15382ad06821a0a31fc8890c8622822e8c2e1054d15ae2e8856b0d96137c2758f6505ca17122b5c2e105da3d9427185c489ef14a47cf42d38cf61b12137c6010d9906d632990748107279433689a8808706d47bf856b06762f6c100830f05ea408c2868353008609fc307808319be074a0dac56b06762f6c100830f1e9a2dd4169826f1e5606d402284730a1909be19d830f06a6010c169821d050a08045ba857909ee182c137909089ef090427b823a85a715ac79d833b1e7208041878b751e9a0d4c83c821f0b8e15f40d987670c7e389406880e10f321bec3cb8537186a1b6c169896113ca31f44d442d38f3a44a429082d3066e0cbc3c38bdf15fd1e764b2879ba27a254a37dc1b30afa0cec83286fb0b7a16642ae47998e02126437d479786760c3c100821f036615ac79c87670c7e3cec71280e1237606540aa808f1e9a034413890790afa2dd41a98c3508e62f5430c84ed0df616a425f8d930f2e1e643cd895b087a25623cdc32f22511e664d2843d13451e5e4b089e513522c9c8634767861e0cec83c83530c1609be7f480710df5010e100856b061e0cec0218bbd1efe0bfa021c56b06762f6c100830f06a6010c286860f067608043b38f2b061e15ac13782ff01061e640218bdb0a1a0d4c30987968f3301cc03c823a8f2f08043b38f2b061e0cec2b5826f05fe020c273879709f210840b08cdf036a010c1fa812b07111e5e19d82010ece3cac187856b04de0bfc0bd817d032242fa3bfc77f0f2e07ec0fc8d128f2f1dfc70681fd1a191dfe0f6903c8ecf0cec2b58201061e010c5ed850d0c160d4a2b5c30f05ee000413f82810d4a1a840ae812b0cae46dc648433180020bec198821f0c161432064c017001a03220c1c56b03051d9612990fe8ec304ac79b475384a60b2c14145d78412175a08cc50f0232060223ec36708f91d3e2b98f6a8e971c7c36447498cf619d41af47458dde191a39bcf6108f501461008f7704763d2c028821e8787127c1e146c58a2e1b12395c08b010a009a394c8b32346109238fc5a11eca16f41b0471b80e63e0a380c5bd0b460d7a32fc2f70d420ba4000827f0cbd08a628982288dc7011c20f838b0afe1ae200ac01516e11a2600a91ac8c7f0054601462b802a2e8a2b0c01516b1157600a8b948aab00545c2452d802a2ee2294c0151699143600a871e8107005404144f7802a1c02276c01521f911ce00a8aca82530054094442f802a45021f5c01522850f9e00a914c8747005489f439f802a43ca1cac01512050dc600a8fd886c700547db4361802a3ec21afc0150ac1009e00a802686bb3e042a8840281f703ec6da842f1da903ee21684311b5503d6036904c80bf017c07d85ad192205ac07a42df80820e120e8ce2705560742133cf2d218103d607a80fb00be099c35284ed0d4613cc3cc922484cf3de407ac0fb00be03d2132c2b52115098627686a309e633bc91b42138cb63fcc248405d97ce017207dc05f01f600041098b4303da2cea109c00103de07e460040fb85be017c0b5815d01f600ec07c8b1b00020d7460540fb8002) (ReplayFast.packedGroup 6 0xd6c1ac81751ed90b5e1ad83590a420b6c3c282d905ae137216ec6ef0d550b6e1ad8359033a0b6c16e8f6c80ff01fc20744a98642143c3718211009612a41c5857b10150f861f083e31da1032e05280cb081d1cd639a82db0ef11cd634e835b06ae1cd2425c18d1025212688484311fed21161fe802a9087478c7c148158a26205241fc129004e0dfc248483b808e1cfa41bc3a11f06151c0068386906b0e1c076482f8daa0e8486185fd0e0d209e2a48402874f0e141c1800d074d1fee36c853a8ff30cb43bcc35b06ae19ac3bc90da8feb094c1658ab88e671ccc3e590da8fd718f435685c717211f7e79281a28f33062c0c987d48ef70c1c44a477589fe1e6238ec67f097d128e1ad8357027a128c3bd871d165d1cd633584a10e6a1dd23e4c861054b061c40d40f58b4e03d2136c2a50f91086610c826c8faf193401547cf8c7a47ba3e3cb5d02620c647b8821904fd1efe7fd86531715079e74a8d6903ce397a3d0c20105c609641108f4b008a009a3cfc79f1d820ec476d479f877a0edc75247838ff627b23a4cf2f1e5a1f5a39ac35906b61cca395c5b107ed1c7e8eb8c94878f02ec190850f0bc235143f58bf7084e2b24278912b078e130a380c5e51eb51bee0ed8ddc8d871b0c69681dd1c151b0e0ed81e71a211a266fd81f31c7518de024890a8bd70d0c7ab45618c763f7427084f1084e3c5a028c5790b7e00aa009c01300a1157e00987f88a9b004c2a64557802617aa2a7c0130d8513de00984f68a53004c39544ed80261c02239c0130e9110be009871e816f004c05b4059802601621f5c01321a90f9e00986888747004c31b439f802615821b1c0130a510d8600987de86bf004c2764247802611ca094c013025108c6009842e841f004c1f541f180260f9a0f6c0130745069e009839e834b004c3c141a380260d8a0d0c01306c100ae009835e804f004c013401b809a1ffa009c01b03da064400981f11191004e01581ed0346068437d83c50026155c2a7855f034e09fc140810d025618f432b85b50db61b3c04688ed0f3e23ec3e388ef099e1e82015c2e105d200ac0d181a10df60f1400981a50c1e08f412341f183da068c0d086fb078a155c2a785b5011a0b143e741ed841e08c2009c1ed0f7e004c2ab854f03e216d404687348fa7142c87d473583461cd40ec879783de349a39ac1a303421f4a15cc1e31a31004e00987970fe907b641381a303420ae439a81e103da380a39ac1a3034238540ec8e448d2b07840f68d0a848f091c00dc24d0035091e456824700350ae634a801b049a091c15c88ac8d2b0acc2ab854f003607c412682470b5a16d447a88fb115a0c34438873511221f2c3e68f350de242f42e6869511da23ac31e8b2b105d20c621f820c905f190c464479f8f3e23ec19b8870904f004c107c20f0035090e12188271cb607746b1482783ee077c691482586361972277c2ef09de1b2a411cc691c8a38540ee8d348a8315046168e0303d638c240fc4fd08a6134429d481da17647e20e2c1c51b4920664ec8c28902b119426284bc8bef12648ee45bd8c4a16f4313403f80d600fc2c085f68dc3040c02d86e090230964888480f82ee145c232841d156d1ece32187b30d55202e19091d4900b15cc2b886b08fff09dc843429182060a440a147fb93fe191c4fc47f982f20e7c7bf47f18e321092001c0031a1d014619f820104760724350831f00a20e7c0bc90c480a30c7c350833f04023dfc7cd80508fdb0b0c0ce47e78a2e1f9a3f5c5e108a2483a32fc6a50cbd1d9e36c8766836b13240da434d865e0d32139c3b904e51f9e0a5913684eb000413a42b789fa0ada2b5c6cf0ad508a626282288fcb0c4482f426f868609ba076c4fd01d900c618d80308fc715cc7fa452d85da14b23f0c00120e11f7e3508c0e88df0c6480a4227a32a089a17ac2f508dd1f7617591ce8fb305b48f6474b8ae245fa37fc571189d09b6000826c8a5b0bec29646c38a2e3e942eb87488bd7145c3a486c88a9b145c18a833d0a9916ee12d863a8a9b1b4c3a5854c87b70c84180c6cf0d6d08be1008b3881730c7c2f590c8812702f4609401b8b76024c00d4029845e36e41168e62803716ec00d91c7063e0c74014883e80370c042dd80b900350e4e3509152817306940d085e301721b0c01440b984961f8a00dc5bb003620fc05c87f4803716ec0d281a1043e16ec18f88f5062e23242a781a30abe068432c8643003611d430a816907260f6a180c5bb06021bfc3fa81a1034a1b0c41f46ff8b76024e0c8818901250c0618085ba869f0d0c17f430183420c043e282b910222064183834f0fb10c060d281a10d861bfc18091c70bc600a237fc1a1034a1b0c40f81a1034a1b0c15c834f10bd1b0e18e86c2869f068c0d086ff069e0b8415981e103da471c1e286151c0516ee0d18013111e092c3ef88850572219445285bb0dfe0d3c19f82bb11190d3e1a788948b77061c2dd46ff8346069411e823b0bde1bfa3ebc8931fed16ee182882483e3068c2dd81d903e2397a3e7c1a303420abe15781d903de346a015c02b00250ae60d181a505711f1618f8acc8f7f0c7c2f191c68f7b065c3dbc6cf0bc644023d4c15f22ed1cd60d181a70cc619b433588db11de052c19f82b085730d0c15c46fb834606840b6816923551bd6886853a8c7f145431f469f8a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x20b42948027097e05c403882cb04322adc5f1801b21ce166c2a042198cc602fc18e81771bae21ac342854b04ae0e2c14383ef043210e419285230d7a1e12435c5470b360e2c1f9480396ba048c0c084e109be12ec25c814b02aa055c6eb9167050a095c78b8802903726c44d9881b12fd21a619b83cf12a921861798ad48bd3094c15840c590c23d1c5c69097018917662f485d9005521865c6851b02c2164c5aa886090af215c0134865a24a25ea431c51b10c31b7c42fc65b10bb276478940878d0219e404346bd9e5e3cb40c286bd12c9134626881e6844f01cc25f4173863a05cc113485b800231d206ecd5104e6037474e48598e32421c247479f86ba13ea20cc79f0831215e1b88fce90ab3de48518f568c7711ac31d43cd824608440578e39017e009c0bb86a11e76210479691090bde3cbc28d85e30696073424c83cd10a7133c7ff87f890a3052c03e426586060992427c7910de647da416c14910590f062d783c0909b06040d7c0af035d197618e817704020cfc3e485e30f8a202c2c0865c9097178c7a5484786061fb22acc2590725154620185590aa21a12420c5e3101520e6100821e9067133c08b47e98402145c1a1860104de19d433d87e8905b05140134821873a0fba401c8030d09206e21e8813a19a43023cbc7971c050ce619c915e901b091c0e5823e90130d8c37c480783923d3a0d7c0bf004d06b60d681af0dd51ff608187fc9007166c1f947fd8286002e389800a8ff3116431047f7a04a18e47d347ef81923f6a3f5c367081d1fa61af90a08eb71b5c88b46eb8dd61d6a3edc6010686080479890788fab291c53e44d183fe3f7a224c44909a22e423e4c6a51f351b8653e90c114dd032e06586e08017032c005475981961d623adc0cb0eb51e5606587948dd7032c37546e781961b9a3d0c3ed0b4e2d923ccc5351ac11de629c85351d7503160628c128ee71fac7a247359e5a22443318f2f1ffa04dc15681c9180e096405846e39e5a307234dc35f0f410d4e2878586813b02744af42b58dde42f20c7c43d0bea474204ec09d13ba063c34f8987032a092c4db409d856a0d4c4c38201013a063c36b89b70b06193e19580d12251027615a818f0d4602740bb831d06a6261c1a1820105fe08041a186010df23d5c79886390b520d7c7a54353939a07167648fb8813b07144c3818f056a146c0cb860109de0d0c7ab90f50df21a8c188809d17fd071628d82b5031e065c1158311067a0d4c4e680e9059a03644d38c4b0389153631e8398831f27840c7898702b627320c7c9e1031e0ad42a689450642178c3e2880b208e3d2a2a6c54d12e62514190851f0c9d1536350894502ee3cec4d390df227a27720c7c18f056b25cc4a281890c9d063e4ef89e10d36265c1858945063a08040c789b70a9a269c5f682b50c8e1ab47c989d50b8e17bc09782211216062c36f861e8a9b080419b833f225a1ce4885418f8a9a063a34dc945063a05dc02189b70da61a6c4d346d3860e1b2e85b8f2924311a6e100833f1e7630c45ba82a903960d7a327c24d136d15ae18a851e8a9b0cec100822f225a27143c286bf1399147e36d82cf20bd010e167804289470bb4603418f831e2772250c6cf0b9111e628b82e105ce1b2c8a4855688ef145c23285070d421ac47b2864f05c20b9c2ab91470d9510be2bf838286b7141c0d186b086b310fc28f435788d62eb21aac5bf1ec90b6e2fc856a85af026c01342d3814a04341084121840a080c85841198642084408c8121004d03062bc865c816302c40608026831b1b0421740cb85b6063416980cb24160b5a065c0cb05b60b5e0c484a281970b4c0c682db0196061c16b88091026201c09883550fb61fa418188951f261ce439e8f2f0eda3fdc292843110050d56403813105861fa216bc35506b6148423b83ce85a711e416d413188ca142425086531ff604c45ae902b092d063616d80cb0f320d640c68929124224ac3cc850f0a9a23cc28b87b70d9e445c44e824911790a962fe82d2831b0d5c16d8359031a24b442588f705ae0acc15e82c311ce33a4469418d86ae0b6c28782a50a9a063440d42a585b60a94251c1870fed128628784650ca604c42638492854b0d5c16d84a1054a0b5c16d82b3057a061c67487ee89430d5c16b82bd0586231446b86cf1f750d5e06582db06b2248c1ab88f105ae0b0c468832106aa0d6c15982bd11c6094c01881230506246c31e877886af0b6c065835686b311e434d835888f31e640c3880c86b3061c3ed4357831a202216dc79910aa0d5c16d882086af032c428879910aa0d6c1ab835910c2145c410817508f2210419e84a110b61b4c3648f6d1946129c66744a18f32215434d882088f31e6442a88611042032c42885170d36216c3679117105a211c3cc8855068303648b440cb81960d0423c88408683032c3cc88550e6a128c41c82db10c20d04195835b06ae462429082d7026e1e1415987730942198c37142db8d3a0b6a39ac0cb10411b8e6cb82c3106511e60c887d481971e640c3880d0dc6061c39a835506b21ff43e484790196084223cc35506b604340928479100d1f2621e88028dc7061c37187358fb61cd4409869b82ea0d641ad869b1ed91cd63cc880c8dc7062419086e30e6a0c0447e4779a0261482371c7f906420c043e4447785ae1e1c347847685b7) (q (ReplayFast.packedGroup 6 0x884798860f01860b3409c81b11fb6337c65b413984021a6a061c70104020cec7988613018602cc41683110bca0884154804302723e740df87190a96220c42a41398c1e184c2ff870101860c4410085e504420aa41178043067606c461c87191152126417f83f1027224f20b9c02d1002010c36d86d70676080418880fd04ba0b340a581890f9221e41af82a90c6a088417f81b115f20a8438c817308ca1324840417382e6252a12ec02d100203f4021833b04020c444458f9d22c60cc417f825d0a96154c100888d16f1222e016880101fa010c19d820106223fa4305888b1eb6088402288a882e705cc29048a9a2c2389207ec03301fa3dfa0b9c7850f0e44b479a8172914f24d40ad8940914b26344b280d913a5200601681890a421e14797880082e705cc4b148a3916a3c1242bc8571c8a078c69a485783f2215a450cdcd03d2370244ec1fd03c6397a3f2c1fd03de38c22ecc5d900e6458c84888648bb31f940ab816d06220ce4021833b040212fc1308f9d113900663f2833b04020c447f481b10b4a3e842ec8043067205b47128499097e006444ed15d195e0bfa3f7d1630fde010c432489b8bf200aa044c15502ba4444044487790ee12fa44cc3dd1ad11f067a985a10f81224e7b286b30a0e44ea42ac2011fca097442a84f505fd215626184bd099e215234dc1c90d36009417f488f905a05c2446c1bf0c16088243cc1cb10f118d610083110c69222e19d820106220bfc30582a881fb171c07e469b84b6072c34d471d82961c7220bc465082d22262b8909a910b0e6c2cd84be9107137c806410b85e6042c1b848818a2e309243fc46b083521f62a58f5490f708943108205245121e634082ac90ef11ac34248758b4e439a01ec041007a1242439c06900da434a438c2f3040a0aac437c679005516ee23585ba90bf0e7403d48118e9e12fa361cf79216a0ab2344c4e109be21b485a84ba829b053440845bb8cf216ea109c213092518d67ad86350441176635285d90551134642f86c30d11079e0f384d11a6a07ac722486b9dba12e2432c201062243647ad48638c4a16f4303485f8d86347a42bc1e11a4d214e72881e31aad1b1616d8473005617f4362484d8616296a30cc61922660d7a0dac5070369206e28b9116903313845944801928224d47dc89308fd304ac7d445d3840a174a3c4c9a10882268a378c9c9087a274a35ec5a70b360fd234cc465097201dc804454f865a0c9c550450b8a160f9a1b0c39f0a9d0d561aa83608cbb24f421f89408c83424c1114635808a3f822c9c37b07e50b060208dfc805b146c016819682fb0b8481b412f82f236da08bd02702e1022642b80b3004d00b618e802d0a2e045c2328509025e164c2648ab7024a1f9c0448181015e20b480584bb01ea0e740b8884d05a1045e01681170fea1edc290878705823cd40be4117805a0c743db87e9022e14843c287870f223cbc79a86f302fa131c15e877b13a23ee44c544c792fe3ee44d943cd9c9e0a3473e434f8d4608041a7434182c20842192c32b23ed0b063c387911e6a1bcc05f832b103247dc4cd42bb85820aec4c741318c3632da08bc9a5133e25f41a08952818b2c5457a864115e101fe2fc85c4805b01fc4de802d022e04c44ce8303018a27241618ab7024a0d944b28211112a029439d875f019e274a08bc02d108218f403f80c5139226f4350817713a61afc3c287890f223cbc37886f312ca0cac7dc91f7131a267479d89ad057a1a642d789c3099e045a03fc02d064a04c4097807f10820cb429090e10f221bcc31a85f510ca421c3e241178a1e192c091884d001a052408b839d010a05c443582cb0d090c9603f802d0a421e4437983cd098e0c9432e88650a421e4437987851e5a430431ad1251325131e33683ce879b01fc19690e1079e14843c2802d0a1e21340a4851b024617bc3318841018a0c7433683cd04a60b2c13f82ad19ae01ac0e7885302e10f3603f802d018a254c4d283cd02b625f2192d125131d01fe0168325018a26c455b812513660d9410886bf087a0fe4052807e864b0c94062802d227a267c32e881a864b031401686a102ee44f44cf8f3b10350a46196878510021e4210cc98b02b627420b9c95d0c8e254205fc9b51376191c4c8402d818a02fc35e802c81130c9455b402d817e146c36f80c50936086429087850f0e3cbc7968f3502fa1c144488ffd0cc604dc02d88630112276432d8f1302c205ac0b68dd91ae23a64081802d05221c4438682c5022102260b98123063a05dc165875300fa094c156827f22ea00fc29e8fff0832022205fc0bf063a217c284812f098e2adc0928be30afe0604057882d10de3fcc31a8117222206ba437c12f063a14240928181015e20b45f184c71c7221343268529073a045c03d8c4102e1217e267851b0dbe14843c287871e5e3cb479a817d0e0a22447fe8663026e045c436885f109b0c740918e39109921b6270907e8e0b26f44f3870513b5218e89e899f241626aa05fc31d017e01cc4318509024a2c8a431c0d10431200e2e2802a817f034406280bf04321af655b812f064b43a45f142198a421e143c38f2f1e6a05f48b48ff7137905f64ae89550e0a258a05fc31d099e02fc4318ab70a1204940978be303023fcc057882d097d02fe26780d10a361b7c062831d100602bc05f817d1c72) (ReplayFast.packedGroup 6 0x1f444638821144d231e0e08187013a04f44be483f95c2036c7978f2d165e47e456c81c115c908964418225052f20fc5154225854a231446385210f0a1e1c3af8935119e234c51685e3036a0c6c71c8a2514360b2c14b90cb044a3cac51080a5034e3c5c51186490fd6287a469c8c7049a280a467d13d1459231e152831b030e048c1088019131a44f44be82530596367a462ca1d030e25fa441c94f030e27aa438c173005520fe0c3898a904328941a68a1a8b570b2c0a58681055a16ac25f47f19e6a13543b947a78aa64222027c285009e120c3d347d18d9e1d023e5ca5b1412215452a42f58a220bd23d4ca53087e293a3cec66f13590f361e68de68eef02f42f291c10125194e18d86528213418408f810907311d8e1248a0c8ebb189c10285990c0d194e3298d4484cf0d1c290824923621e1413389708e6719ac3d1472d88a202f42f287f1012519f6282883e8cc3114433043818702009a0f5c67d1a2e38bc0f58e008d8f0b8c82e4011802200340a7467d8cfa077c0fb8d248cfb39740ee8d6483ff07fc33e81f303ea358a33ecd3103ee3a420ffce0f1c5a07fc68a466da3ea353a285c04b070d141e6ad8f0103d63952273c15f02da45143d444a595ee3a6223bc0b516c107460e882a684a311dc18f85e304a23d1c04990cb08a2081483b84a5239207b413b90930b622f542d2808d196d129623b82510126178c2289077009a421c7a34251832211dc0c386c70d3a09448e485070f8a1c042738f17014a456c2858b0716262bec5538b0d0cda0fe42528b171c7222343248b010fd634743ae44a588ba1ddc252450b88ee061c283915b0e0202943e2825123923c5c27386c7065a142c5588a9f155e2acc1fc866d0e6643dc55a87cb1c721d7c44687eb0c922ab2285c47704a2141c2738701014a1f148e48f17030e1b1c2858e39111a1924524866d112229a453a8a710ec6298a324c08108aa133c410450b8d8e11dc128818722b647241968a6914ea29e44678a708a0f19243638ae30a1619f20e7c2ed0596052c71c816f10e2073c1b8425188ee061c3ce87c50352004c57782510a0e29640c38a49146e1b1c23b86b50c7a09a6181866d04d21cb487b425188ee1e740098aef0f8a06a40c38a59030e28dc3638303149229d433682510c8a423487b479d830e192452c467d8cfa2a9a371c507118d1b1e0c386c703222962363c477030e2a043678649182e1722362c2470039175e2ab85a9047d11de0c885d708ee2b121adc5e10d9e0b6c180835b05c217f4363859b0c39179e4628f808ba30b8c2e845d78322061c1268a5889ef2fdc21281a50d91068e36782db09ee068a1abc05906ad142e0ad8b0c86ff113426a8b9086c3113426a837322710d5e212842706fe0ffc013418d8686145c0c686cd0c0a180c28581ed0bce0d5c1b0418d8642143c33a867b031a0d842eb85e70a15030e190850f2206030a33ec24b153119260c3824b14511766448879d0fa1155e16d86f9222e137c0d04477830e0da61268a1286c70b6c36784770d8a155c23986492335068e16d86cf06b6068c2ed836304610a9636782a50bb1070616d86cf06d23fe433e81c089471b8c441429785e6128a08dc11b024e009a127c24f052d11de264846508ed2346040817086c70d8c70247638ec61faa467c3f90e651fae1fc843b0fd5233627e8492803b0cac33682bd218e43dc06887cd0fa208fc39886f30386007414a488786c6221a38dc71b0741232e8ca8fa30c4d23261638f3e8eb708c47b247338d3a117439944ef8eb613ba45ec6cf1179231e18f86b91ff6416a38dc71b11891566100833f0ab123162d186779ef208fa1a7c177063a0d3a1b4c6cf05b60da427bc54709ed070633b83630462070227bc5fd09ed1f3e79a87ce918728841248a0a9183081c01348bf862230d245ec2db0c02445c40484df0bb6201430f48bb85b61b3c40485db1ec91fde7da86be8fb7157c3ed462b89be09ba2f5c1ef1c55157e351834317b6080418b858321ca03842af81a70dfa18aa2adc43d0ab513be1008311067a1a8c30086d70bd613bc36387f7069d22e61038878916f18f461448b185e60b9414144e78d423cec05b84e7184122b621e8a228dc331e437044778a0e452c23b48ab8c160f9a454c1ed050d22360d387009117479c4dd48839e5a3cbc7fe834b026e303243cc33f1fa1219607080e3004d04e6000813890c309944f7481b8d9e206a009c01301e21c023adc5170eb5216e220843d163d215618682b4909b279c2e68978836f177c5b641338caa04cc0db484b94e63ee450047bf86361efa407c6a3101d045601c81148eff0d443bf46c58d9e1b1213cc27910b5200618b886087c30f2c1f047c785e61f1a3f7c3031099153e195854e8e030c7c42546eb80320272037c06f2121060e1958182816f0c5c05b46b5863e178c35c469b86520cb41958a9a8bb31b3c16d85d88c6b0c1c0ce45d986360da40f684e10d66176c118847317590da618d81ed0d690cc61b583690dd509763368754845f286c1328a18841741cc52d41c18636194435941b1936210f44d941738802082a061c1c100920114108402da31e213455d4019805a0c4440080c30086062419c81730bb200620b9c33b04021fbc712800d01922192061c02d10020cec100831102e61c042f280b30552))) (q (q (ReplayFast.packedGroup 6 0x32dc64881d30896184c17a82f3040e08244588d9d080618ca17ac2ff16f2090417a81cd013d0a0628d819705020d04237825705e60bac28783d32202176c118878f048e08f42cf859487a73cc42ff85fb11550a0628d819702b20584149855703ce0f4c7b887c709921354175825705023f242da824718ad0a06343851b0dbe165433d827105010f4e28d819702b20584149855703ce11647e485d3001a0f4c26785b50aa645d42ff859f17a622c4175823c87a7146c36f809d0d0e13641e984348ba73c440de912288b3058428d8293032e079c0ac85570ba6133c36f8cb70b2a19ec31584590bfe075c006911505011166312861f08b204b4883462ba2ce095c67645d38a361b7c04e8687196e19ec24c81fb0ba5155e19f825300fa336c7f881cb0ea638a46ce8631000200942aa429386323e3a0f3c1e705251216241848483cf0c6c36786f90aae16a42cd81e68527146c0b08292839f073c4dd429383020a4c0cb41818c020d0c18c86f10dfa11bc6ce8f7103023dac31546fd85e61f747988b5d22e91bc630083430ea60a14458858316f21b368b1907a8d1f17b43fc467b9a6a07f474a46758de219cc3c4467189be124a23bc8b308ed10d642b81d70b3e174c0fd81fd1a690fee267808b02e1059e290845d202502560ba85210f0a3cbc3c3833721c21e8c7fb8ffd02ce16e42c68671093a1d647b68435012a0fea2f4c6010a0a145c7d286750cf607c459a84730caa0df47b740ad839617a2051c20701c20ffc05680a28ccf126461c84978b5212fa02cc05908490a060fd81f91aca1a3c6b342038406258a08fc25310f2000414041098a0a11a408f8109092e121645984850509194e1da8ed08beb357c683849f1a8d17ae27090ec8ba73c6c76d849f1be916563f28b408acb227464d456185e60b942a6d1b7174911de2f58d6087ab230471243cf9bce127c76343c7861e183c85c823f05e608242cf91b7005504ce80c81330fad0d461a88cb70efe126445983f0859321dc25d427d84020c5c37e41c588ca3fba00ac1c5002a064404e41c5802a07140c8827c852f44f4503427d85ae09f40c4855b128109f60c481911261071600a81910389099e536913d148107160e280150cce062413342779292250c42a893284cf229c4a541c5802a06444ac81c500322534290830d0f0e0ad479a895d23de1194264812b0a99080e4a6885512b907169018962836710fc409401585ae092c00a40bb836629ea00ac0bb05ae0054552855b1615005605d801505ae092c582418f9402063c4fb40bb8176092c16b40bb802a071405d82d70406294416b82058ab6294a101c1b50256132423281870a12099c5ae91df052e26c444589bd0e921eea0e2c2d7017608140e2820304cf061c3754203830e073e4b68855136907160e281871375071615281870032048c1088187137a44f44cf81b784a60b2c23740bb85ae092c13b401b830e27c200ac01500360b5c05d809c8367482c53e40bb830e0ccc89480d914dd00560d9801b05ae146c0e780150dbe02ec0e2820281770c5c37584510bca432c3ae921c802b0b5c00d81b30a2e38e400a8203062e1bac2f290cb017a174c23b81b706e2114423981491066402c05d4203a2d203643b14015839e080c0c3801522d225dc06c89cb056a274200ac0150dd5073e32982a522d203440e7845104ce02f416480ba84cf09248b480d906661c2456b41cf8032099a0e2c187066645a438488a48367006c16b81c504fa073c0d985950409073e28d86df1c7206cc22881870f960c5c2f290cb017a11dc05d8371243a06dc0e787c1106509f61998521225246240d9878501b204dc2288f2d1622224433183c714a5071600d82d7038a080c102c333225203645294203901e2d720e2c2a5038a0c5c37585e5219602f42e9847708a206dc05d84731c7220cc1b841c5838a2c3c5848855158506ce199912901b226ca00dc01b05ad02ee3bb86ea8037006c1258aa4803702ec13b84c90366080c00d86ea840709244f441b3830e2bb48b740bb817606cc13b882108a238e413e83170bca432c04980bd036e1ddc83b8203040a3e54419866308e60f3c500427d8bea09f412487f5151d09f68c78329033a092454440bb907e09da00ac5170d460c642b280bb08a205dc2e985e52196024c83b81b7100211cc176827d0ac200542fe86cc84ef27c40c3895483670f5441f831b1a8a17847fd82a51042114450085f52196024c3bb820304fa06cc13b808d099e223a2fac32921c217d41248a8c907f061c410c01922dd0f561528aa907aa0a9455485f515450b5e11282d7030e286216bc97b044b08940c88225031224d200dc4651c7204ac18b84512196024c2f285051eea0e6410181b306ae006c41688d0844b089416b88c5044a0cac1bdc2c70c690b5e54982d713d60c641bd85208fd31194407829723bd0dee18387870f223cd43798c29243218f49048a9085af0c1c15a8a96859302340804225844a0b5c164819113150b260c48191059214843c28f2f03820a948d042c98a421e14797898d066e44f43d18ffd0cc604dc1648a1a85af06444a742978a2e1a8c23287e91c7205dc0c3850916ba2d1400c900f09f60dec16b4225844a220c14b883f065620844638a270e6628b2463c32b030e0274399898c904320fc19591890382) (ReplayFast.packedGroup 6 0xccc89480d91419042600d822500620ccc89480d912e209244d94031832200c202ad189027a1ccc5264031803608940c48025866644a406c8940803b0ccc894918901b204f44d2401b803a015400d8025030e27a4182803113fe27dc1ec89f50a0a114429087870f223cd43798f450d5a486431e85c713de094c1658cdb021100c60c3803113de1b2c3e88a00803700740128191003500760bf824d02fe0cac0128055030e04ac00e8a1501b6482c7978a17030a0d0c30080d1047e090417982e5041204c450382cb039604cc788413180aa00940c3817f003a28549058a17141a463c06d8f2f1e4e04ac90c813d0e7a28443b685e9026100763a08ffb00621f443058a07003a285a0bfc055004a061c0c8817f04a600c41658cdb1412296c18685210f0e3cd42e68f450d5a294431e85c70a0a1144084c10906ad05fe0128055030e06440958a0902fe13240da8a5b0a421e143c384a31e6a29742e685e914a105fe51e80eb14ad050607589aa80eb18f490489ac80ab01540c3802480ab01d44f4807500aa050450b881b038228440758a06829f0cdc399414180ea0cdc3d18733052e198c4288a1080eb015403a856b049a27c203ac24d00aa15ac52a80751036070452b834d1479044e30086cf0bae47fa03aca5d066e1e8c89e91890cc628f409b807c80ab01d408980551266285c0c8920b141104c635f8a0a80ab044c03a8055141e28248c782b48227285403ac07504ee0644186824d056a295203ac9490322093452d4055861e0b3c62f4025804a0154350831b00ea04c4091821102d2367c17582f3022504c602a831b0a3e08d203ac253059601d202ac055004a04c40918189137625b40e7852102d605a43c387cf179504c602a802504ee24ec4a4812b059e14843c38f35126647bc31e816b179501d60c08fec80ab01d402a41139886337c8484075858e05fa02ac347233d009601282cf059605b40ab815f0a360a4c0cb8055022638e40988075133e44f44de4075804a0b3c165816d02ae057c28d8293032e01540898e39026201d489e91d8826308440c6900f023e42441a18e2507aa08fc1798209008a18144544113804a0b3c165919f013a044c4cf80eb865e03aa089c09d00ea0cac075c13d231101d6126896a80ab097c01282cf0a36065c0a7847102621b7c0af815702da0b2c159822b1ac237546f980550206044c38580eb0e1e01d40a08477156d0506343809d1e2a04f424f8ed90932111472c40758a361b7c6f98075028104c601282cf0a36065c0af816d0262053c5ae85090fd1053e01282cf0566053c0e7817f865625dc0ce414f859e467a098c025059e0b2c1598075013904b609e818280eb467c29087851e5e2cbc4cf832b0c6a26aa037c49903ae167c1fa4025804a146c1498cd3032e048c28d8293004a334c0cb821108de095c03788af220209c411881e7104501be28d8293004a334c0cb821108de0bcc175850f07a50096037833b004a146c149817f03a6417c03a812b024e05440a78203196e04c430781f3047e375c113812c829f05fc0e98687013a06f424c91bb029e41bc2db41bd996e41bc268412d8676046c7ac820704f21dfc3078c5a80eb0a4c82f833b02e201d40a48e39025a2f2c32a864d048e06f473483d5047e0f1c10481c50932164c34741bd8676458c0738f11037a081c3ee8c570efd04b60968cb70c1e0d047be823e8407126425f8dd719da152c5d441f3847a0bcc2b08d6d0c41047e24c849703ad01be0e9851b032e048c0b88025023e2d747b887c700de0bac73441e78b3e079c44c8d3483cf079c8428e1483cf07cc1ee8e30823f074c012817f0a361b7c0cb812302e2047c0a4829310ae0a04175812d8502075c17985ff0681047e0e9851b032e048c0b88025052601d60088f1105d6095403a4025825a146c149905f004a04ac0a8818100fa0bf417d811f0e9e3242012c25319b60cfc0e987531c5205c46ce8f11116600940a591631d1a079c326880d0265079e8ba8f732376186c1f785b4825b094c19f851b052605fc219819702462a2c7b88d9d1e22197c32b9167025a21e489a8867046e146c36f8623087214943c2878704063cd484e87048303094c66d81e7023505fe28d818102fe0d0c0cb81230422143c23782f304ae0a0a0a7c1ef0be901d6008814f1e2245cc03a903e8303146c1498c5f0a36065c091818085073cc43028603073e07b48be83e685033c4421a828283f746dc2da41e782f622e20e9c1e70a3605640b082930aae0a0482f818905ea132426a8485013a1a1c38d919d03a60bcc7889163078e148432e878b0eae24f473a853303f6359c1e18d0883a7146c149905f0676074c7e4860f18ae16d20e9c05f0a360a4c82f818906761dfc65b81d305fe09c41a885ff0c26075c8f187b90a421e147978f2d0cea24c406e8b2f13410d465bc86cd04810bd628d82930502417c36d833b02b205842ab81e705ea133c1a88fc90c1e16d41a0917511610d4628d82930676062482f86db0efe32dc459835105e622c47888435a2ea00340eb4351868217fc309860b03ae478c212852104061e143c3912d13923cd4426434196f209042a3917522c614fa17ac2810a360a4c82f818902b205842ab81e709b2146417a860f0b621f74788800d22c6075c11f42f58526417c36d833b06a2)) (q (ReplayFast.packedGroup 6 0x46426785210f0a3cbc4aa8991136a016c4de881b098d016e29087870ee2043c3f987851e5e0cdc8708ffd1fee1e8c334805b0cca26cc2f880d5035a0cc470b41198a421e1c3b88991136a26bc322844106ce11f416984da821f1914230810f08f5044e07080d7039e038429087851e5a3cbc06b809d005a143c1908955165e041e8fc899f137a22ec26340e38062038406b89b0817f15e432c40b185ba258a018c0d700360384018802d07b6264416e89ba8063038406b896d01c2035c016801b12aa26444de80b100621eec3e1876d0a46063c4d94031937626441848405017e47bc31e8be300620272058c5210642351431e8955066e1e143c38f2f1e5a1cbc7fb8ffd1122442486d90b701a204dc33185ef013a267c2638fcb1e9e0cfc0e4811904d61cd4058810d05324442070c24d01ae253419585210036213c4b440d7830e00b204ac33706662b92016c235012a27c4504802d01a2035c52880e101c6294c21e855b0e2a287419788bd1479038e52d83d914a5038604a8a5d012a27c419b80d714a200b40688a53087a1c5206bc095003600b40bf8a5d0226296c5188107012a006c016817f14ba044c4f880d101ae45ac50e40d781c2038c3e581291f52035a089c45106b6044a0bfc09513e200b406891be822711442f086cf05b60c0418982e1227603c427b4095822600b404a80d10656061479787850e72006c0bf86bf23ee28d20bfc01b23ee28ca04ac11313d205fc04a89f5003627b44fb86bf046e1e4445e86f310c105fe089801b041d044e11a802d0226034419581851e5e1ce400d824d23ee281208eca4b0c8e2912089c9e904060814228801b0c0207142f086cf0c45035e0468360805b146c0cb817f01ae00b4089801b146228245298309023a29442ad83d9143a090452d411d94a611441ad8a5b023a28740ce8fb9149e1fc438b411d88a20d6c52d8601047e0474083c7a90419035e0bf8181005a044c5288a5d14a60cdc34e817508e21afc21e83f90f0a1c543aa84dd1e5e3cb406b862d1ffa127408384630e2242dc0a1418f9e5e3cb442440318d3a00c20c0c113005a006c5188181031e0b7452d418f88a2023426a83730e5614142f087df06fd060600d8a310f5207ca0bfc9f1005b082c0c7802d0302044c461817f0ab61d8a0bfc01b02fe280c29191210f2228ac37981a3045d082e01689e9012b02544f5418f805a06040c7801b0415063e4fa818f13d5082e124822503af0b5c0ad8a34805b060400d81d7048200b4120801b038a0994105425594d6482c536423793d227d44fb83d913fd083e4f689f5140227dc3fb91248417006c5028a33146a0f6451c42038036080c4f641818036044c228818106b600b4107820a823b02341b984d5023a1e941f7420f84ca08da105c45106b607164f682dd13fd060612a81c50226082c124827105ae15b42938a2b041e0602105c24904e2082c50f427184e20922105c2d70416288a124ca17049228b2138c15b0ec509560e28a84840b09244f541c582260714102420b887e481a102c9f71402006c4f680a3240e149c21f89fb13e61324102411d811a11341b983ef0d46119428b8fa9040a0e7408e81bd82f606f2102c08d06e611347d483ef073a04a20cec33301b210fc38a41138226295408989f104aa2944102811304aa27c4290878714a23cd410587851e5a3cbc0ce824114ba0cdc7fb8ffd22121e8c1a5813700b6198c2c6869d107a1e1c3af878502ea294c1fc843d01aa17c488e84dd14ae118422f84bf06623de4207808d08aa0f9212ac11313e214843c38f350f0a3cbc00d8a310c8e296c12a801b146214843c28f2d1e5e090452e8ff72212294c21881f2840b081450e4113838a044a132c32b0fd90716126832b0a42006c4278a04833b06744f885210f0a3cbc12a819d038a29444f885210f0e3cd4105824114ba294c19b90e10f46163429087851e5e3fdc7fe805b0d3a1e2c3ab817514aa20f421e83f9223a10dc06a85f11eda295c230845f099e0cc41e08a4e83a742dc51e419d838a044c19585210f221bcc8fb85210f0e3cd40ce801b146628142e682491472090416b411383a6080c00d852113d21e1c04a8f3513d6160c08987828483160c089c2e50225071600d81c5048214843c287871e5e3cd44f88a3108a2295452986471f72296c50e85e10d9e18043114255943a3ee45294241846e08940e2823708a2006c4f485210f0e1e4479a86f30f06099412485e105b61b3c18989ef13d6189c2b98808846f006c1268a04838b07140eb85210f0a3cbc7968a5d13e244247fb843114a5075e0eb822784060896195884684070c0c50081e7865a1fb20ebc1d3033b0cac00d8a051476148418282910e1206740eb8784838b079c0e2801b03e72824228866123f9071629287910de60c940e241e7803628c40e9832b0a4a1e1400d8a0514760c14124819d0522075e16b82b3213a28ba0e9c01b049a2a1a0e2c24d13d106f628284fb07fe19f20c6c94b126e149c49d418194ae289c1248a1082ff22b4510413394da29cc3f58a648263429c14241098a5a171204ac24913e100c636885cb0129006e00d80310262042400d8031044a09244f88191006224c2098c1870312460a084c9e90063006c084818700620894199912901b204c41248a528263006c0848187044a) (ReplayFast.packedGroup 6 0x24e12f83210a1e005401685e30d6a080482d408d803a26f4181826512c901d687c80d680ab00b400986ea804b0074009894a802b004c00a894f003a00544b28335005a1bac00e873312c9005602a801505ae0b744c54015804a02e4046802d0312005402a831d06661ccc00e89e7137a024c2a280eb00e9015600a8055011a02d42c5802c816b007405a82d680ab009402a80b985ae007401681890dd602d64c6852712fd015605a8015003a00b40c491c9137a26741818054802b005449a80150049025600e894a802b005404a8019029e027204ac019013a00744ed898d13ce00b43a2852106660c744ce87872312048c79a813d135a06243a988b71379005628d80152406065c00a85e124060404405863d005a00743758b8d021a03c44ca89db0a4e26d200ac015126a02d4199802d063e1bac00e9189027a26b412589bd0db60ce200ac019013a143c01683530d6a18f400a801d012a1cca00ac01d003214843c886f3013a02548c4813b2252276c4e489bd102e26340b380f1002a034c1b580cb0e16044205ac5210e921e12049c01d05ba1ccc4ce401d8126006c00e8013062e1a8c28d80b5068618043ed8acf04023d5c2f285d51e6203f42ae88390b5209e413784df1f7d02d6049801b003a146c0098bf501720b5c05a832906f6024c00d80130dd602e416b8107023205044b141198126006c00e80130a361ef2083c093002607044b189c70ab6274205ac09300360074009851b17ea02d206bd16512a902d600e80130362148c3c28f2f01ad024e00980b9126e041c05a802d0c0243d4068811901720c7405d8f4b0b8e14848b4878701262a72092c31d035e3d2a05ac0b905ae041c4a880b522d1046605c87b7126d041e05c801d132104065aa801a81e3148422e87368173004c01680b90f6e007411a4019803200b206bc4c712a902e616e80b8817708041a186011e6102e605c801306061fb419580b08173007400989ba811b1bac016401d831202e400e80130dae023401640b980360b3c45f401d803a13bc016401d8026007205ac0d91325007649b80130dae00b405a8019013a02c400e80b8811b02d400c808c817312ac4be40b586220ce2055c2e323d502960f8862281273cd48ac408d867a1b6c18a85870bc617cc26f88930d2d015619487ec802b1a6c8fb4013830e00b40c88013002a27c452985210f0a1e1c7978f351f722874100855f0b0628c407886ab0e02296a00ac013005a015422a808d002a08042af858301a245a40e2408d863e178c16d86cf09421acc311862709be15cc2fe81ed0056416c31882ed0d910156009802d002a157c100858301e21c0432780d713e5005600a824b044a0b5a00ac24b13d5004e0c8802d0026294c52e89f102b6287406d8f2d17fa074a009c227020e1154046802d002a05d419581190402024c5398a3b062e432c53682c7087a1afc1fc916d0f0a1e1c3c880d11e5e1d7c37981011e4e1dec44a80a5026e2a0c16c840f002613741b2805508b629f48bd8649034d024e0168107044e005408c820106561154046873301260c5c56780b52196049405c84cf1c72219408080ab034e20b442f81cd00f2192441981c90d0a0b241c590e708ce137c87540b994de02ec21e80130faa1d52049d20b065628d451c80b9002610f412e8a2e802b28044f6832d0e66482c00a89fb13fe024c3e281b51c723c5c324888c820f00b40bf81070172024c12a40b9840202e40924107880a04cc0838a6482671014016813302fe148489e878517fa041c51f417f8266046619580db02fe126c00a8225023105fe7978f2d03021b84425413380be00b44f989f7140210fc29292070f0a3cb486090b7030a27aa092c2550026099a083c02d024a08040838a7314020d64163832b0f0e18d43af8a830e0205fc052813314ed041e220802d020e27dc306851d031e290a083c441005a08040838701002605fc052851d0f0e1d7c3f5860d1489063e5fe8784820f110428e8785068e017c016860d020e06145fe920b23e106164f789ed016f0b2c05b41079062041a0bfc5e30dc504960bf8125144229b40d98a66824b05fc0c2818f024a064452e4125832204920c7c191143906160bf844104960b5c9038a2c830328b486d8a2682ff287c53089f30ab6297a092c1b314a5041e3f78a5b10b638d2049c5e50126041c05e9078823327b40eb8a3a822706f433e410f867e4142018c4eb0061041e3968660812b0cac04a40b5816a09f2070c1790ab1005612f801481873d2c43d403189c60d52016c031005a06240c88932806300b401880c301c2062449f83d91281038607081070896030c18684d50dde1dca083c0c3003600b40c48031020e1e1c79a86ab126d041e32e8522818700b4018818901862522071c5ef0a1903860168189006224cc0168189018600c413b40c3805a0624071803101c200b490186db062a006c49f89410ab624d4669816d0185038e018893081c3006c49b40c3a166030a06bc9ff13da20c44fb40cfa3f22672061c1ab1c55016e02d82171af1016e14e8e2280630644016c0e1005a035c4b6402d81c600b401881250a12035c07089550a421e143c38f2f1e5a1d7c79a888b06420844052805b013a2adc1b280cf1365016e07581068063038406b81cf01c6006c01680e101ae00c408980c30952)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6435b40bb816a10647c68594810f0fd404380b4812b04741c44083838a36042038d8280eb0fc406e80b4804b476c05a4019823205dc05d8319004a094c10b82cb02462a2c0a581a31b3a006404a864b00ea0cfc056855480eb01d408c4019804a02ec10b87f501fa020c00c814f024a0c1c3bd81b30e72198c797885102023ee40c64025810600640c78327004a02541838125023208840ba83490e763cd410b88b717c508860128095010600640c78327024a3cfa10bc119040b00b404e40bb81760462096c51308ca0adc4148416816b081405a8187025908467898f090d1a3c52107c4e109d1083628986f484172de44b34205831604b609681931279080e84991f283e70e1c90f838483931cfc2bf81a5090e0ff41c3419f8d16319a0c4c1910105050636c819e81c3052c33c825b2016038205dc189017504fe0b5813e804b0094009808383120462012c013031e009436780830232004c07e812500320c9c05d814f1122431c0d987cd05aa0c143988295028208b4420818d0ca2192c36240258026049400c81c901760094287809d0b92053c152814101fa020c18285d88393004c08c4087a32e021c0e48d4681e7152c07941ed8a02004a0ecc565215a1e5c0ec82b883cf1e9c7ff41df9f4646e20ebc1cf1069074e79f8948839f03b40258f36815f1b7c05740938dbe024a08bd119022d0736020901083973eb41c2804102e107261d98d58810f0efc329407780ee0ac404390c2838339040ef80ee81bb070406e82730471035e78b82870af6035a0e2ce6f1d0210246c341c181ba07041dd83ad1a91070669e83b51d4106f648090550e0d06de1658c3c82430be409041b58cd606ce1968b488363011c81c41af9c8e3ad41198da8835b12c42a884fa8357465432041a7881a365209dc13b032624ca038c07101cd068e17b800104fd029622880a4803b00740cb4125858e006202cc1f100b104762ba857b0c4d035e025838a817b068c05e81870026061406b81870239020604081d4823b049408e824b01fd0476183832b034e0b1c44a8f3f0e7606ac08e8f35059604ac2e68bcf17a23cec09d41ab82fe1cec79a85cd0276157c0d4c6d30265069e2b680ce81af06440c38138817b061c0c8813906ca02f40c380d68347061c0b340bd817a17942288424833b0f8c0208388815b0cfc34080ac8027004c12840838026020a0c7c013135106360098988830b004c53f41818026111a0bfc013149105d600989d682cf004c4fe414f802625820a0c01312e904f60098ad08277004c509413980262962099c013150104b60098a62824b004c534411d802629d208cc013128d04460098442820f004c53841018026273a07fc013145103f600989e481d703ac70540f183ea07a470040ef9cba38bc0ed8e9281d73a1c0ef8e3a80cf019c5c040e389ae14e41fb40e18cb618ea04bc09701de446202bc0c900ad036e35286a70055035e009836881a7004c06580d3032629fa069c0d30326004c2b689fc81a7004c0c98a36819f004c51b40cb8026064c12840b98172228a05dc18b003902e631e877d116a3c1a05ac0131381007600e8019002602ea058c66d01623b9c1dd8eb081630efc8e540af8026196c57b8f128127004c32d84a480ab0a2433b404380260b1c1628af2803b06240c58013003a26644dc89e30ada258200ec0130032007418e817713320b0c3db884113ca18f43e28701035216040578269016226a200ec01313722664161830312c226240098329003900b60c480258026024c0c58025012a00b44dc896100aa0cac12982cb1ee223244eb402d804a024c0c583190172080405a805501290096049818b02461aa43508211003200940db801303161aa4350802512ea0c1402140258126062c05c81771e76009401640938316004c4cc81890026032c0498aef002626a433787b28127004c00c80cb0616190c04980bb849a25d2049c0130126258440e89e4812702e43008177063a08041a78093017609648728125001e435c41c40cb8196149c00c40cb802625844f189e5019612ac4d440cb8642143c45d80b9831601d204ac01313c501d600989890312092c00c40558032004c183804392c226a415e812c805b004c091896113c626a44eb8211057a19bc12787be804b004c4b0834d1351007637b89ce803719ac3ce4019802626e200ac6d901fd004e00c80130036005402180248033004c00c8075126d0066009801905ba01d44a44019805a00642c5805500ea00740c6402580ea08d200cc02500320c0c0f34019812a01d400c809d0a421e1c01287851e5a19cc79a80cb01720472065c075127502e60128075002a0b3484e8930804b01d40124095812a0154293809500ea02e404a852100aa1e14796802d002a0cfc10080e10e021f1402280e30d7502e649d8015005a08042908785067644b43cd409580ea025205ac17702460b2c714800110f102c6100833f0f92091c049c201067e1f247ab81cb02720d7c110408d9812267a03ac01300ea02340c48055012619ac4348732812700540168201063a01540bb801d133a279c4de80b50246151417b8001170d02360c4807500aa02c40a7808c80eb004c049818906421a840bb8015005a015410080b501b6005400e8f2f1e5a01d479d80cf12a102d600a801d133a259443c80eb1359) (ReplayFast.packedGroup 6 0x46608c823883f70b0c3a785790c4d00c606080311ef200640a584c921a6137c25f86810cf211940c881fb025619540db84910056400418585bc83f7004c7f9906b00860c32018c0c10296174415686790d02132401890d309be1d6c7dd8019061606841298ff103f6218a0d0d06b017e189a018c14b055a1a0433c92150ba2132436181710256122c0d086a100621c920d0d06b15f240b2060c14b0a26133415280c109fa0adc80590d30cf21a047bc8f81002e003409681710256174418a86590a92485402f8725089e100a096c4650a26052c80584fd099a0b2c273815f025a001a060c2a5099a052c12882cb212a44ec7ff80c1097e069401240c18cb6140489d90950a263de40d084bd0d8e11ac0608f6483433e0400b85010d42144c0d082e706361c92128c2a5099a144c0a5817103164164128802501623de429782ad0d023e0400b813504f6325417782f10e4a00c47b58549063720ac201425184a20c4430b82c486233de47c3859d055a04d433c831b0e9d094628982511ef23e1c15681351ece1d3a128c573097e12ec33c874f09c20942152c329029613340c58513054a14ec86f83108653052c266851302d21b0c25f86791c7e062c152853b02ba196c1298bd3062e0c4218dc31b062905be165819302ba1d4c14282e1231605ba193c2cb04a60c94266814b036e38a40c9853923160ab40a09166864b133428982cb029604ac86986c3036d0c5636c8314845f08bc49f41dd9a9a134c29a8ecf0232424c1358edb0aea0772190c22302750c7e4de921913590c7600c818b129504ee00c818b0275029605286ca86230c2c18880cf819e24ea18cc84b145903664d280d912f90c3e185830f0d3e0062187c30f03160c4a18ac5010eb50c4e188830b1276092c185893486230654187c30b00310c3674a8e7104e239ea185c457030d02ee05d8f790ac9024e0218092838b3aec0e28d608613196c76b41878032061c05b41c183823842182c4ff20610a7e7748eb304de3b4a139c4d302c20a144ec423986123aba0f6c28d1be5072e3cc8779038b09cc76c41a99fb6027c214419f9d4e353c1398ec6830b387429b8e1882ff0a046b785371ab505de285848102cf151c05680171f01056e653826b198104e609c8d351d0a09e41358e7b20423a5209ccd351ce20a0474241339ab609e47694119823209bc13c8d42823335341408ea4821b144c24c85f70535041e75980b51e0103fe1408eb2817b3a0c69982791cf1020e0e281ed010502b62a4837d08050296182813a8147028c27e8509032d028e7d1807d9d763bc41408d6080b30164270814b09be133425d8f7900b213f40a584cd0a5e13fc16581cb00fa02c42d5825302de0b840fd407d80b213340a582a480b300643fa814b059606440c7825300b23de4361816f055a0b84253811902e2043405e810680b306440c787f50dbe01640a580ff09be138426184bb0d0219e4264851108a207c405286270fea181c2a485b480b31fd40a58e390596064407f818f04a6137c270807d19b602b436f86791f0212ec264851108a2029405180590702091a069c4df09c2034a08cd1f3040614147c641078dbe3aea07fc50302ed034e14f84b8819f093409d40b7819e0464185813b016e157c0c48238816f033c06981890272059c083830b027604cc07f82cb016e0b1c0cf40cf819e059c0c481390232004c2b6818481a7062409c8119002606140bf81a9031204e408c830b027608e42af80d281ff056c07f430b8312093409c4303810e14e46b0830304fa3c22184cd5704e63b3a181cecf0a6a3b62180c2e120750bfe2dc879485fb1154229801885f7121c8c242f9879e3bba044c08b010a022217bcf7b023d0bd632d80b885bb36b46d582771b610b6679b91cd11990b5e6a0826f1a950b567568ecd04e63552169c8870bf21c0a100c2070402031a01eccdf011e073401d8c0500790b3e2898e1a858b083c14d42c383663daa15ec7af02210ae60068388827b25bc0c9813c856b3784739849f1d1d077613c90210b6a38742cf81dd1c9900b600c8513013a00b449d42b182f605e429442a589c221b485a829a853b08fc4b342998082001c1c242979dae3bb41378eb6800f13f400342598a26096486941818756060214ac3ab06dd0a4e1d5836c85230eac1cb41118756044205ac3bd01690a0e21d80b485030eec05a427f877202d213ec3b7016909e61da80b484ef0ecc05a4273876202d2138c3af016909be1d680b484d70efc05a42698b5e02d2127c4c9049d09261248ed0825b1314096412185f60482120c3df048106ae78f81aa806313e401840fd81fa06ca0d1c2e9034506762ba819c809f049c027426781b60e8a132c6d50e0d097e82991fb016109762ba850a84b313f4289881508ca3cdc2d384911f0200340e44255a012119443542519eca2094358424f88ca1a648048145022509266f4849f1e0d09062698fa2847303fc1258138846f449c27d4235830e08be0c58018845b17ac5fb8427097a0ff44374227895e12d420d42258e4a02e2110c465208613ea10bc885226102c605883f7016907b62058bf88367004c00c418f83da140400c418d80023e3484984111c3505de0c3801882eb0e3c05a414f80360272092c61507be20aa091c5dd03e2036c8ab410190fe07c207ec31b01bb)) (q (ReplayFast.packedGroup 6 0x169c8ba80b8860739cc73e826f1cd50bce0c38ea71d3e09dc7584187830e3b1c1388ee6830f09bc13f8ed08147028c0c34095812a061a02cc059030d024e0498186804300840c340318062061a0eec1dd030d0bc6224818685df0c140c3410d821a061a139c273030d05fe0bf8186830b06140c342ed9c7e061a162c2c5030d0b4e169818685370a6c0c34007800e061a14cc299030d0b968338186859f0b3c0c342d985b2061a092c125030d0906120818684b309640c340dd81ba061a166cf69030d0b0e8318186856f23340c342af8eea061a132c265030d083e1078186839f073c0c341f383e6061a0a0c141030d075e0eb8186841b08340c341bd837a061a00ac015030d0a963bc8186851320bc0c3427b902a061a136c81f030d0976852818684b71a7c0c342538c7e061a128c2b7030d08e63b08186845308a40c342318ece061a076c0ed030d082679b818683f720ac0c341f98f26061a0f7d0df030d07ae7f3818683cf144c0c341d9898a061a0e8c4d3030d072e2658186839313f40c341938326061a0e0c4d7030d06de36c8186836b1b540c341b38a2a061a0d1c6dd030d065e2278186832b14ec0c341918a72061a0c5c531030d06262978186830714ac0c3416f89fe061a021c1870a72010a02ac59d00a9056e0c384fd10b104f609e815b1aaa09fc6b3415b816a0a04779413d9d7e35041358eac811b02344de406780ce3f6a09cc537030d04b629a8186804b0fcc0124117830e14dc078c187010e10e418140ef855e07e434a40e3860e060a069c2c7036902ee38c8637016102de0069038815f35bc77c82791dbd02b686b890b0c4d028e28087fa812b11b414d405985fa2e6425685310a2613ec000805881271b6400984cf029612fc156853d10a20bd2010c5130026133c0a585b3110a18543078021097e44ac15684bd0a7a11ac29688028043183c30a80130296133c44285b303161b6433c874f005605cc010829b09e211b42e28b330a520bcc17682e5041205c42a6813503a1008630a860f02e60bf4267819303161b641ce83c9074a05c4298811b1e4a18dc08b8223027627640108e3303de35aa02cc53105fa1b645cc80e30b0a1c940ae81a30cb501262d986150c1e05cc133402980920fea00ec1c101e203ba00cc05b004604f2009c187003214e4009401980260c2c01480190992004c00e814b102a38fc0e780ed0d023de40968f81242a005c018841100be0b3a018c0ed1e6e073c289805f015900a600e85bb02960064266802902d205bc36184bf0d02016442e4029805213340098439003a052c01883031f021a0410840319f1212fc0e585751fc500a600984cd046a00740a5800d0062057c09a8765087200a4021830324423de438f402981d23eec8da81cb1ef21844014898d114e253a018c00d099a08d400981b70062024c485844f0c2e032411181cb1ef20762049c4cd001a00c40214059846241a2021cd610ef202d47844031887248848da83031ef21502009c14b006201dc0098513099a062c15b820d058a14ec34090b5032613fc02c8f810146003409a81f30161004e03b80311f76007411a8197002602dc021816902ba024c0b48753050a0c5c85491a30c4d010e05b80311f7601dc00e814b015e02540b080430fb20a1425390930231025603e81cd012902be11a819700260b2c0b680ae816f00c400e8465099202dc0b4815f00fa124c1cc80d3204202ea05bc4c908ca00740a580b70d86057433890d2816f1324018805f003a16ec0a5807d02e212240e680b68087010c09c40b7823a0e1c05b8f79242a0ab43928681108902de25f80870d0216d2018c03100e713340c3403180e6052c018871d1c7e056a03bc195031101ce11a814b006212fc03980870d0200742da8575052e01dc0ca80b680ef052c25f86150d0216d42ba82350e3a01dc14d86d9032620644ec874b0321068676b86931da101ce039818900e600c438e81b30dbd01ce0b4814b0062007471f819302de01cc035808f039a0682039c07303430a5c36c89d880e7067438c83c48063052c01881690d8500c611a80b702963de401882ad059601cc058801d0326205438c8f790db227640f54073846a052c7bc8031055a0b3489586c710da00743078f870b3a16d48108615110201cc40386b908421b7c0c980c91112259a018cf7900620682056cfad070e02b424041a1816232dc165871904d900c62568681051212cc33f8f790062056e11a818900ef1b7c0098196806314c4307805f003a1b6430a823f006216d40ca81930aee259c3a589d908e900c60a5849301da057c12e8575242a1074116401d8296007402f80310a26133429c8077102a0c9486986790d0242d47c0800d02b61b64835415b81620724040c15b16a101de00e80310db200740188539031601dc266851300be052c32d9175010205748258327053612fc173831709e211ac35782fb1032064606680c1804608ba040c65b059600740188539031613340a5817120b202c4188881080ef064c018c01d0032004c03b865b0fea00c203bc0130fce00c60c886de803b030401882cb059a00740188169059603047dd80130cb6079c3d384c9061618940d088630b7a021c824854b04b60cfc7bc8076806300c406080190026196c129917502960c2c0fd8851055a02ac0408f790406) (ReplayFast.packedGroup 6 0xec1528033019a01242158eb102b602243488eb882b7062c75d408982aa00ec036815d095a042c0c9808f0b4601cc0f381950e4a4524360809b1d2e181c1ca808905d608ea024c0330076055411a819300e6079c25f829b058a168427084f11032032488c808f00922e620a2c073032604fc1528ea6827f01cc21c803300fd033606380cd01360b0a076c4bf0b36079c0764131801e005c04740ad89e202b2094c2711e11048e735827f1d0d03de03b803080fb00cc310405180a2167403e85b480ff1094060407d80fa05a40ae8fc880fb15dc2b980510b3a004c039807d10fa01fc0c9815f02ae46048c9820d0c1e1d2c105407f802612642b9857723ae2ed47e4807303260544106860f0dfe08f44b3407d80e615d40da807c80a301cc0f3805101ee01fc2a38fc902ae03b4162407f81ee00c4019807303ce050409181b5032a083c16284e30972055c3a78473116201fa091c0f700a200c40918fe300e605040c980f7006200cc0f384bf0972410c0ab8155041e11ac3078657050a22c484985c510320a7c0cf802b0b3e08bc2038cb2824701cc0a08e390066079c2d882c901b6055c0aa814907de048c25c904309ea083c23582fb0c1e00ac45885c48247079c258874f050a3c5c0808f9481ef014403981e702a20b1425f859b01db06d41644051806201cc0a582cb00420b12018c07304a205040da803100a203b410480f704520bb42cd814b21cd03de03981e70b3a0f2400990e704a903b6018807302820144128860f036a064c11a815102560bb41e4801300aa24c449b87ef01da229c18f40f58432279a076c46503ce1ce479788970631014603981e7024a03b40a8812b0fc64022018c073006204940ae80b0806300c4232805104a206d40398141024603dc0aa80f4824701cc0f381572012169c87382cb1fe503de018857f091a119402881c900e6079c0b88149028a12dc07b80011f2a0134127817b000e13ec1cd8401005619340df411f8392001c040800f0f3d03de23280730062123407b410d8bee40b2018c46500a201cc01982090472073c0af815d00620bc47bc815b205900c6104815d08ca0144039810d02520e740408030821b08240a8846500a201cc0f390090b4e05740af81cf047203b40a081c9002e05ec7c0837901b61c94200802b01c2056c08f902c820305bc0bd8f48817f01cc0f38155074a12ea056c1e7216a04fa028c07305360554043403380e602fc0aa80330c2a0e941624033821a01cc05f81010282014403b8193046a048c1f680ad0066177c06740338316022c2e3803300e6057409280db0262196c86b81df005616fc11241df83ce038461c83c4826306d4045807302ba04940f3813108d604fc33c81de8263049430c86570261077e3578685050a18e410d9166815b02fc039815d020204940288123011604340aa814103ce07ec10685bd03be00ac2f680d70c7230e4056831722cd02b605683c483bf01dc0c985df03be096c4b341df8bbe08d4039814100ee02fc0ae8101024a01440aa820d03be15f4142832303ce06542728123021a171c019887d10c605342948207204a0f120efc5791ed5049623282e4824702fc0aa807303ce048c34481948247043405f815500e6079c00981b520960b22086c0bf02aa01cc0a0805103ce0434804820d097e1854182410d80e6040489985a70b360bca080c0bf02aa01cc02885c703ce01042bd81eb032a185401980f5083e0e2c26085e5082612fc39481230b520f1207ac2ed01ea09ea05fc07300a2079c05f8101021a021c04081250392119402f841b03be37f2092c073232a43bc0e6805f044d04360f3861504a207ec4654101817e01cc02881e7020218541e4812504a2083c14d84b91e2e05240a582f701dd040605f857b00e601442e381e7010e3f5c1ce80db021a062c019810103be0e2c23284fb0b7e00ac0f18171097a04ac33c82f7017640b20f1c46500e6079c0a8814b07520b642fb919d210e40b20efc07303ce003c0e684af046d043603980bf00a2079c1288195041e07ec1868f1701ef05c40a5810d205902fe0c98073016218540288077046a01f42d883ef019e0d7c05f80d780e6052c33c820c817f126442b405180ee064c11a807303ce05a40af81570282014418880bf0c2a15c413682af041a0b147b59021073a1eac07b835f019a035a07bc20d058a0e743d581e7055e16ec433863905a20c5c143821d01af08bc42980d7081234140f18d7e81af39240f18d42817f01cc0b4815700a20c440f380b1010e15ec1ce80db017e0ddc0f886e9020102fe039816902ae014418880b10af6036c043814102be01dc0c9823503ce02fc165849901ae033443385ed116603dc27685bf0b820bec10491930716458c122896681af079c1af831708d60c5412b84bd21ce082406b40bf80e605a40ab8051062202c42bd80db010e05040af8077032608d40f382d101c20d7c276802b017e033419185c1041203dc1c591632052259a028c15702be05a403b819300e6004c0ef8081010e02c40a081e7064a072413d84650412098410985a70c9a014424343258162021c8779195001a17948b185e712cd077e039816903ce1854304825103f6077c03e431b9dda35741408eb6862b079c8cc4311910a3f5a186c04b1f21026606680991e550c2e0f38486860b))) (q (q (ReplayFast.packedGroup 6 0x23c013828b040e02448a780371bd2373471080630206002a01bc0370d26374a01bc589006a1a4c6f7403580c60412004c00500020554039819300320bb40ce816902ba126c0048e3b1b8637847398e870cce040c03185890516033a005d02f033200dc0054009800a055403981690026199c71d40058326000400c816900e600140048e728033010403683cb011d002602081e70012023c439806d033a1cfc0d0400983d20f82002c00102aa05a4039838d05da067400280351bc10016000815500e60e34176819d0b2e01940ae849b000a0024148909303d2076c7104009851a070c3a887130286040c450400580020554039838d05da06740b481e51d0d00060aa8169032601cc02480010322002401f8039000a09c46f9828d1d0e185c3088f431d123a2c06f8da6800b00e4039816902aa0014004803f00fe000402c828d17e62fc400c8de480b300e4039816902aa0014004803f00fe000462a8c53003239ca01cc03f001200040c8804902aa05a40ae807309360f4404a8529012200e46f2828d1ce500e60cd80650b2e0a443a681ed1b86378401c81030dcd00fe0008191000a01cc72c401983120062004c001032200140398e5900e600040c88155001237ca00cc0ad0e4900260cd800103220014024807302ba05a40c9849b00c200fc0098dd5003201644d28f43001203544a940598c223d0c11f8e5712f900fe030819b000201240aa816902ba01cc24d83d107d2025429480910032370c0f48dcc803300e43fe4001800a01240aa816902ba064c039849b0066000403380191dd2393c6e58de7079a00fc2b480611d52008c04c401980ce00040198005009205540ae80730936016404480191ba237b478580610ad2101c04c401980e605740aa8049000a00cc033808902d200646f08093085a37941d2803583d237a200cc073032608d40ae8049000a00cc0338059011200640308591033610140118407012e44646e78db3012200e408182330dce1c8c0e34019893601cc0c9823502ba0124002803300ce022c02c808900c216440428169013600d40b78819035202fc00c409b8b2208cc21881c70ed6044201ac061006a025c6cd8db30ad2026201ac0350ac615bc2b485671b66388c78080e9121641e4853403580c202646ba8d9b006a03a4149822b0e41026601c8103206a0a4a02cc06700660014024815d00e60164044cdc11caa00e42b4840705261d1c3b4818080b300040aa816900e60164745828d1bd90166039816902aa001403f828b00ce0ac40428001006601240ae8125032602242188099013e039c0b98059074a03b4162405980e6085c01981e70c3a062c02c8266813303ec1d280188113024c1468dc301123a22049cdbd1bd6022601c8569080e0af4149407fa3660a341478df080cf0004002804900e605740aa81690326079c24d80130d123d0c0ca803f04fe09bc03f80890126019c04c80ed030d02661d290b5231a1bec09140939ca60e9472540899e060e9476a407f9b620e946d54067846610c411f8ada807f393c7758dcb1bce0f346d680610b22040c1198727028500060008073000a05540b4819300ce3ccc01f801880cf0e9430782c4807f00cc0aa8235032601cc0f380d100fe00ec88c80cd02de0b0c40c82a909f244ac04484ba8033368c004cda703d236c2000c07302aa064c098821702f6003c0a08033000a05740928169046a00fc0c5860f07da000400482c30032019c06680990552022417a400981360ffc00c400182f60504092800101360022000c0010282079c27d872508d648c405c403f858a0f5c3134009802e003c0f384e3013e44ac2e180a1032a1b04303823b06020bac0be916703710016039815d024a05540b4819300d6199c009814d056214a400287b10b4a0024019803f07ae17ec31380930cf200ac02c809b07fe030200cc223003100fe0098073058a183c5cc400980e6055433382fd002500160ae807302aa199c0a680130a520244158828b009205a424d80051ba23a2c6f68039020600241e884bf1daa16a4031803e801301cc24d80331dd63c2c2b4840705261d0c387814300c6002476a400580e60554333800500260f44019800987ae1882002c07302aa199c0ae814d002614a4158828b00d601240928169046a01dc0c9849b097e0a6c3318c470b520a8c150867908b613cc00480051ce6370c031858f020b040c067d0030521002610380cf21320e4c4ec865b1bdd0016103809100d6001403180cf21320e4c4ec8308800b0a2c01f8dc90b1e0a443a687511ec61c4c0a18009000a04140858dbf0ade0a5408a8dd308f61ed43b785790c5e0bfc6e741159b7e18f41318285126d042e3f083ed0322375201fc0390206050c38887130e1a1b9c3a881150a8606641488e19007e3b5a024c15502d20574039849b1cd6378c6e28103027e0514333801302163a7c02480631d6a050c2c787130ea20a42024c1451bb60122085c07302aa0514333801302160f5c1e88ddb00f9051603981691cd60784723413f9bc60a2c14686671c8d042e03981691cd6064c08583d10026463424c8e1703b6391a085c04902aa01cc0b48e6b02ba08d40c980331d4e04fc036803b019a10ac75886911d7212b4085814503ca391a0a2c53d09320a8c0a6850c809301cc63981691cd631c411a8193028a) (ReplayFast.packedGroup 6 0x1dc17e800300620acc0c981c1028208d44a5893b065a00a2001c19305fa07040a0823503ce01dc00180310012094c0fd802100ce24ec2a7802983a6250a004c2fd0382001402583ef073a00240378029036a215a014c2fd00060704002804b07de0e74004806f0052064c0198235005e215c30780ef047e242c8378fe120f100be17e80030382001402583ef073a002403780290b6216cc0c9803300ee0d1442b860f01de4644485906f1c720c5c013837116ea21c2004c2fd0382001402583ef073a01dc00180310b6216cc01980210122035c271800903aa215a014c2fd0382001402583ef073a01dc00180310b6216cc0a0803303ce01141fd8029024e00bc07080210122138c00481d501dd00be17e802e808b064c0e082fd000a012c1f7839d00ee00cc0a5806f00da0114077406d845e020c033c2c7057e267a025c0030b660bf403b8031000a07041c58f17001a07340a5802f80de03ba001c00505fa07040f380870162000c0b8814b095e00bc033804b009a0432033c2fd010e12dc058857f0171012e17e807700620e2a017c1c105fa001404384af1fae02c40f3837706ea20b406d81008007070417e8005010e02c40a081e7000613c427984f508d612b417d80b8800700140e082fd0162012c0a88087073a3f5c01981e7000605bc1ba80db0202009c08d8179083a08b405d806f2059000e0e0815103ce12f400282fd016201dc018804b010e0e741c5802f00ea0bf40198627031600140e080b100ee00c478b806d010e064c0ff800319221c9474b822f0816019a03ac2fd00f901b62bf82fd0d7a06943188f6b05b605043414067802a361403380151b1d019e00a816903fa340a00ac07303a207040c9816b025a05640b68139002a020403390c3051201b2033c06700e90206120808880db070404080730f5a0274156801b0279019e7d18066802b04e40b6816b0326070403980150fa601b48fd90c30c5101b609c812d00da07040ee8efd04f235c2036c1c103a205b409681390232424c13940538d0e1684341833f22a9013e34385a10d0618e4153401582da026400a819700e607448ba86ed03820e8432d819302b204e408c909310761cfc02782030156053c7728eff04f235ca00ac1c103a201cc04c819701ba03f42f081ef002a0b8c170913b00a60e8437680cb02b205b41558073013a07040e8814f02762504036821502ea424c0c24099832e094c0da825b02d605b403981c1032601dc0de8099013607bc4b3409b8382074408c865b212620ec39f857f009e3dac10182e104b902660cb819304a607040e881b500e606f404e8077046a05840b6816b03661f4c03381190aea424c169828501320aec49d409993b225040ba8e76812f119c31882b6812b2d4466080b518e102460f381cb032902268fd811880cf0244033808904f235a2048cef51d9e09f46ab408984ee019a042d0550c4901fe0c781b71009014e048807f010a09e4774805301110246029807f1d9604cc044c139015d0216029807f1aa604cc09c8d6e80ff04b40c88f0e80a7014c03f8089027202147744089832201fa042c36501fe356a03fc05300fe05fc77c407f825a3c3a029c07f010a014c0448f0080a70214048807f012a014c8fd8f87001a46d4167841101ed0216048819700fe3af42ce80990109024603f8095010a014c0488ebd0b3a025c04cceab03f203fa04bc61b1d85024641b81e7012207cc007800d1f020d742a38383090e075a04accd518f615d41f5408580fe34fc8108d6280ff01fc69f80851ab5024e2bf842f070e003c006883706ba0c2a045c5a7218602447c0800d03e5021604281d9212616b47bc8242810b02142418d6b12021a34372407f811601fa048c1771f59022e2d6808901161eb4283408b84d60224774805303ce06340fb8e22810b3e0c04283a0811301cc0e881f91f0602162a382b88103074403983a680ff09ac2d68107025a3aaa036c2d505ae0a0413c8ea280cf3b6c1358d4c80cb3bc46b082791db1018e0bc8469083901860e4816f1e3d016602c861500c1016609c819100c60164002905280b301640584063832200cc8fd4061832204e417982c1022d016602c80b71f0d016601f883700be11940f381c9010213ec0b383870a16003408f403f9f460e0c16f83850a8e06ec0434039850608ba01bc2c7160500060058253009200ec58d80370c1e000404e8039007e0e4411f8ec701f6395c4c240378016094c0b7819503ce00dc01c803f1db101260b78425084618542758194807f09bc005815505f2166c07985b48073002c74f8ebb0c1e1854212803b01f22c6c1c8823f1d4e06bc0538da8806f05bc01b819509d60b3407c809c806f1854906809c80030004005c19f001634ec1378d46806b05a40aa82b48017067c13c82811d3d0026015824702110016039819302aa000400c82ed097e0a6c04a84f309ea11ac0028009001600d42948e4b07c2199c62382a3040e1a4c8a78ed6806b002c002800102aa01cc0c980190026199c725400b80120014000815500e6064c00c82ed033a002c01a90931ca607d46fd4035893601cc0ae81550002064c00c82ed033a0014004800b1b82377c7298589057e00d2005c00902aa01cc0c9800100320a6c23584f509e612fc176819d012a01040ae849b04ea01ac3338c470546)) (q (ReplayFast.packedGroup 6 0x272000c193000a00240038003040a00040da894a8003002c004800d063a00040e08b3d165e0bf40d9819504b6000c06c82d31ff216cc08e87a0801b01dc4b2825b22e1002e004800b12ca096c125894e80173cbc39c8009060e173a004c003040a01dc49d4007860e034a002c005000608144a4400580020bf40e0807703de028c09d824d00590006000812d0002001430b8197032600247c6908f000d00260018001000a47ec30b861b032608140cb822f0326071475d8f0f00ae069a002c0030002065c0029053106e010a002c001001206440028ed88013002407880030002065c02083870afe03cc0104009861e0002002c1291d750006001800923f6021400a800502d2000c000800923f602c4005800d11661eb48c3400da3f6179482a86208017016400680b0801300140b4801500ca00540028169010e002c0af80010c2a003c2f58009212601343ff8398801f05a4005800d9f1a0022002c077000900260c9800780b60c82002c0150006002412f80150012002c0ae830305e6001c2cf8004800f0054004800b02aa0c0c0c9800f000e00540c9800100120bcc02480390606166c2da8571004600da004c007000600540c98009001a3e3401c8011010e010416f8387011e01742bf806b183200740758263132500467c6889f203e167c077400d8012000c00a8001001a00440c9809d03260104047806b00d2094c1e287190e520c5c2f280c304d20922008c00d002a064c020808f00d601a40048003013a400401a800f855a019a006c015000208c412980090006064c04e808700ca185480f859f0b36064c0779093009a1c64054906f025645c40be81711f3204dc03380f501c60232004c0150006064c00c90c3204202e482c90ab02e1001e00380090006430c00a90211f2d00260038003002a064c04e80010012094c006901f0b36167c2cc82f902aa019430a82ef1e8236b411f8012801b00540018193013a001c0048253010e01040aa815d011e0be4035868701e648541c480970d061684778818300be003420d8620801b11fc6c94009802a000c0048087008205540ae838705f20a6407981b5041d002600a8193000640e480f800f001a07342cd859f0b320044132810f01ca004c6d64007800600540c9809d04be0bcc005830302aa057417c859b000b16d42b9807f1f92125414b82c70189000600a80070076000c0c98205002e001400080091982329c13b8c8c8013001c002803b00020bcc030902b0012064c0018205082a007c8f1825302d2055400d8201007a189c31081630306014c24380b88037001c0b48001000a064c00182f32056027401d80091d52105400f806b04a6055416e88a50cd6017c0128183083a121c00d40258c3a3c54029804e803f064c047401b88ce02e43c086208013000c002800105e6001c01d873f07123c7c2a5854704a61a0c0b480b88003001c01d8005032600248da8001000e00ec0c98003040a005a004c0070076000c0c982050012005e064808e8013001c0018253002e05740044017800e055403b819300060274002800700762c6c0b482ad00ce0ad2009c19324022292004c09702c9001e0c98003000a02740038253010e0814004860f002602cc00b80d101d201c489789310036431c4a54017800a001c00980b30006021c00481a30326002c04e8253008e46d400b859b0b3e017c023818300c6009c03d8157028e006c03380bc802f0014005901f010d004e0018005010e001c004860f00be068c0c9800b2056011c8da8575040a478c67a80c7003e05cc009802b08ce060c08940138b3e0a72004c00500c9001e00581b1010d00160018193040a00140c98842800b000c0c98205000a064c0648f82800b1794001905523f61882001c1e700e6000c004800702de065c0fd81a3000a017c01890930026005c0238415016646d40978117004e01e48c34017802600240018007032e079c03981fb034600c484980330445004e03980030326001c0cb8033001208d40f3800503f6068c01880132126005a009c1e703f6064c02391e3236a0e2483e8116800f08d40048003000e004c12d81ab00ee064c4b340138012000c003842f1f4601cc009838310fa00fc010c1910421005e02d813a800f005c128800704b60c4a003c01700ee000c00381930026252c49c80a51275005e0d181910061001e03981c908ca00240018f8d0026064c0f38121000e0adc0eb81510a8e12ec80582611f02022c06482e7043d001e0f38465039204841288f8d20b215fc003878d001e087c17382e908f2024c11081ad04b1002600180730012001402180168013001400b80730006186c0e280030326005c11a81971f1203242ce861700ee00248f281930c2201548c1830f114e46c2004c01700ee01cc00182351f123b740048013026a0b440b840178012000c03981930282005c002807700a2196c4ec831a802f01cc00280b0801301cc092812b0392119424780030026079c00482550fc618c42cd83630d0900260e4807308ca123c09280030026079c00b8009000a1a841b1809509f6054443a912a802f0494176815300490026039812502560724232848f0f4e000c00981e720963e0404a80b1002e052434c819704c23fd4413872480070bf40018157000a0704188803300120c540da82fd0c4e188c2d9889a8013) (ReplayFast.packedGroup 0 0x80030326))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28415 : (runProg 6 (evenMask 217) (s28415,get4 s28415 0) p28415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h44 h46 h47 h60 h64 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s28415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4017 u8 8) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z5072 u14 14) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z6360,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),Z7498,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4250 u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1355,(R Z5186 u14 14),Z1355,Z1355⟩,⟨Z2171,Z6560,Z2171,Z2171⟩,⟨Z3045,Z7707,Z3045,Z3045⟩⟩,⟨⟨(R Z402 u88 88),Z4556,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z6712 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,(R Z7818 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4816 u8 8),Z722,Z722⟩,⟨Z1757,Z6062,Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6982,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4123 u14 14) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R Z5106 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,Z6410,Z1971,Z1971⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7546 u44 44),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4362,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,(R Z5257 u79 79),Z1401,Z1401⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6598 u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7735,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z496 76),Z4675,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1536 93),(R Z5767 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z6812,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3498,(R Z7852 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4839 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z6108,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),Z7091,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u88 88),(R Z5129 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z6444,Z2041,Z2041⟩,⟨(R u60 Z2958 60),Z7585,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z291,Z4418,Z291,Z291⟩,⟨(R u20 Z1424 20),Z5441,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2240,(R Z6630 u44 44),Z2240,Z2240⟩,⟨Z3242,(R Z7758 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4760 u8 8) u14 14) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1592 93),Z5986,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z6846,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620⟩,⟨⟨Z934,(R Z4863 u8 8),Z934,Z934⟩,⟨(R Z1839 u44 44),Z6156,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2714 113),(R Z7220 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4187 u14 14),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,(R (R Z5149 u14 14) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2090 45),Z6520,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),Z7625,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z329,Z4488,Z329,Z329⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6668,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z7792,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z4779 u8 8) u79 79),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6018,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4893 u8 8),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1859,Z6216,Z1859,Z1859⟩,⟨(R u120 Z2774 120),(R Z7346 u44 44),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4027 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1083 93),(R Z5091 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z6374 u44 44),Z1937,Z1937⟩,⟨(R u120 Z2867 120),Z7514,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z180,Z4318,Z180,Z180⟩,⟨Z1359,(R Z5210 u79 79),Z1359,Z1359⟩,⟨Z2180,Z6570,Z2180,Z2180⟩,⟨(R Z3049 u124 124),(R Z7713 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4588,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),(R Z5725 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6773,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3390,(R (R Z7822 u44 44) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4821 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1762,Z6072,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z6994 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4133 u14 14),Z35,Z35⟩,⟨(R Z1147 u88 88),(R Z5110 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6418,Z1975,Z1975⟩,⟨Z2893,(R Z7550 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4372,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1408,(R Z5267 u79 79),Z1408,Z1408⟩,⟨Z2224,(R Z6604 u44 44),Z2224,Z2224⟩,⟨Z3158,Z7742,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z500 76),Z4703,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1555 29),Z5875,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z6829,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3505⟩,⟨⟨Z883,(R Z4844 u8 8),Z883,Z883⟩,⟨(R Z1817 u103 103),Z6126,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R Z7130 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4160 u14 14) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),(R Z5133 u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2067,Z6496,Z2067,Z2067⟩,⟨Z2978,(R Z7596 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z295,Z4426,Z295,Z295⟩,⟨Z1440,(R Z5465 u103 103),Z1440,Z1440⟩,⟨(R u76 Z2272 76),(R Z6644 u44 44),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3260,Z7770,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4766 u8 8) u14 14),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5994,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨Z979,(R Z4875 u8 8),Z979,Z979⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨Z2742,(R Z7258 u44 44),Z2742,Z2742⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1329,(R Z5160 u14 14),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z6534,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3004 60),Z7689,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4512,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1488 93),(R Z5543 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6678,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R Z7798 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4800 u8 8),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1729,(R Z6026 u64 64),Z1729,Z1729⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩,⟨⟨(R u20 Z998 20),(R (R Z5058 u14 14) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1863,Z6244,Z1863,Z1863⟩,⟨Z2779,(R Z7377 u44 44),Z2779,Z2779⟩,(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),(R Z5096 u14 14),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1951,Z6384,Z1951,Z1951⟩,⟨(R u120 Z2872 120),Z7519,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z194,Z4333,Z194,Z194⟩,⟨Z1370,(R Z5223 u79 79),Z1370,Z1370⟩,⟨Z2184,Z6578,Z2184,Z2184⟩,⟨(R u60 Z3061 60),Z7718,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4620,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1528 93),(R Z5731 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,(R Z6799 u44 44),Z2381,Z2381⟩,⟨Z3424,(R Z7830 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4827 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1786,Z6082,Z1786,Z1786⟩,⟨(R u49 Z2588 49),(R Z7017 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1158 24),(R Z5116 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,Z6426,Z1987,Z1987⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z282,Z4384,Z282,Z282⟩,⟨Z1412,(R (R Z5287 u79 79) u103 103),Z1412,Z1412⟩,⟨Z2231,Z6612,Z2231,Z2231⟩,⟨Z3205,(R Z7748 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z504,(R (R (R Z4751 u8 8) u14 14) u79 79),Z504,Z504⟩,⟨(R u29 Z1566 29),Z5960,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2477 80),Z6834,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3575⟩,⟨⟨Z908,(R Z4850 u8 8),Z908,Z908⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u120 Z2660 120),(R Z7152 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4167 u14 14),Z88,Z88⟩,⟨(R u29 Z1255 29),(R Z5139 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2072 120),Z6504,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2990,(R Z7611 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z300,Z4447,Z300,Z300⟩,⟨(R (R Z1461 u84 84) u124 124),Z5476,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2279,(R (R Z6652 u44 44) u64 64),Z2279,Z2279⟩,⟨Z3293,(R Z7776 u44 44),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4771 u8 8) u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u80 Z1651 80),(R Z6002 u44 44),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3647⟩,⟨⟨(R Z983 u84 84),(R (R Z4881 u8 8) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1851,Z6192,Z1851,Z1851⟩,⟨(R u120 Z2762 120),(R Z7274 u44 44),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4210 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,(R (R Z5167 u14 14) u103 103),Z1342,Z1342⟩,⟨Z2136,(R Z6542 u44 44),Z2136,Z2136⟩,⟨Z3011,(R Z7696 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z381 80),Z4531,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1492 93),Z5601,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z6686 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R (R Z7802 u44 44) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4805 u8 8) u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z6882 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5062 u14 14) u79 79),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1867,(R Z6266 u44 44),Z1867,Z1867⟩,⟨Z2801,(R Z7381 u44 44),Z2801,Z2801⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z5102 u14 14),Z1127,Z1127⟩,⟨Z1963,(R Z6398 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2880 120),(R Z7532 u44 44),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4340 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,(R Z5230 u79 79),Z1388,Z1388⟩,⟨Z2188,Z6588,Z2188,Z2188⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7731 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4648 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1532 93),(R Z5753 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6805 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3463,(R Z7841 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4833 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,⟨(R u113 Z2602 113),(R Z7035 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4143 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z5125 u14 14),Z1193,Z1193⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z7578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z287,Z4396,Z287,Z287⟩,⟨(R u60 Z1417 60),(R Z5423 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6620,Z2236,Z2236⟩,⟨Z3209,(R Z7752 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z524,(R (R Z4756 u8 8) u14 14),Z524,Z524⟩,⟨(R u93 Z1580 93),Z5974,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2481 80),Z6840,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3614⟩,⟨⟨(R Z930 u84 84),(R Z4854 u8 8),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,Z6146,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z7169 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4182 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z5143 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2078 u103 103),Z6512,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2994 u124 124),(R (R Z7617 u44 44) u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z320,Z4468,Z320,Z320⟩,⟨(R u29 Z1472 29),Z5521,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2289 u124 124),Z6660,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u120 Z3304 120),(R (R Z7781 u44 44) u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z4775 u8 8) u79 79),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6863 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3661⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4887 u8 8),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1855,(R Z6208 u44 44),Z1855,Z1855⟩,⟨Z2770,(R Z7291 u64 64),Z2770,Z2770⟩,(R (R Z3982 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4224 u79 79) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,(R Z5178 u14 14),Z1350,Z1350⟩,⟨(R (R Z2158 u44 44) u46 46),Z6550,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3041,Z7703,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z390 80),Z4548,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1496 93),Z5645,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z7811 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4812 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1752,Z6050,Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R Z6952 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5066 u14 14) u79 79),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u45 Z1873 45),Z6278,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2815 120),Z7492,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4019 u8 8) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R Z5088 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z6362,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,(R Z7500 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z174,(R Z4252 u79 79),Z174,Z174⟩,⟨Z1356,(R Z5192 u14 14),Z1356,Z1356⟩,⟨Z2176,Z6564,Z2176,Z2176⟩,⟨(R Z3046 u124 124),Z7710,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4557 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z5717 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R Z6724 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,(R Z7819 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4817 u8 8),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1759,Z6064,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6984,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4124 u14 14) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R (R Z5107 u14 14) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,Z6412,Z1972,Z1972⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7547 u44 44),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z244,Z4364,Z244,Z244⟩,⟨Z1404,(R (R Z5260 u79 79) u103 103),Z1404,Z1404⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6599 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7739,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),Z4687,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1552,Z5845,Z1552,Z1552⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6813,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4840 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),Z6114,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7100 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),(R (R Z5130 u14 14) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2051 u56 56),(R Z6446 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 Z2959 60),Z7586,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z292,Z4420,Z292,Z292⟩,⟨(R u60 Z1426 60),(R Z5456 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R Z6632 u44 44),Z2241,Z2241⟩,⟨Z3245,(R Z7762 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4761 u8 8) u14 14),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1594 93),Z5988,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),(R Z6847 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3632⟩,⟨⟨Z936,(R Z4867 u8 8),Z936,Z936⟩,⟨(R Z1843 u44 44),Z6160,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2719 113),(R Z7241 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4188 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,(R Z5152 u14 14),Z1322,Z1322⟩,⟨Z2107,Z6524,Z2107,Z2107⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z332,Z4491,Z332,Z332⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6672 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R Z7795 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4782 u8 8) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6020,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,Z3677⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4896 u8 8),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1860,Z6218,Z1860,Z1860⟩,⟨(R u120 Z2775 120),(R Z7355 u44 44),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R Z5093 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,(R Z6376 u44 44),Z1940,Z1940⟩,⟨(R u120 Z2868 120),(R Z7515 u44 44),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4320,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1360,(R Z5213 u79 79),Z1360,Z1360⟩,⟨Z2181,Z6572,Z2181,Z2181⟩,⟨(R Z3050 u124 124),(R Z7714 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z455,(R Z4590 u103 103),Z455,Z455⟩,⟨(R u29 Z1507 29),(R Z5726 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3412,(R Z7823 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4824 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1763,(R Z6074 u44 44),Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z7009 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4134 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z5113 u14 14),Z1148,Z1148⟩,⟨Z1976,Z6420,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z276,Z4374,Z276,Z276⟩,⟨Z1409,(R (R Z5269 u79 79) u103 103),Z1409,Z1409⟩,⟨Z2225,Z6606,Z2225,Z2225⟩,⟨(R (R Z3181 u46 46) u64 64),Z7743,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4707,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1556 29),Z5954,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2471 80),Z6830,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3506⟩,⟨⟨(R u20 Z894 20),(R Z4847 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1818,Z6128,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z7138 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5136 u14 14),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u120 Z2068 120),Z6498,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2979,(R Z7598 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z296,Z4432,Z296,Z296⟩,⟨(R u76 Z1442 76),(R Z5473 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2273,(R Z6648 u44 44),Z2273,Z2273⟩,⟨Z3261,Z7771,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4767 u8 8) u14 14),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u80 Z1638 80),Z5996,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨Z980,(R (R Z4876 u8 8) u103 103),Z980,Z980⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,⟨Z2752,(R Z7265 u44 44),Z2752,Z2752⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4200 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1333,(R Z5163 u14 14),Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z6536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3005 60),(R Z7690 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4518,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1489 93),(R Z5559 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z7799 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4801 u8 8),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1730,(R Z6028 u64 64),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6875,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3696⟩,⟨⟨(R u20 Z999 20),(R (R Z5059 u14 14) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1864,Z6252,Z1864,Z1864⟩,⟨Z2780,(R Z7378 u44 44),Z2780,Z2780⟩,(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4043 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1107 24),(R Z5097 u14 14),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1956,Z6386,Z1956,Z1956⟩,⟨(R u120 Z2874 120),Z7520,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4334,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R Z5224 u79 79),Z1380,Z1380⟩,⟨Z2185,Z6580,Z2185,Z2185⟩,⟨(R u60 Z3067 60),Z7720,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4624 u103 103),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1529 93),Z5733,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6800,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R (R Z7831 u44 44) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4830 u8 8) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1787,Z6084,Z1787,Z1787⟩,⟨(R u49 Z2589 49),(R Z7019 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4139 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z5118 u14 14),Z1167,Z1167⟩,⟨Z1990,Z6428,Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z7558,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,Z4388,Z283,Z283⟩,⟨Z1413,(R Z5293 u79 79),Z1413,Z1413⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,⟨Z3206,(R Z7749 u44 44),Z3206,Z3206⟩⟩,⟨⟨Z505,(R (R Z4753 u8 8) u14 14),Z505,Z505⟩,⟨(R u29 Z1567 29),Z5962,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2478,Z6837,Z2478,Z2478⟩,Z3591⟩,⟨⟨Z926,(R (R Z4851 u8 8) u103 103),Z926,Z926⟩,⟨Z1824,Z6136,Z1824,Z1824⟩,⟨(R u120 Z2666 120),(R Z7153 u44 44),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),(R (R Z5140 u14 14) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2073 120),(R Z6506 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2991,(R Z7612 u44 44),Z2991,Z2991⟩⟩,⟨⟨Z314,Z4463,Z314,Z314⟩,⟨(R u29 Z1468 29),Z5480,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2281 76),Z6654,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3294,(R Z7777 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4772 u8 8) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1654 u88 88),(R Z6004 u44 44),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6858,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩,⟨⟨(R Z984 u84 84),(R (R Z4882 u8 8) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1852,Z6198,Z1852,Z1852⟩,⟨(R u120 Z2763 120),(R Z7275 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4212 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R (R Z5171 u14 14) u103 103),Z1344,Z1344⟩,⟨Z2145,(R Z6544 u44 44),Z2145,Z2145⟩,⟨Z3018,(R Z7698 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z384 80),Z4535,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1493 93),Z5603,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z6688 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩,⟨⟨Z618,(R Z4807 u8 8),Z618,Z618⟩,⟨Z1749,Z6036,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6883 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨(R u20 Z1003 20),(R (R Z5063 u14 14) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1868,(R Z6268 u44 44),Z1868,Z1868⟩,⟨Z2803,(R (R Z7382 u44 44) u64 64),Z2803,Z2803⟩,(R Z4005 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4047 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,(R Z5103 u14 14),Z1139,Z1139⟩,⟨Z1967,(R Z6400 u64 64),Z1967,Z1967⟩,⟨(R u120 Z2883 120),Z7533,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1394,(R Z5234 u79 79),Z1394,Z1394⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7732 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z488 76),Z4651,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),Z5754,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6807,Z2435,Z2435⟩,⟨Z3465,(R Z7842 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4836 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z6092,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z7046 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u88 88),(R Z5126 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2031,Z6436,Z2031,Z2031⟩,⟨Z2942,(R Z7581 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z288,Z4400,Z288,Z288⟩,⟨(R u20 Z1418 20),Z5432,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,Z6624,Z2237,Z2237⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7753 u44 44) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4757 u8 8) u14 14),Z525,Z525⟩,⟨(R u93 Z1581 93),Z5976,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,(R Z6841 u44 44),Z2482,Z2482⟩,Z3615⟩,⟨⟨(R Z931 u84 84),(R Z4857 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨(R u49 Z2687 49),(R Z7171 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4183 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),(R Z5146 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6514,Z2083,Z2083⟩,⟨(R Z2995 u124 124),Z7618,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4470,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1475 29),(R Z5524 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6662,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3305 120),(R Z7786 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4776 u8 8) u79 79) u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6012,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6864 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩,⟨⟨(R u20 Z991 20),(R Z4888 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1856,Z6210,Z1856,Z1856⟩,⟨(R u120 Z2771 120),(R Z7313 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R Z3983 u8 8) u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4228 u79 79),Z139,Z139⟩,⟨Z1352,(R Z5181 u14 14),Z1352,Z1352⟩,⟨(R (R Z2159 u44 44) u46 46),Z6552,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3042,(R Z7704 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z392,Z4550,Z392,Z392⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z6700 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R Z7814 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4813 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1753,Z6052,Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5067 u14 14) u79 79),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1894,Z6280,Z1894,Z1894⟩,⟨(R u120 Z2817 120),(R Z7494 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4012 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4020 u8 8) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R Z5089 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨Z2831,Z7512,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z176 76),Z4314,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1357,(R Z5208 u79 79),Z1357,Z1357⟩,⟨Z2177,(R Z6566 u64 64),Z2177,Z2177⟩,⟨(R Z3047 u124 124),(R Z7711 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4560 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1502 29),Z5719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6730 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3384,(R Z7820 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4818 u8 8) u103 103),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1760,Z6066,Z1760,Z1760⟩,⟨Z2574,(R Z6985 u44 44),Z2574,Z2574⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),(R Z5108 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7548 u44 44),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z247,Z4366,Z247,Z247⟩,⟨Z1406,(R Z5262 u79 79),Z1406,Z1406⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6600 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z498 76),Z4688,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6815,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4841 u8 8) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),Z6118,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7106 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4156 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R Z5131 u14 14),Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6448 u64 64),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u60 Z2962 60),(R Z7587 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z293,Z4423,Z293,Z293⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5459,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2269,(R Z6634 u44 44),Z2269,Z2269⟩,⟨Z3258,(R Z7767 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4762 u8 8) u14 14),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1604 u79 79),Z5990,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩,⟨⟨(R u20 Z941 20),(R Z4870 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨Z2731,(R Z7250 u44 44),Z2731,Z2731⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,(R Z5156 u14 14),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z6528,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3000 60),(R Z7631 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z347 u79 79),Z4492,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1486 93),Z5541,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R Z7796 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4783 u8 8) u79 79),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3689⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z4897 u8 8),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1861,Z6224,Z1861,Z1861⟩,⟨(R u120 Z2776 120),(R Z7363 u44 44),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R (R Z5094 u14 14) u103 103),Z1091,Z1091⟩,⟨Z1943,Z6378,Z1943,Z1943⟩,⟨(R u120 Z2869 120),Z7516,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z185 76),Z4322,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1368,(R (R Z5214 u79 79) u103 103),Z1368,Z1368⟩,⟨Z2182,(R Z6574 u44 44),Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R Z7715 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z459,(R Z4592 u103 103),Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z5727 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z6795,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,(R Z7825 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z817 80),(R Z4825 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z7015 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4135 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1154 24),(R Z5114 u14 14),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,(R Z6422 u44 44),Z1983,Z1983⟩,⟨(R u49 Z2907 49),Z7552,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z277,Z4378,Z277,Z277⟩,⟨Z1410,(R Z5272 u79 79),Z1410,Z1410⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,⟨(R (R Z3182 u46 46) u64 64),Z7746,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z502,Z4731,Z502,Z502⟩,⟨(R u29 Z1557 29),Z5956,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2474 80),(R Z6832 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3563⟩,⟨⟨Z900,(R Z4848 u8 8),Z900,Z900⟩,⟨Z1819,Z6130,Z1819,Z1819⟩,⟨Z2628,(R Z7145 u44 44),Z2628,Z2628⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4164 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5137 u14 14),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2069,Z6500,Z2069,Z2069⟩,⟨Z2982,(R Z7604 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z297,(R Z4440 u103 103),Z297,Z297⟩,⟨(R u76 Z1445 76),Z5474,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2275 76),(R (R Z6650 u44 44) u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3263,Z7774,Z3263,Z3263⟩⟩,⟨⟨Z554,(R (R Z4769 u8 8) u79 79),Z554,Z554⟩,⟨(R u80 Z1644 80),Z5998,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2509 113),(R Z6855 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩,⟨⟨Z981,(R (R Z4877 u8 8) u103 103),Z981,Z981⟩,⟨Z1849,Z6184,Z1849,Z1849⟩,⟨Z2754,(R Z7272 u44 44),Z2754,Z2754⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4204 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R Z5164 u14 14),Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6538,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3006 60),Z7691,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4526,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1490 93),(R Z5560 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7800 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4802 u8 8),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6876,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3699⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5060 u14 14) u79 79),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1865,Z6258,Z1865,Z1865⟩,⟨Z2785,(R Z7379 u44 44),Z2785,Z2785⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1108 24),(R Z5100 u14 14),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1957,Z6392,Z1957,Z1957⟩,⟨(R u120 Z2877 120),(R Z7521 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4336,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1382,(R (R Z5227 u79 79) u103 103),Z1382,Z1382⟩,⟨Z2186,Z6582,Z2186,Z2186⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7722 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4628 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1530 93),Z5736,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6801,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R (R Z7832 u44 44) u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4831 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1788,Z6086,Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R (R Z7021 u44 44) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4140 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,(R (R Z5119 u14 14) u103 103),Z1186,Z1186⟩,⟨Z1993,Z6430,Z1993,Z1993⟩,⟨(R u113 Z2928 113),Z7559,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z285,(R Z4390 u103 103),Z285,Z285⟩,⟨Z1414,(R Z5298 u79 79),Z1414,Z1414⟩,⟨Z2233,Z6616,Z2233,Z2233⟩,⟨Z3207,(R Z7750 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z510,(R (R Z4754 u8 8) u14 14),Z510,Z510⟩,⟨(R u29 Z1568 29),Z5966,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2479 80),(R Z6838 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3596⟩,⟨⟨Z927,(R Z4852 u8 8),Z927,Z927⟩,⟨Z1825,Z6138,Z1825,Z1825⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7154 u44 44),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4171 u14 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),(R Z5141 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2075 120),(R Z6508 u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2992,(R Z7613 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z315,Z4464,Z315,Z315⟩,⟨(R u29 Z1469 29),(R Z5482 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u76 Z2283 76),Z6656,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u120 Z3298 120),(R Z7778 u44 44),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4773 u8 8) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6006,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6861,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3651⟩,⟨⟨(R Z985 u84 84),(R Z4883 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1853,Z6202,Z1853,Z1853⟩,⟨(R u120 Z2764 120),(R (R Z7277 u44 44) u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z3979 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4216 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R Z5173 u14 14),Z1347,Z1347⟩,⟨Z2156,Z6546,Z2156,Z2156⟩,⟨Z3037,Z7699,Z3037,Z3037⟩⟩,⟨⟨Z386,Z4546,Z386,Z386⟩,⟨(R u93 Z1494 93),Z5606,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R Z7807 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4808 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1750,Z6046,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z6910 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩,⟨⟨(R u20 Z1004 20),(R (R Z5064 u14 14) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1869,Z6270,Z1869,Z1869⟩,⟨Z2807,(R Z7387 u64 64),Z2807,Z2807⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4048 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z5104 u14 14),Z1140,Z1140⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R u120 Z2887 120),(R Z7538 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4351,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R Z5245 u79 79),Z1395,Z1395⟩,⟨Z2205,Z6592,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7733,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1534 93),(R Z5762 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z6808,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3467,Z7844,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4837 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,Z6096,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z7082,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),(R Z5127 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨Z289,Z4403,Z289,Z289⟩,⟨(R u60 Z1420 60),Z5433,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,(R Z6626 u64 64),Z2238,Z2238⟩,⟨(R (R Z3234 u47 47) u64 64),Z7754,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4758 u8 8) u14 14),Z531,Z531⟩,⟨(R u93 Z1583 93),Z5978,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R Z932 u84 84),(R Z4858 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,Z6150,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z7181 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4184 u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,(R Z5147 u14 14),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6516,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),Z7620,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4476,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1476 29),Z5526,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6664,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u120 Z3310 120),Z7789,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4777 u8 8) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6014,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6866 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩,⟨⟨(R u20 Z992 20),(R Z4889 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1857,Z6212,Z1857,Z1857⟩,⟨(R u120 Z2772 120),Z7318,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z3984 u8 8) u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4232 u79 79),Z141,Z141⟩,⟨Z1353,(R Z5182 u14 14),Z1353,Z1353⟩,⟨(R (R Z2162 u44 44) u46 46),Z6554,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3043,(R Z7705 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z394 80),Z4551,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1498 93),(R Z5664 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,(R Z7816 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z708 80),(R Z4814 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6958 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5068 u14 14) u79 79),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u109 Z1905 109),Z6350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),Z7495,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4015 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4023 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R Z5090 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6368,Z1936,Z1936⟩,⟨(R Z2839 u103 103),Z7513,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z178 76),Z4316,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1358,(R Z5209 u79 79),Z1358,Z1358⟩,⟨Z2179,(R Z6568 u64 64),Z2179,Z2179⟩,⟨(R Z3048 u124 124),(R Z7712 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4568,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z6772 u44 44),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3385,(R Z7821 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4820 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1761,Z6070,Z1761,Z1761⟩,⟨Z2575,Z6987,Z2575,Z2575⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5109 u14 14),Z1146,Z1146⟩,⟨Z1974,Z6416,Z1974,Z1974⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7549 u44 44),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4368,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1407,(R Z5263 u79 79),Z1407,Z1407⟩,⟨Z2223,(R Z6602 u44 44),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7741 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),Z4692,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1554 29),Z5856,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),(R Z6817 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4843 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z6120,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z7121 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4159 u14 14) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5132 u14 14),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6494,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2965,(R Z7590 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z294,Z4424,Z294,Z294⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5464,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2270,(R Z6636 u44 44),Z2270,Z2270⟩,⟨Z3259,(R Z7769 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4763 u8 8) u14 14),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6849 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩,⟨⟨Z962,(R Z4874 u8 8),Z962,Z962⟩,⟨Z1846,(R Z6168 u64 64),Z1846,Z1846⟩,⟨Z2734,Z7257,Z2734,Z2734⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4196 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R (R Z5157 u14 14) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z6532 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3002 60),Z7688,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4507,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1487 93),Z5542,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,(R Z7797 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z607 76),(R Z4799 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6872,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩,⟨⟨(R u20 Z997 20),(R Z4903 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1862,Z6238,Z1862,Z1862⟩,⟨Z2777,(R Z7370 u44 44),Z2777,Z2777⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5095 u14 14),Z1095,Z1095⟩,⟨(R Z1946 u46 46),Z6382,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2871 120),Z7517,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4326,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1369,(R Z5221 u79 79),Z1369,Z1369⟩,⟨Z2183,(R Z6576 u44 44),Z2183,Z2183⟩,⟨(R u60 Z3056 60),(R Z7716 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z469,Z4600,Z469,Z469⟩,⟨(R u93 Z1527 93),(R Z5730 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6798,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3422,(R (R Z7826 u44 44) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z819 80),(R Z4826 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R Z7016 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1155 24),(R Z5115 u14 14),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,(R Z6424 u44 44),Z1984,Z1984⟩,⟨Z2916,Z7554,Z2916,Z2916⟩⟩,⟨⟨Z281,Z4382,Z281,Z281⟩,⟨Z1411,(R Z5280 u79 79),Z1411,Z1411⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,⟨Z3195,(R Z7747 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z503,Z4732,Z503,Z503⟩,⟨(R u29 Z1565 29),Z5958,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),Z6833,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3564⟩,⟨⟨Z901,(R Z4849 u8 8),Z901,Z901⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7151 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3833⟩⟩,⟨⟨⟨Z87,(R Z4166 u14 14),Z87,Z87⟩,⟨Z1254,(R Z5138 u14 14),Z1254,Z1254⟩,⟨(R u120 Z2070 120),Z6502,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2989,(R Z7605 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z299,Z4444,Z299,Z299⟩,⟨(R u76 Z1451 76),Z5475,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2277 76),(R (R Z6651 u44 44) u64 64),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u120 Z3292 120),(R Z7775 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4770 u8 8) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u80 Z1648 80),Z6000,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),(R Z6856 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3645⟩,⟨⟨Z982,(R (R Z4878 u8 8) u103 103),Z982,Z982⟩,⟨Z1850,Z6190,Z1850,Z1850⟩,⟨(R Z2757 u56 56),(R Z7273 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4208 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,(R (R Z5166 u14 14) u103 103),Z1341,Z1341⟩,⟨Z2133,Z6540,Z2133,Z2133⟩,⟨(R u60 Z3009 60),Z7692,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z380,Z4530,Z380,Z380⟩,⟨(R u93 Z1491 93),Z5593,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R Z7801 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z611 76),(R Z4804 u8 8),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1736,Z6032,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6877 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5061 u14 14) u79 79),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1866,Z6260,Z1866,Z1866⟩,⟨Z2787,(R Z7380 u44 44),Z2787,Z2787⟩,(R Z4003 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4045 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),(R Z5101 u14 14),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,Z6394,Z1962,Z1962⟩,⟨(R u120 Z2878 120),(R Z7524 u44 44),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4338 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z5228 u79 79),Z1383,Z1383⟩,⟨Z2187,Z6584,Z2187,Z2187⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7725,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4644 u103 103),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1531 93),Z5738,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6803,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,Z7835,Z3462,Z3462⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),(R Z4832 u8 8),(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨Z1789,Z6088,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z7029,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4142 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,(R Z5122 u14 14),Z1187,Z1187⟩,⟨Z1996,Z6432,Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7565 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z286,(R Z4392 u103 103),Z286,Z286⟩,⟨(R u20 Z1415 20),Z5422,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,Z6618,Z2235,Z2235⟩,⟨Z3208,(R Z7751 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z512,(R (R Z4755 u8 8) u14 14),Z512,Z512⟩,⟨(R u29 Z1569 29),Z5968,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2480 80),Z6839,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3613⟩,⟨⟨Z929,(R Z4853 u8 8),Z929,Z929⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z2681,Z7165,Z2681,Z2681⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4172 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R Z5142 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2076 120),Z6510,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2993 u124 124),(R Z7614 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z318,Z4467,Z318,Z318⟩,⟨(R u29 Z1471 29),(R Z5487 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u76 Z2286 76),Z6658,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u120 Z3299 120),(R Z7779 u44 44),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4774 u8 8) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3656⟩,⟨⟨(R Z986 u84 84),(R Z4884 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1854,Z6204,Z1854,Z1854⟩,⟨Z2768,Z7285,Z2768,Z2768⟩,(R (R Z3980 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4220 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,(R Z5177 u14 14),Z1348,Z1348⟩,⟨(R (R Z2157 u44 44) u46 46),Z6548,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3038,Z7702,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z388 80),Z4547,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1495 93),Z5633,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4811 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1751,Z6048,Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6946,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z5065 u14 14) u79 79) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1870,Z6274,Z1870,Z1870⟩,⟨(R Z2810 u56 56),Z7490,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4007 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4122 u14 14) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R Z5105 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6408,Z1969,Z1969⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7539 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4352,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,(R Z5253 u79 79),Z1396,Z1396⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7734 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z495,Z4668,Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z5766 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z6811 u44 44),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3488,(R Z7848 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4838 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,(R Z6100 u64 64),Z1811,Z1811⟩,⟨(R u113 Z2605 113),(R Z7088 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),(R Z5128 u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2035,Z6440,Z2035,Z2035⟩,⟨(R u60 Z2947 60),Z7583,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z290,Z4416,Z290,Z290⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5436,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,(R Z6628 u64 64),Z2239,Z2239⟩,⟨(R (R Z3235 u47 47) u64 64),Z7757,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4759 u8 8) u14 14),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1590 93),Z5980,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6843,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3619⟩,⟨⟨(R Z933 u84 84),(R (R Z4860 u8 8) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z7208 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4186 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R Z5148 u14 14),Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z6518,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2997,(R Z7622 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z325 u8 8),(R Z4484 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1483 29),Z5531,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z6666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3313 u124 124),(R Z7790 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4778 u8 8) u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6867 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨(R u20 Z993 20),(R Z4892 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1858,Z6214,Z1858,Z1858⟩,⟨(R u120 Z2773 120),(R Z7325 u44 44),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4248 u79 79),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1354,(R Z5185 u14 14),Z1354,Z1354⟩,⟨Z2170,Z6556,Z2170,Z2170⟩,⟨Z3044,Z7706,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z397 80),Z4552,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1499 93),Z5707,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),(R Z6708 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R Z7817 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z712 80),(R Z4815 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6970 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R u20 Z1009 20),(R (R Z5071 u14 14) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),Z6358,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z7496,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4016 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28415 ok28415)
