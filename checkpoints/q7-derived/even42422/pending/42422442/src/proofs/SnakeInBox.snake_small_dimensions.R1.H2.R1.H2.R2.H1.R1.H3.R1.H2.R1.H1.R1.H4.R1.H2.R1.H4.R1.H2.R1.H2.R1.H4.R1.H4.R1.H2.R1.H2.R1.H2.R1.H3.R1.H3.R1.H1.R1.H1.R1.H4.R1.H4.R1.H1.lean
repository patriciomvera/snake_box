import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248755897) (lf 1153040260990173192) (lf 57349)) (node (lf 119307280507029) (lf 900809545872900120) (lf 1153040264211398712) (lf 119307280507029)) (node (lf 4094074925) (lf 9371756720948718764056) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 1130504671472320532) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 13356032135) (lf 3211543) (lf 107762072190996) (lf 13356032135)) (node (lf 1026919682161262724) (lf 1144021518340046878) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 963857187447603230) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345441489) (lf 792723704772952100) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745239183) (lf 3457357) (lf 127555160834096) (lf 11745239183)) (node (lf 96218744414351) (lf 1144021520621748288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1130517868833275972) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3219847) (lf 8560118002699601379364) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1143993478645383184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 1130511267736879112) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153052362330144976) (lf 81372987424776) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 1335431) (lf 1720444884563509310) (lf 107761535320076) (lf 1335431)) (node (lf 253979) (lf 89620667007004) (lf 1153055658179723332) (lf 253979)) (node (lf 8523341855) (lf 711654505984540700) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 792718756635082774) (lf 1827037) (lf 1827037))) (node (node (lf 900803497552822404) (lf 3440927) (lf 90170020102166) (lf 900803497552822404)) (node (lf 7046897703) (lf 117653516083244) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964805) (lf 7379562407478526738462) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 1130504672680280102) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3211609) (lf 118760409858116) (lf 26939175837705)) (node (lf 3288719377) (lf 1144030864524427348) (lf 3288719377) (lf 3288719377)) (node (lf 1495254455284219916) (lf 7822320306140008218676) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 9224444023324234301610) (lf 972886381565771846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 734170311808974864) (lf 1153051257985663012) (lf 7822230218758660702340)) (node (lf 1107986675349635222) (lf 8265006115321614434320) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8117540287063797563540) (lf 140754333794312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 135249057988616) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 7969786150348663422988) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 954870333855924252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 1144000075715149852) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101304989) (lf 16845668388) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3195187) (lf 8560117995003019984918) (lf 24740957921293)) (node (lf 3154485291) (lf 1008901980485607470) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 864786790262095916) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 1130504673351368752) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559501) (lf 3539297) (lf 17181573200) (lf 114910844559501)) (node (lf 12148170899) (lf 7084234350616960499728) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074081079438) (lf 8265105220901695832128) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 1130537661385048152) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879251) (lf 878307490117713936) (lf 1153049059096592422) (lf 118207768879251)) (node (lf 12416622745) (lf 7822122132363240767512) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 972862741059141644) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684415537856004182) (lf 7231916385199915925512) (lf 1684415537856004182) (lf 1684415537856004182)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 135249460641806) (lf 1543626759)) (node (lf 352291) (lf 810734798842003486) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9371810766343270563868) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 14496235547) (lf 14967038111) (lf 14967038111))) (node (node (lf 17043571204107) (lf 3178821) (lf 134151425392676) (lf 17043571204107)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 1144019866924613676) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 140754334122032) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 135256305746036) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 711647908914774032) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 698139315229851656) (lf 15101206729) (lf 15101206729)) (node (lf 17248936169) (lf 76974940848136) (lf 17248936169) (lf 17248936169))) (node (node (lf 13745439023113) (lf 1144021517400522768) (lf 8560262124484747264048) (lf 13745439023113)) (node (lf 1564851) (lf 900803493190008856) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 972862741193359374) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896681) (lf 7969876220142187741192) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 548871) (lf 1153056760913395896) (lf 78074720927756) (lf 548871)) (node (lf 101715094446217) (lf 954846689523949592) (lf 7674737355146901635140) (lf 101715094446217)) (node (lf 499757) (lf 8265006119719660945432) (lf 499757) (lf 499757)) (node (lf 14564368585) (lf 1130522263658627092) (lf 14564368585) (lf 14564368585))) (node (node (lf 4899086345) (lf 3326231) (lf 127553281785876) (lf 4899086345)) (node (lf 10847144907794593103878) (lf 98960543219756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664485213765386246) (lf 7084333437505344225310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1153045214564942032) (lf 882795697320525860) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96217938911367) (lf 3244369) (lf 135251742343216) (lf 96217938911367)) (node (lf 131403384938639) (lf 963880277192015939) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 7896107279136445759534) (lf 1663115) (lf 1663115)) (node (lf 7047258185) (lf 1130531062973005892) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339658901) (lf 3441021) (lf 7969876235535350530084) (lf 99516339658901)) (node (lf 12819308711) (lf 7822203192758487072784) (lf 12819308711) (lf 12819308711)) (node (lf 64327135043605) (lf 972862740790706184) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362061512880) (lf 7674521149379438624776) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 1597579) (lf 9445881521099733975230) (lf 129751768203276) (lf 1597579)) (node (lf 1269899) (lf 810737553593761820) (lf 1153035867104346182) (lf 1269899)) (node (lf 17114341567) (lf 7379409283991684235292) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 1130511268676403222) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3195173) (lf 108861718052886) (lf 1006739467)) (node (lf 7046832165) (lf 123158389325868) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874311) (lf 9371810767442782191646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 936839992360697894) (lf 1990887) (lf 1990887))) (node (node (lf 10035244958226898321416) (lf 3391835) (lf 135253084520516) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 1008923970718318659) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415695) (lf 7896161325630509187124) (lf 14027415695) (lf 14027415695)) (node (lf 893029) (lf 1130533262130511942) (lf 893029) (lf 893029))) (node (node (lf 17044108140563) (lf 702640711203520528) (lf 7969786164642314584102) (lf 17044108140563)) (node (lf 4362543157) (lf 8265042144118633463824) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 16845471756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 8707800028486463782924) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 963877533110681628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305118384) (lf 7895990175650529263644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338135) (lf 16845766704) (lf 6510338135) (lf 6510338135))) (node (node (lf 1946263557) (lf 3391803) (lf 8560226081394077073430) (lf 1946263557)) (node (lf 15772016811) (lf 864790088998453300) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 1008901980485435436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 1130512369932877872) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638247921714299016) (lf 3260771) (lf 135254426697816) (lf 7674638247921714299016)) (node (lf 1482805) (lf 8264825971336519286800) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 9371900862525073948744) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 1130533264412213352) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893319) (lf 954852740864573456) (lf 7674674293757002055728) (lf 10268893319)) (node (lf 499755) (lf 711652306961285144) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 1130533258238197772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 8560081958509419560968) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 6789140487533087719438) (lf 4764917767)) (node (lf 1400995) (lf 900806791725080606) (lf 1400995) (lf 1400995)) (node (lf 5704851525) (lf 9371846795140289593372) (lf 5704851525) (lf 5704851525)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750407) (lf 3342661) (lf 101166210285606) (lf 25840603750407)) (node (lf 61026184060967) (lf 900827140743299136) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502109321) (lf 1144024264971190316) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 936849887965347896) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 3482023) (lf 6789149506826970382372) (lf 15944596496389)) (node (lf 103916265447589) (lf 7379409277394614468624) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 9127026696) (lf 1728595) (lf 1728595)) (node (lf 17248936113) (lf 7231754255613330292744) (lf 17248936113) (lf 17248936113))) (node (node (lf 48929945346057) (lf 83565836787736) (lf 1153049059767681072) (lf 48929945346057)) (node (lf 1466539) (lf 1143997876691894296) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 1130533258372415502) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249001657) (lf 7674737322161552801800) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 81373255860236) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 1008889885857701912) (lf 7969930296323065118788) (lf 828746454143238280)) (node (lf 12685058205) (lf 8265042148516679974936) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 1130537656821645332) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110510650499207) (lf 3375389) (lf 17181081620) (lf 110510650499207)) (node (lf 3288653861) (lf 107215269134380) (lf 3288653861) (lf 3288653861)) (node (lf 15503794375) (lf 8264925058224903012382) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 1062939682415673380) (lf 942183) (lf 942183))) (node (node (lf 6420178585566483398790) (lf 3375445) (lf 114361557975096) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1144024264971190339) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315480645) (lf 8265096203806836424750) (lf 7315480645) (lf 7315480645)) (node (lf 1908965) (lf 1130534361507938372) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 3359103) (lf 7969885242734605287460) (lf 117110136316053)) (node (lf 12013854871) (lf 7379508356586416799760) (lf 12013854871) (lf 12013854871)) (node (lf 12544308434414017740820) (lf 1062934733338279944) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986896979) (lf 96766150443016) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1089541) (lf 17249067233) (lf 6789140486433576091660) (lf 1089541)) (node (lf 1279055281468424212) (lf 864776894858919964) (lf 1153051260267364422) (lf 1279055281468424212)) (node (lf 12819226783) (lf 9371657643955939688476) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3375405) (lf 134150485868566) (lf 13624254603)) (node (lf 3825606665) (lf 139651063988268) (lf 3825606665) (lf 3825606665)) (node (lf 57729259986953) (lf 9371846796239801221150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605734408) (lf 3539291) (lf 127556637229126) (lf 10035389090457605734408)) (node (lf 11879702673) (lf 1144037461594194016) (lf 11879702673) (lf 11879702673)) (node (lf 16040845521) (lf 9371954894725486215220) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 1062963871671484496) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 878288798419763216) (lf 8560118003799113007142) (lf 47830836371475)) (node (lf 12953526453) (lf 9371909838938003128336) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 1130494775330652172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 6494001586253917896712) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 1153049057351761932) (lf 11074183301)) (node (lf 105014031999119) (lf 1144003926019784732) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231119024) (lf 7379508363183486566428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376054815) (lf 13154607172) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3350935) (lf 101166076067876) (lf 86321394720901)) (node (lf 59926672416781) (lf 900827139937992756) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 954862082686615596) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1130522265537675312) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 3178857) (lf 135255500439656) (lf 1204243)) (node (lf 64324987412517) (lf 6420169578360718196752) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 8265105231896812109908) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 1130538761970434152) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 963859940119330832) (lf 7674728336952530599984) (lf 118208171532435)) (node (lf 516123) (lf 7379409281792660979736) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 140747891376140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 7305739390291907379208) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 7674638246268285353998) (lf 10134560903)) (node (lf 6778363941) (lf 954870333990141982) (lf 6778363941) (lf 6778363941)) (node (lf 125908377215173) (lf 8265105201110486532124) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520556818512) (lf 15973179502) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 87420906365067) (lf 3260743) (lf 129753513033766) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 963875879145439267) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 1008923970718318636) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509573) (lf 3162487) (lf 9002758795676143108132) (lf 46731190509573)) (node (lf 134702591025301) (lf 9371657637358869921808) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 1130493675550572552) (lf 14430150867) (lf 14430150867)) (node (lf 15906709681) (lf 8559919828922833928200) (lf 15906709681) (lf 15906709681))) (node (node (lf 48932092846101) (lf 810737553325326360) (lf 7969876246530466807864) (lf 48932092846101)) (node (lf 2056363) (lf 7822203197156533583896) (lf 2056363) (lf 2056363)) (node (lf 12691792317210304249880) (lf 698140415546802196) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985321) (lf 1153030365385375752) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1335429) (lf 25502253116) (lf 90169349013516) (lf 1335429)) (node (lf 972878684850667656) (lf 1144021517937393688) (lf 8560262135479863541828) (lf 972878684850667656)) (node (lf 4362592287) (lf 9371900836136794882072) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 16845553686) (lf 778323) (lf 778323))) (node (node (lf 110511187435657) (lf 3490077) (lf 7969930269934786052116) (lf 110511187435657)) (node (lf 3825606695) (lf 116553870049315) (lf 3825606695) (lf 3825606695)) (node (lf 14430036103) (lf 7822230222052832739358) (lf 14430036103) (lf 14430036103)) (node (lf 942147) (lf 140748495478820) (lf 942147) (lf 942147))) (node (node (lf 44531361898509) (lf 3359063) (lf 135252279214136) (lf 44531361898509)) (node (lf 3288719405) (lf 963886881576763476) (lf 3288719405) (lf 3288719405)) (node (lf 7315529741) (lf 9371954891426951331886) (lf 7315529741) (lf 7315529741)) (node (lf 7449960523) (lf 1130538759554515012) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136283269) (lf 3506559) (lf 1153040262869221412) (lf 117110136283269)) (node (lf 16577257623) (lf 9371756716550672252944) (lf 16577257623) (lf 16577257623)) (node (lf 119311307415701) (lf 1130537656016338952) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 114358336749576) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 2105569) (lf 9076536751577721241612) (lf 4630585349)) (node (lf 846763051944411276) (lf 900827138327379996) (lf 8707908156658962727000) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 900805692213264412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056395) (lf 1107970730551590934) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3359023) (lf 8560027923010472411158) (lf 1155085)) (node (lf 10920724719606016802824) (lf 900815587817930787) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333745221) (lf 8265105202209998159902) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059465) (lf 3440993) (lf 118761215164496) (lf 114908697059465)) (node (lf 3557187603) (lf 5829855753602429288464) (lf 3557187603) (lf 3557187603)) (node (lf 14966907023) (lf 9371846814931498893376) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 1130531064315183192) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10256777027746147745798) (lf 878297594512916496) (lf 8560226090190170095654) (lf 10256777027746147745798)) (node (lf 1581241) (lf 6420169582758764707864) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151174) (lf 1130504670935449612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260759) (lf 8707610875103090622472) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 96766553096206) (lf 1006706695)) (node (lf 999903581552459918) (lf 86865915248670) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 7379562406379015110684) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 16845946950) (lf 17114603743) (lf 17114603743))) (node (node (lf 85771571798154) (lf 3473729) (lf 118758262374436) (lf 85771571798154)) (node (lf 90673421184014633310388236) (lf 963869282075697204) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 900825483422728236) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1130533260654116912) (lf 15906676901) (lf 15906676901))) (node (node (lf 5570224147) (lf 3309929) (lf 135255768875116) (lf 5570224147)) (node (lf 64325255864341) (lf 7822122127965194256400) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 698134917183275016) (lf 14027399313) (lf 14027399313)) (node (lf 17114718383) (lf 1130537662861443182) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429708439) (lf 1008885487811190800) (lf 8560181059691454447664) (lf 14429708439)) (node (lf 1548467) (lf 9371657641756916432920) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 738675560569667598) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783987) (lf 9002839845076273135624) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 7674521155976508391444) (lf 11208351879)) (node (lf 125906229436549) (lf 963877533244899358) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276696404162) (lf 810734797835304990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 141302345490641) (lf 16846340214) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96216999387271) (lf 3457353) (lf 107763951239216) (lf 96216999387271)) (node (lf 105015240155303) (lf 1008911880586788928) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 7896017207143898185774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 140754334187576) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 3309943) (lf 8560081973902582349860) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 900799095143497744) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1130500272620437512) (lf 14430134419) (lf 14430134419)) (node (lf 17248886993) (lf 6493893499862860808200) (lf 17248886993) (lf 17248886993))) (node (node (lf 10330573028832560988180) (lf 864780748853870616) (lf 1153030368606601272) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 7084360455804573614104) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764505) (lf 1130493676355878932) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580601) (lf 8781587002582412951560) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 90117) (lf 15638143161) (lf 8707908112678497615880) (lf 90117)) (node (lf 101715094462601) (lf 900803493190197272) (lf 8707908139066776682552) (lf 101715094462601)) (node (lf 4094074909) (lf 7379562404179991855128) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 882790749048438804) (lf 14564384921) (lf 14564384921))) (node (node (lf 1122313) (lf 3227927) (lf 108861583835156) (lf 1122313)) (node (lf 1026919682161262724) (lf 95668450738220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1008893184392396830) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 1130500274499485732) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 96217938911371) (lf 3490125) (lf 129754184122416) (lf 96217938911371)) (node (lf 131403384971431) (lf 954873083104755784) (lf 131403384971431) (lf 131403384971431)) (node (lf 876619) (lf 8265006131814288850990) (lf 876619) (lf 876619)) (node (lf 16577781927) (lf 972885282054144068) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 3375485) (lf 8707691955289546227748) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 6641611572038928285712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 1130512367248523272) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153052362330144944) (lf 7674512142180183867400) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 114358605185036) (lf 1597575)) (node (lf 1286299) (lf 107212853051420) (lf 7969930297422576746566) (lf 1286299)) (node (lf 1581247) (lf 6420178592157042720796) (lf 1581247) (lf 1581247)) (node (lf 1810643) (lf 1130500273559961622) (lf 1810643) (lf 1810643))) (node (node (lf 900803498022609030) (lf 3473695) (lf 96767089967126) (lf 900803498022609030)) (node (lf 7046750217) (lf 123151745122339) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 7822284265248361283614) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 882796796832153638) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3277145) (lf 127556503011396) (lf 44531361882121)) (node (lf 35737416622097) (lf 1144030862041055299) (lf 35737416622097) (lf 35737416622097)) (node (lf 1495254454881517580) (lf 7896107282434980642868) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1941613) (lf 1130522267014070342) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 684626312694005776) (lf 1153055656032239652) (lf 7822230220957683957892)) (node (lf 1107989974287171734) (lf 9371810759746200797200) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9003002018649834406036) (lf 698136016963354636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 17180983304) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 1153022669072302092) (lf 9463472261)) (node (lf 1302559) (lf 963856087935901724) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 7084333436405832597532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14832803997) (lf 11141341222) (lf 14832803997) (lf 14832803997))) (node (node (lf 1946296333) (lf 3277107) (lf 7674728322658879438870) (lf 1946296333)) (node (lf 3020251147) (lf 1008913530592428078) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 900815587817930796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 882802294390292528) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559497) (lf 3162467) (lf 127557845188696) (lf 114910844559497)) (node (lf 16308936883) (lf 7379382255796850196496) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159822) (lf 9371909865326282195008) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958119) (lf 1130538760896692312) (lf 1958119) (lf 1958119))) (node (node (lf 87421443301511) (lf 900809545336029200) (lf 1153051258119880742) (lf 87421443301511)) (node (lf 12953526425) (lf 7895909108658213191704) (lf 12953526425) (lf 12953526425)) (node (lf 119311441649815) (lf 1044920335097200652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684411689229664342) (lf 7305703361494888349704) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 17181032462) (lf 2617368583)) (node (lf 417827) (lf 878300893987373086) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7822320292945868685340) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 14496784472) (lf 2089183) (lf 2089183))) (node (node (lf 25839664226311) (lf 3195205) (lf 135250937036836) (lf 25839664226311)) (node (lf 26941189349391) (lf 1144013269854871604) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 954873077803057196) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 882806692436803640) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3285391) (lf 17181868148) (lf 1220629)) (node (lf 101716973740197) (lf 6420178585559972954128) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 1130484879457419272) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040927441) (lf 6051162634893771505672) (lf 16040927441) (lf 16040927441))) (node (node (lf 31337759301653) (lf 734172511369134104) (lf 8707836077074692112432) (lf 31337759301653)) (node (lf 1564843) (lf 954846689523761176) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 1130522263255973902) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896633) (lf 8560172030501967134728) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 155659) (lf 1108019664322756792) (lf 6493893502061884063756) (lf 155659)) (node (lf 119307280490633) (lf 954870333587488792) (lf 7969885260326791331908) (lf 119307280490633)) (node (lf 499741) (lf 9371810764144247308312) (lf 499741) (lf 499741)) (node (lf 119311307448473) (lf 1044920335634071572) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 4899151881) (lf 3375385) (lf 129752305074196) (lf 4899151881)) (node (lf 11745419399) (lf 105557411594275) (lf 11745419399) (lf 11745419399)) (node (lf 12027736542807803314182) (lf 7379481342685233922078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214564909264) (lf 891802896575283236) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10671480967) (lf 3293521) (lf 17181311024) (lf 10671480967)) (node (lf 7010555477762724118670) (lf 963880284506996808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436432453) (lf 8265042160611307880494) (lf 5436432453) (lf 5436432453)) (node (lf 1621353597059760200) (lf 1062957274601717828) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525703317) (lf 3473789) (lf 8560172045895129923620) (lf 117108525703317)) (node (lf 12416508055) (lf 7895990169053459496976) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623812) (lf 1130522262853320712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153051262549885104) (lf 8559964864919107715080) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 1335443) (lf 9445881521099197104318) (lf 135249326424076) (lf 1335443)) (node (lf 1286173) (lf 810733699330375708) (lf 8560262136579375169606) (lf 1286173)) (node (lf 1564847) (lf 7822131141761518780444) (lf 1564847) (lf 1564847)) (node (lf 1827027) (lf 972862741730230294) (lf 1827027) (lf 1827027))) (node (node (lf 5033287691) (lf 3227943) (lf 114359276273686) (lf 5033287691)) (node (lf 3825508361) (lf 139646432804899) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453641) (lf 7822320294045380313118) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 1130517866820010022) (lf 1892547) (lf 1892547))) (node (node (lf 10035389073414974177288) (lf 3440987) (lf 17181474884) (lf 10035389073414974177288)) (node (lf 4362477585) (lf 1008923977362178134) (lf 4362477585) (lf 4362477585)) (node (lf 14966988999) (lf 8265096207105371308084) (lf 14966988999) (lf 14966988999)) (node (lf 7315693613) (lf 140754334302278) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830433718291) (lf 878287698908119056) (lf 8560081975002093977638) (lf 47830433718291)) (node (lf 35737953542169) (lf 9371846788543219826704) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 8707601867903835865096) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 1153035863212032012) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 1008895937198424092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9445602264933595545776) (lf 8264925057125391384604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523620447) (lf 12349300792) (lf 8523620447) (lf 8523620447))) (node (node (lf 3020005381) (lf 3473723) (lf 1153040261929697302) (lf 3020005381)) (node (lf 1053937981793255562) (lf 878307492533633076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135754527527676485861384) (lf 1144009971319816236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 107598678076773038304034852) (lf 936845489918836784) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 936845489248256140) (lf 3309923) (lf 17181638744) (lf 936845489248256140)) (node (lf 31339638579237) (lf 9371630615761105649680) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 8265105225299742343240) (lf 6510223433) (lf 6510223433)) (node (lf 1958063) (lf 1130534363923857512) (lf 1958063) (lf 1958063))) (node (node (lf 118207768879239) (lf 954842291477438480) (lf 7969822198936891752496) (lf 118207768879239)) (node (lf 499739) (lf 6420178589958019465240) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 1071941932861472780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023667) (lf 9002803816279254106120) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 7231862345302922264590) (lf 4765048839)) (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 6778691653) (lf 7896161312436369653788) (lf 6778691653) (lf 6778691653)) (node (lf 53332690018385) (lf 16846225512) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961376916589078724614) (lf 3162439) (lf 114360350015526) (lf 9961376916589078724614)) (node (lf 61026184060943) (lf 954868685058244672) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 963886874261880876) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1130517868027969592) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 3178869) (lf 7231871364596804927524) (lf 29139004497941)) (node (lf 103916265447573) (lf 7822131135164449013776) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 16040730801) (lf 7305541231908302716936) (lf 16040730801) (lf 16040730801))) (node (node (lf 48932092846103) (lf 89620398571544) (lf 1153051258790969392) (lf 48932092846103)) (node (lf 1466523) (lf 6641611576436974796824) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 1071941932995690510) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577798361) (lf 7969885227341442498568) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 7674512144379207122956) (lf 1106053)) (node (lf 972861642219094152) (lf 1008913529116033048) (lf 8560226106682844512324) (lf 972861642219094152)) (node (lf 105565801316508) (lf 9371846792941266337816) (lf 105565801316508) (lf 105565801316508)) (node (lf 15101272217) (lf 1107970730417373204) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187370119) (lf 3391773) (lf 1153011674492731412) (lf 110511187370119)) (node (lf 3825524773) (lf 109955994976291) (lf 3825524773) (lf 3825524773)) (node (lf 13490512007) (lf 9371729702649489375262) (lf 13490512007) (lf 13490512007)) (node (lf 843843) (lf 1130533259848810532) (lf 843843) (lf 843843))) (node (node (lf 1187857) (lf 3391829) (lf 118759604551736) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315480589) (lf 9371900848231422787630) (lf 7315480589) (lf 7315480589)) (node (lf 15638241481) (lf 1098986071620747332) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 3383707) (lf 8560181053094384680996) (lf 99516339626117)) (node (lf 16577355943) (lf 7822230214356251344912) (lf 16577355943) (lf 16577355943)) (node (lf 119311307530437) (lf 1130533257969762312) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896947) (lf 101164197019656) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 872488965) (lf 17249067201) (lf 7231862344203410636812) (lf 872488965)) (node (lf 1279055281468424204) (lf 878307490923020316) (lf 8560262142076933308496) (lf 1279055281468424204)) (node (lf 17114325167) (lf 783712100156801052) (lf 17114325167) (lf 17114325167)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3391789) (lf 135249997512726) (lf 11476787339)) (node (lf 7046897713) (lf 878300895061114926) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852101) (lf 7896161313535881281566) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 3318163) (lf 134153707094086) (lf 79724190736521)) (node (lf 12953460881) (lf 1144037459110920259) (lf 12953460881) (lf 12953460881)) (node (lf 14966988943) (lf 7822320312737077985344) (lf 14966988943) (lf 14966988943)) (node (lf 69826438324271) (lf 1071971070926241872) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47830836371463) (lf 89619861700624) (lf 1153022670817132582) (lf 47830836371463)) (node (lf 12416622745) (lf 9371954874934276915216) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 792718755963994124) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 6789149491433807593480) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 1153051256375050252) (lf 13221666949)) (node (lf 855771350710796430) (lf 1144000075715338268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620096901296) (lf 7822230220953321111580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8523603999) (lf 16845930564) (lf 8523603999) (lf 8523603999))) (node (node (lf 702640716170477700) (lf 3375425) (lf 107763145932836) (lf 702640716170477700)) (node (lf 59926403915789) (lf 954862087988478004) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 963869282075574316) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1044931880975925296) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 3211625) (lf 17181769832) (lf 1543675923)) (node (lf 64324987412501) (lf 6641530507245635469328) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513262256791027728) (lf 9371909876321398472788) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718439) (lf 140754334580840) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 963849490866397200) (lf 7969876242132420296752) (lf 14429642899)) (node (lf 417835) (lf 7822131139562495524888) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7674674271766769500168) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 8560117990604973473806) (lf 11208302727)) (node (lf 6778429477) (lf 963857187447529502) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853765) (lf 9371909845535072895004) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556769360) (lf 16846274670) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 96216999387275) (lf 3293511) (lf 135251071254566) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 963875879145463872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 1144031961552699436) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3211639) (lf 1153012775078117412) (lf 46732801187861)) (node (lf 103915996881045) (lf 783705503087034384) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 747682759421771784) (lf 16309199059) (lf 16309199059)) (node (lf 17248919761) (lf 8707493781512778776584) (lf 17248919761) (lf 17248919761))) (node (node (lf 48932092846089) (lf 810731500307120152) (lf 8560172056890246201400) (lf 48932092846089)) (node (lf 2056347) (lf 7895990173451506008088) (lf 2056347) (lf 2056347)) (node (lf 123709622509781) (lf 1130485979774369812) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985305) (lf 7969930263337716285448) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1597573) (lf 208914994790460) (lf 91268860657676) (lf 1597573)) (node (lf 972878684850651272) (lf 734173611149213724) (lf 1153040265016705092) (lf 972878684850651272)) (node (lf 8523358271) (lf 8265105198911463276568) (lf 8523358271) (lf 8523358271)) (node (lf 778315) (lf 738675561106538518) (lf 778315) (lf 778315))) (node (node (lf 684626317392527492) (lf 3522845) (lf 1153035863748902932) (lf 684626317392527492)) (node (lf 3288653833) (lf 116559171977260) (lf 3288653833) (lf 3288653833)) (node (lf 8486466154191170060422) (lf 7896017198347805163550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 792724804284579878) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3408215) (lf 17181376568) (lf 26939175854089)) (node (lf 35737416622125) (lf 1008922871206674467) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315431437) (lf 7379562419573154644020) (lf 7315431437) (lf 7315431437)) (node (lf 16040960235) (lf 140754334285892) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 8707908128071660404772) (lf 6641530511650192507012)) (node (lf 855785096216887446) (lf 7379562399781945344016) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 134705007206597) (lf 1107970729612066824) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 118756383326216) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 2105537) (lf 1153011673955860492) (lf 1409392645)) (node (lf 990878240020267148) (lf 954848888546943004) (lf 1153049062452035672) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 954848888547016732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1663131) (lf 1130538756467507222) (lf 1663131) (lf 1663131))) (node (node (lf 1140957195) (lf 3408175) (lf 1153011674626949142) (lf 1140957195)) (node (lf 10920940896786848202788) (lf 954858784151683107) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166948361) (lf 9371909846634584522782) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559503) (lf 3473761) (lf 127557308317776) (lf 114910844559503)) (node (lf 7717953587) (lf 684626311150501904) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 7896161332227578953792) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1130533263338471512) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777031044682629126) (lf 810737552788455440) (lf 1153035864956862502) (lf 10256777031044682629126)) (node (lf 1515673) (lf 6641530511643681980440) (lf 1515673) (lf 1515673)) (node (lf 103366625961301253300994070) (lf 882790748511567884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975162455) (lf 9002758780282980319240) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 114358739402766) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 107212987269150) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 7822284264148849655836) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 13959299099) (lf 15101321375) (lf 15101321375))) (node (node (lf 85771370446980) (lf 3506497) (lf 127554355527716) (lf 85771370446980)) (node (lf 90673421238059478307651596) (lf 963877534721294388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906183) (lf 954868679756480556) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 1130537658700693552) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3162479) (lf 17181802604) (lf 10134659219)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843409) (lf 1130480481410842632) (lf 1843409) (lf 1843409)) (node (lf 16040960233) (lf 140754334679156) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 1153030368069730352) (lf 14429642887)) (node (lf 1548459) (lf 783709901133545496) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 747682759824424974) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 1153022668803866632) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 90169885884436) (lf 13355835527)) (node (lf 98967120789636) (lf 1008893184392585246) (lf 98967120789636) (lf 98967120789636)) (node (lf 954873085387358340) (lf 864777994169057310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890961617) (lf 2097307) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9731956871) (lf 3375437) (lf 108863462883376) (lf 9731956871)) (node (lf 97318524477583) (lf 1008911876090257472) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 8264952088618760306734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 891820488761327684) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 3342711) (lf 9002803831672416895012) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 954842291477250064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 828747552714588168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248886961) (lf 6789041405042750504968) (lf 17248886961) (lf 17248886961))) (node (node (lf 10330573028832560988168) (lf 864774695835664408) (lf 7969930289725995352120) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 7379508360984463310872) (lf 4362575917) (lf 4362575917)) (node (lf 15101272279) (lf 747682760227078164) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 1153035862943596552) (lf 16443449529) (lf 16443449529)))))) (node (node (node (node (node (lf 286725) (lf 1153056760913527000) (lf 9003056017858387312648) (lf 286725)) (node (lf 119307280507017) (lf 900827138058944536) (lf 1153049060304551992) (lf 119307280507017)) (node (lf 499765) (lf 7822284261949826400280) (lf 499765) (lf 499765)) (node (lf 15101272277) (lf 1130511268542185492) (lf 15101272277) (lf 15101272277))) (node (node (lf 1677860873) (lf 3277079) (lf 114359142055956) (lf 1677860873)) (node (lf 1368103) (lf 107214061027372) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 1144001175226777630) (lf 56630687883271) (lf 56630687883271)) (node (lf 1013431976714764496) (lf 828752501791981604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480971) (lf 3539277) (lf 130853695766576) (lf 10671480971)) (node (lf 131403384971407) (lf 954873077803057219) (lf 131403384971407) (lf 131403384971407)) (node (lf 614411) (lf 9371810776238875213870) (lf 614411) (lf 614411)) (node (lf 15503777959) (lf 1130522266879852612) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 3391869) (lf 1153022670682914852) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7084333429808762830864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 936833943771676680) (lf 48933972254741) (lf 48933972254741)) (node (lf 1071986469257216176) (lf 82472499068936) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 118756651761676) (lf 1204363)) (node (lf 1302683) (lf 783715955829489692) (lf 8560226107782356140102) (lf 1302683)) (node (lf 12953575599) (lf 6641539521041959993372) (lf 12953575599) (lf 12953575599)) (node (lf 1810635) (lf 1130504671606538262) (lf 1810635) (lf 1810635))) (node (node (lf 900803498022609028) (lf 3490079) (lf 101165136543766) (lf 900803498022609028)) (node (lf 3825606693) (lf 123156241842220) (lf 3825606693) (lf 3825606693)) (node (lf 40136939708425) (lf 7896071241543333707806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3293529) (lf 129755526299716) (lf 44533509398541)) (node (lf 4362477613) (lf 1144030866671910996) (lf 4362477613) (lf 4362477613)) (node (lf 1495254455284170764) (lf 8265042163909842763828) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 893035) (lf 1044943975603830854) (lf 893035) (lf 893035))) (node (node (lf 7822230220957885309060) (lf 878285499884830736) (lf 1153056755543883812) (lf 7822230220957885309060)) (node (lf 1107989973884518550) (lf 7822320286348798918672) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9002984002601856041108) (lf 698139315498287116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 6125057697579801018376) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 1153029266142167052) (lf 10000343173)) (node (lf 34636696838159) (lf 963859940924637212) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557171377) (lf 7379481341585722294300) (lf 106115557171377) (lf 106115557171377)) (node (lf 123160135106716) (lf 16845684774) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 3020038157) (lf 3424565) (lf 8560172038198548529174) (lf 3020038157)) (node (lf 7181017131) (lf 1144021519413788718) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 954858784151683116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 1130511270421233712) (lf 7852630117) (lf 7852630117))) (node (node (lf 792713258540826760) (lf 3195235) (lf 129756868477016) (lf 792713258540826760)) (node (lf 1466515) (lf 7822104113566684741648) (lf 1466515) (lf 1466515)) (node (lf 1071978771065127054) (lf 9371954901322555981888) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 140754334449752) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671562903) (lf 900799095143686160) (lf 1153052357631524902) (lf 10671562903)) (node (lf 516157) (lf 8264843990133075312664) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 1130531059214909452) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684415537855905878) (lf 7674638242969750470664) (lf 1684415537855905878) (lf 1684415537855905878)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 6125057700878335901710) (lf 4764852231)) (node (lf 1351843) (lf 864777994370547742) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7896107269240841109532) (lf 1728707) (lf 1728707)) (node (lf 1826975) (lf 16846094424) (lf 1826975) (lf 1826975))) (node (node (lf 25840603766799) (lf 3260741) (lf 17181212708) (lf 25840603766799)) (node (lf 61026184060971) (lf 1144021519816441908) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 963880277192015916) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1130511270958104632) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496403) (lf 3309935) (lf 17181884534) (lf 15944596496403)) (node (lf 101716973740181) (lf 6641539514444890226704) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 698140414741495816) (lf 14027399313) (lf 14027399313)) (node (lf 16040927409) (lf 6124949611188743929864) (lf 16040927409) (lf 16040927409))) (node (node (lf 48929945346069) (lf 702645109250031640) (lf 1153040263674527792) (lf 48929945346069)) (node (lf 1564827) (lf 963853888912719896) (lf 1564827) (lf 1564827)) (node (lf 53332287332377) (lf 1044920335231418382) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249001705) (lf 8707745983091911983112) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 286739) (lf 1153056760108089528) (lf 7674485122781442850828) (lf 286739)) (node (lf 119309428007061) (lf 963853888912646168) (lf 8560181070686570725444) (lf 119309428007061)) (node (lf 12953559221) (lf 7822320290746845429784) (lf 12953559221) (lf 12953559221)) (node (lf 14564368537) (lf 1130531059751780372) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 134150351650836) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 105564055535660) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 7822203200455068467230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214430691536) (lf 972867689868099620) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11745222791) (lf 3195219) (lf 107764488110136) (lf 11745222791)) (node (lf 8781505959783715651750) (lf 1008916274136809539) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7315529803) (lf 9371846805035894243374) (lf 7315529803) (lf 7315529803)) (node (lf 1908967) (lf 1130533261996294212) (lf 1908967) (lf 1908967))) (node (node (lf 99516071190661) (lf 3506557) (lf 8781532974780047196196) (lf 99516071190661)) (node (lf 16577405095) (lf 8264925050528321617936) (lf 16577405095) (lf 16577405095)) (node (lf 12544182333624451366932) (lf 1044920334828765192) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 17181016076) (lf 1597587)) (node (lf 10478020865789331144716) (lf 878300893853155356) (lf 1153040265150922822) (lf 10478020865789331144716)) (node (lf 1564831) (lf 7895918118056491204636) (lf 1564831) (lf 1564831)) (node (lf 1827019) (lf 1130522263792844822) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3326247) (lf 118757322850326) (lf 9597722763)) (node (lf 7046897701) (lf 139648916504620) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745223) (lf 7896107270340352737310) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 972868789379727398) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750796) (lf 3473755) (lf 114362497499206) (lf 10035389090457605750796)) (node (lf 106114751783057) (lf 1144031961552699459) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730823) (lf 8265105214304626065460) (lf 16040730823) (lf 16040730823)) (node (lf 892973) (lf 1130522267685158992) (lf 892973) (lf 892973))) (node (node (lf 17044108140551) (lf 734173610343907344) (lf 9002803832771928522790) (lf 17044108140551)) (node (lf 3825639449) (lf 8265096187314162008080) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 1130493675819008012) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662517) (lf 9002749773083725561864) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 8560262104693537964044) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 1008892084880957468) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 9371729701549977747484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338079) (lf 16845832248) (lf 6510338079) (lf 6510338079))) (node (node (lf 3020136461) (lf 3506491) (lf 91270471270436) (lf 3020136461)) (node (lf 26941055082509) (lf 900818892459933748) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 864790088797028396) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1130517867491098672) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248256136) (lf 3342691) (lf 129757942218856) (lf 936845489248256136)) (node (lf 31339638579221) (lf 5829873768000938803216) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 9371909869724328706120) (lf 5436416017) (lf 5436416017)) (node (lf 17114718443) (lf 1130537662458789992) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429659287) (lf 954870333050617872) (lf 8560118009296671146032) (lf 14429659287)) (node (lf 516147) (lf 6641539518842936737816) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1098963530625744908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 1153018270757289992) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79187223900077411688054791) (lf 3326223) (lf 7305649321597894688782) (lf 79187223900077411688054791)) (node (lf 1351717) (lf 954852741804097566) (lf 1351717) (lf 1351717)) (node (lf 5704818693) (lf 8265096193911231774748) (lf 5704818693) (lf 5704818693)) (node (lf 1585320401457315920) (lf 15838961772) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 118758396592166) (lf 9961448974183116652550)) (node (lf 61026049810447) (lf 954868679756505152) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 1008922871206674476) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 1130522266074546232) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190542357) (lf 3277173) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 101716973625493) (lf 7895918111459421437968) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 16845438984) (lf 7718232147) (lf 7718232147)) (node (lf 17248919785) (lf 7674476113383164837896) (lf 17248919785) (lf 17248919785))) (node (node (lf 31337759285257) (lf 83567380365336) (lf 7305793459875714990136) (lf 31337759285257)) (node (lf 2056371) (lf 7084333434206809341976) (lf 2056371) (lf 2056371)) (node (lf 12691760790363645214744) (lf 1130534357884059662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798329) (lf 8560181037701221892104) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 82472767504396) (lf 1138821)) (node (lf 972878684850667668) (lf 1143997876691820568) (lf 8707800059272789360708) (lf 972878684850667668)) (node (lf 1564735) (lf 7896161310237346398232) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 140754333892628) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3440925) (lf 1153018271562596372) (lf 84122371432581)) (node (lf 2617548809) (lf 109955995164716) (lf 2617548809) (lf 2617548809)) (node (lf 118210990497927) (lf 7084360459103108497438) (lf 118210990497927) (lf 118210990497927)) (node (lf 942187) (lf 1130537657895387172) (lf 942187) (lf 942187))) (node (node (lf 9346855575561) (lf 3424597) (lf 127555697705016) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 963886874261880867) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315529797) (lf 8265105211006091182126) (lf 7315529797) (lf 7315529797)) (node (lf 1908937) (lf 1130537660042870852) (lf 1908937) (lf 1908937))) (node (node (lf 117108525670533) (lf 3408255) (lf 1153030367264423972) (lf 117108525670533)) (node (lf 16577355927) (lf 7896017190651223769104) (lf 16577355927) (lf 16577355927)) (node (lf 134704470319301) (lf 1130534357481406472) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 17249067233) (lf 7969732107153134878732) (lf 1409359877)) (node (lf 103914386137229) (lf 900809546141335580) (lf 1153040265822011472) (lf 103914386137229)) (node (lf 17114325151) (lf 810733698323677212) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 1098963531296833558) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3457325) (lf 17181098006) (lf 13624270987)) (node (lf 7046832137) (lf 864786796906020910) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851))) (node (node (lf 97316511015053) (lf 3375457) (lf 135253218738246) (lf 97316511015053)) (node (lf 105564995960976) (lf 1144037463741677664) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040730767) (lf 7896107289032050409536) (lf 16040730767) (lf 16040730767)) (node (lf 69826438291503) (lf 140751447654427) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256524826167014998022) (lf 79169333854224) (lf 1153029267886997542) (lf 10256524826167014998022)) (node (lf 1515701) (lf 5829873772398985314328) (lf 1515701) (lf 1515701)) (node (lf 65426915254295) (lf 1130500272888872972) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 7674593206973476683784) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 6789068429939049660430) (lf 13221798021)) (node (lf 999886538786652302) (lf 1144021518205829148) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 7896017197248293535772) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 13288128539) (lf 15101321431) (lf 15101321431))) (node (node (lf 702640716170477700) (lf 3408193) (lf 108862657576996) (lf 702640716170477700)) (node (lf 90671650296583557193433100) (lf 954862082686738484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311039013063) (lf 1008905279020367916) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 1130531061630828592) (lf 16443613413) (lf 16443613413))) (node (node (lf 3422724115) (lf 3228009) (lf 130857722298476) (lf 3422724115)) (node (lf 31339638464533) (lf 7084252365015470014480) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 9371954912317672259668) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 1071986464089030764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 963877532305375248) (lf 8560172052492199690288) (lf 10671546503)) (node (lf 11584834534455200006170) (lf 7895918115857467949080) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1777753) (lf 1130485979371716622) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 8560117987306438590472) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 1153035863346249742) (lf 13355786375)) (node (lf 55528894341157) (lf 963859941058854942) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 9371954881531346681884) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179345) (lf 16846323828) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9731956875) (lf 3342663) (lf 17181229094) (lf 9731956875)) (node (lf 97318524510375) (lf 963877535526600768) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769540) (lf 1144037459110920236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 6789194542823244169252) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 810727101253910544) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 17248919729) (lf 78074452492296) (lf 17248919729) (lf 17248919729))) (node (node (lf 10330428896601853558792) (lf 878300893584719896) (lf 1153029269094957112) (lf 10330428896601853558792)) (node (lf 9224227824150015983770) (lf 8264925054926368129048) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441764553) (lf 9932333076) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248985273) (lf 8560226073697495678984) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 96766418878476) (lf 1138823)) (node (lf 1269787) (lf 711654507528044572) (lf 1153049061109858372) (lf 1269787)) (node (lf 4228243487) (lf 9371909843336049639448) (lf 4228243487) (lf 4228243487)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 1153040261795479572) (lf 7379382255801213173892)) (node (lf 7046832167) (lf 116553870237740) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 8264952079822667284510) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1130500274633703462) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3424599) (lf 108864805060676) (lf 44531361898505)) (node (lf 26941189365777) (lf 1008922871206674499) (lf 26941189365777) (lf 26941189365777)) (node (lf 1495254455284219972) (lf 7896071253637961613364) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 15906726059) (lf 936857579513495579) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 107212047671312) (lf 8781695104366632828964) (lf 7822122132367603810436)) (node (lf 1107989974287270054) (lf 7822284257551779889168) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 17248821441) (lf 1153012773467504652) (lf 4630618117)) (node (lf 990895282651873428) (lf 954852741669879836) (lf 1153051262549065832) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 963856087935975452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 11006148635) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1946263563) (lf 3457327) (lf 7674593214670058078230) (lf 1946263563)) (node (lf 10920940896786848202760) (lf 954870335063883822) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259970569) (lf 9371954882630858309662) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 140754334040102) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316510998665) (lf 3490145) (lf 129756331606096) (lf 97316510998665)) (node (lf 11289920812058490978322) (lf 6420151563962208682000) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1071978771065159878) (lf 8265096213702441074752) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958123) (lf 1130534362850115672) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301523) (lf 878300893047848976) (lf 1153040263003439142) (lf 87421443301523)) (node (lf 106115288703129) (lf 7084252369413516525592) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151126) (lf 891797947766325260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390102) (lf 1153012773199069192) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617319431) (lf 3358983) (lf 118756785979406) (lf 2617319431)) (node (lf 303139) (lf 783715955963707422) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7896071240443822080028) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 13959913552) (lf 1827031) (lf 1827031))) (node (node (lf 85771571798148) (lf 3522881) (lf 129753378816036) (lf 85771571798148)) (node (lf 90673421238057828838834188) (lf 1008905279020367907) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125705) (lf 963875879145439276) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 1130538758212337712) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 3211631) (lf 135255903092846) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 8264843985735028801552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206673) (lf 698136016694919176) (lf 15101206673) (lf 15101206673)) (node (lf 17248936173) (lf 5239505895649074839560) (lf 17248936173) (lf 17248936173))) (node (node (lf 7895918115861830975622) (lf 1144003925214478352) (lf 7969930285327948841008) (lf 7895918115861830975622)) (node (lf 1548443) (lf 810731499300421656) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 882790748645785614) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 7305793433487435923464) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 96766955749396) (lf 11208417415)) (node (lf 125356406513826) (lf 1008913529518686238) (lf 125356406513826) (lf 125356406513826)) (node (lf 1026930679425286276) (lf 900806791724892190) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474265) (lf 2097403) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938927759) (lf 3391821) (lf 114361021104176) (lf 96217938927759)) (node (lf 131403519221927) (lf 1008913531800387648) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 7379562416274619760686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3449251) (lf 1153018272636338212) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 963849490866208784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1130504670667014152) (lf 1744981) (lf 1744981)) (node (lf 15638077617) (lf 7674485120582419595272) (lf 15638077617) (lf 15638077617))) (node (node (lf 10330573028832560971784) (lf 878307490654584856) (lf 8560226100085774745656) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 7896017195049270280216) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509721) (lf 1130494775867523092) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248887001) (lf 8560262102494514708488) (lf 17248887001) (lf 17248887001)))))) (node (node (node (node (node (lf 548869) (lf 1153056760913526968) (lf 1153049057083326472) (lf 548869)) (node (lf 119309428007063) (lf 954852741401444376) (lf 1153051259327840312) (lf 119309428007063)) (node (lf 4094009373) (lf 7896071238244798824472) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493337) (lf 972862741596012564) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 40133852274697) (lf 3293463) (lf 118757188632596) (lf 40133852274697)) (node (lf 56628003266567) (lf 98966985670700) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736550504451858498) (lf 6641611579735509680158) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564942040) (lf 1130504672546062372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11745222795) (lf 3178833) (lf 134152230699056) (lf 11745222795)) (node (lf 131404458746023) (lf 954873085252239432) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 7822320302841473335342) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 3416479) (lf 7305793448880598712356) (lf 86321931657349)) (node (lf 12416606375) (lf 7379481334988652527632) (lf 12416606375) (lf 12416606375)) (node (lf 64327403610133) (lf 1130517864806744072) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153052362329948336) (lf 7231799291609604079624) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 127552744914956) (lf 1335435)) (node (lf 1269907) (lf 783712101566103580) (lf 8707800060372300988486) (lf 1269907)) (node (lf 12953575583) (lf 7084261378811794538524) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 882790749182656534) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3522847) (lf 107762206408726) (lf 1138699)) (node (lf 3288637449) (lf 123151745310764) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852103) (lf 8265006123018195828766) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 891803996086911014) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3359067) (lf 134153572876356) (lf 44533509398537)) (node (lf 3288702993) (lf 1008923970718318627) (lf 3288702993) (lf 3288702993)) (node (lf 14027415751) (lf 9371846808334429126708) (lf 14027415751) (lf 14027415751)) (node (lf 7315742765) (lf 1130531063107223622) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 734172510832263184) (lf 6789194543922755797030) (lf 1237015)) (node (lf 1515577) (lf 7896107262643771342864) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 10403020812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 6789140484234552836104) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1153030365653811212) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 963856087936163868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197728441) (lf 7822203199355556839452) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826911) (lf 11812429872) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888517) (lf 3359035) (lf 7969930271034297679894) (lf 24740957888517)) (node (lf 11745452171) (lf 864790095440904244) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 963865983540641836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549))) (node (node (lf 936828446616682632) (lf 3228003) (lf 134154915053656) (lf 936828446616682632)) (node (lf 1990835) (lf 7895891089861657165840) (lf 1990835) (lf 1990835)) (node (lf 1071978770662473870) (lf 7896161336625625464904) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2089199) (lf 1062977065811017832) (lf 2089199) (lf 2089199))) (node (node (lf 118208171548823) (lf 900827137522073616) (lf 7305739412282139934768) (lf 118208171548823)) (node (lf 499763) (lf 9371648634557661675544) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 7969786148149640167432) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617434119) (lf 3326217) (lf 6493992582353198022670) (lf 2617434119)) (node (lf 1368227) (lf 878307491057238046) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 8265042150715703230492) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 15570108443) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603750411) (lf 3293509) (lf 96768163708966) (lf 25840603750411)) (node (lf 26941189316623) (lf 900825483422752832) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 1008916274136809516) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079))) (node (node (lf 46730922074131) (lf 3342703) (lf 6494001601647080685604) (lf 46730922074131)) (node (lf 99517816152213) (lf 7084261372214724771856) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 1130485978969063432) (lf 15101206673) (lf 15101206673)) (node (lf 17248936145) (lf 6493884492663606050824) (lf 17248936145) (lf 17248936145))) (node (node (lf 31337759301641) (lf 711652308504789016) (lf 9003056039848619868208) (lf 31337759301641)) (node (lf 2056383) (lf 1008889885857513496) (lf 2056383) (lf 2056383)) (node (lf 48933972287513) (lf 1130531059349127182) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249001689) (lf 1153029265873731592) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548883) (lf 1153055660596461752) (lf 1152999579327774732) (lf 548883)) (node (lf 119309428007049) (lf 963853888912908312) (lf 1153030369411907652) (lf 119309428007049)) (node (lf 12953559197) (lf 7896107267041817853976) (lf 12953559197) (lf 12953559197)) (node (lf 15101272265) (lf 1098963531162615828) (lf 15101272265) (lf 15101272265))) (node (node (lf 84122371432583) (lf 3424537) (lf 135249863294996) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 105557613084716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 7895990176750040891422) (lf 14430052551) (lf 14430052551)) (node (lf 827459) (lf 1044925283906158628) (lf 827459) (lf 827459))) (node (node (lf 11745353871) (lf 3342675) (lf 108863999754296) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 1008916280780783688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436432397) (lf 7896161322331974303790) (lf 5436432397) (lf 5436432397)) (node (lf 15638257865) (lf 1071964473856475204) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 3539325) (lf 1153029267752779812) (lf 117108257235077)) (node (lf 16577405079) (lf 9371729694952907980816) (lf 16577405079) (lf 16577405079)) (node (lf 12544308436063486623764) (lf 1130531058946473992) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852679219) (lf 91268592222216) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 2105599) (lf 6493992581253686394892) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 864780749122306076) (lf 1153049061244076102) (lf 1279038238836817932)) (node (lf 2089151) (lf 8264852999531353325596) (lf 2089151) (lf 2089151)) (node (lf 2056415) (lf 1044920335768289302) (lf 2056415) (lf 2056415))) (node (node (lf 11476770955) (lf 3457321) (lf 127553416003606) (lf 11476770955)) (node (lf 7046733833) (lf 139646432993324) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 8265042151815214858270) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 1130522264866586662) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 3490139) (lf 118760544075846) (lf 10035389090457605750792)) (node (lf 12953460911) (lf 1144031966183538774) (lf 12953460911) (lf 12953460911)) (node (lf 14027382927) (lf 9371909858729212428340) (lf 14027382927) (lf 14027382927)) (node (lf 15906717924) (lf 1044949473161969744) (lf 15906717924) (lf 15906717924))) (node (node (lf 47830836387863) (lf 711647910458277904) (lf 1153018272770555942) (lf 47830836387863)) (node (lf 4362543129) (lf 9371900831738748370960) (lf 4362543129) (lf 4362543129)) (node (lf 48934106587159) (lf 747682759690207244) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 1153011673687425032) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 1153040261258608652) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 1008913529384468508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151792) (lf 7084360458003596869660) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523604055) (lf 13153894427) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3522875) (lf 96768029491236) (lf 86321394720907)) (node (lf 59926672416805) (lf 900818886352986164) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125765) (lf 900818886352863276) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 972874286937866288) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248239752) (lf 3424613) (lf 134155988795496) (lf 936845489248239752)) (node (lf 64325255864371) (lf 702640709660016656) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223377) (lf 9371954905720602493000) (lf 6510223377) (lf 6510223377)) (node (lf 140203773485231) (lf 1108013062084804712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 963849490866135056) (lf 7305793455477668479024) (lf 10671546515)) (node (lf 516139) (lf 7084261376612771282968) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 1107970729880502284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 7231952413996934955016) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 8560027918612425900046) (lf 9597689991)) (node (lf 3557138469) (lf 954849988058832926) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115941660810297348) (lf 9371900838335818137628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 16846258284) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9961448981879765196806) (lf 3227975) (lf 127554489745446) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 1144030862041055276) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 1044936279022436408) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801155093) (lf 3309941) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 134702591025317) (lf 8264852992934283558928) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 738675560167014408) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906709713) (lf 7969624018563054534664) (lf 15906709713) (lf 15906709713))) (node (node (lf 48929945329673) (lf 783709901133471768) (lf 7674728341350577111096) (lf 48929945329673)) (node (lf 1400987) (lf 7379481339386699038744) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438467608) (lf 1098963530759962638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577667257) (lf 8707754990291166740488) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1204357) (lf 25502318652) (lf 6051207673089068548108) (lf 1204357)) (node (lf 7969822186296669536392) (lf 1143997876692082712) (lf 1153035866970128452) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 8265096191712208519192) (lf 4362592303) (lf 4362592303)) (node (lf 8265118743802991411352) (lf 10403102742) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 110511187370117) (lf 3473693) (lf 1153029266679037972) (lf 110511187370117)) (node (lf 7046750245) (lf 109964249595948) (lf 7046750245) (lf 7046750245)) (node (lf 15503909063) (lf 7379508364282998194206) (lf 15503909063) (lf 15503909063)) (node (lf 876611) (lf 1107975678689460260) (lf 876611) (lf 876611))) (node (node (lf 26939175854093) (lf 3539285) (lf 134152767569976) (lf 26939175854093)) (node (lf 1450033) (lf 963886874261880899) (lf 1450033) (lf 1450033)) (node (lf 5436383245) (lf 9371909855430677545006) (lf 5436383245) (lf 5436383245)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 3441023) (lf 8560262117887677497380) (lf 117110136348821)) (node (lf 16577454247) (lf 8264952072126085890064) (lf 16577454247) (lf 16577454247)) (node (lf 134704738771141) (lf 1098963530357309448) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 17249067201) (lf 8560027917512914272268) (lf 2483101701)) (node (lf 121508719730837) (lf 900805692213452828) (lf 1153049061915164752) (lf 121508719730837)) (node (lf 1581121) (lf 864776894657429532) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1130537656955863062) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3506477) (lf 7231862349700968775702) (lf 7453250302387237781643)) (node (lf 7046897673) (lf 878307492130979886) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 9371900839435329765406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 1071947981182058534) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 3408225) (lf 17181491270) (lf 97316511015049)) (node (lf 1466419) (lf 5756068777307456864272) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 8265042170506912530496) (lf 13624729743) (lf 13624729743)) (node (lf 1648386740300103782) (lf 1044953871208480856) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 84023517438318590189256710) (lf 107212047745040) (lf 1153030367398641702) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 702645107706527768) (lf 12953526425) (lf 12953526425)) (node (lf 65426780905495) (lf 828747552983023628) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3449251) (lf 90169483231246) (lf 1105927)) (node (lf 999903581552459926) (lf 89620801224734) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8264952078723155656732) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 13288824902) (lf 1843423) (lf 1843423))) (node (node (lf 79174300680324) (lf 3440961) (lf 114360215797796) (lf 79174300680324)) (node (lf 90673421238059478307651620) (lf 954870335466537012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 1144013269854748716) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1062946279485440048) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422740499) (lf 3260777) (lf 134156257230956) (lf 3422740499)) (node (lf 64325255864357) (lf 7379400270195359711248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712329) (lf 9371954913417183887446) (lf 1712329) (lf 1712329)) (node (lf 16040911023) (lf 1130537662727225452) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 1008885487810928656) (lf 1153029268558086192) (lf 118208171532423)) (node (lf 1564861) (lf 8264852997332330070040) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 10403037198) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023639) (lf 8707691939896383438856) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 82473304375316) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 963857187447791646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377182341) (lf 783713199668428830) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490649) (lf 16510050422) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 87420906365063) (lf 3424585) (lf 101166881374256) (lf 87420906365063)) (node (lf 97318524510351) (lf 1008911876090232867) (lf 97318524510351) (lf 97318524510351)) (node (lf 7969930299079227113608) (lf 7084360467899201519662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980732527781374738436) (lf 3277175) (lf 7305703376888051138596) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 864770297587662864) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 792718755695558664) (lf 16309215443) (lf 16309215443)) (node (lf 15906513073) (lf 6051171642093026263048) (lf 15906513073) (lf 15906513073))) (node (node (lf 10330573011789929414664) (lf 864774695634100248) (lf 8560181064089500958776) (lf 10330573011789929414664)) (node (lf 1548349) (lf 9371729699350954491928) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 738675560972320788) (lf 14564384981) (lf 14564384981)) (node (lf 16443580633) (lf 8707800026287440527368) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1204359) (lf 1720444884563640414) (lf 101164465455116) (lf 1204359)) (node (lf 237595) (lf 878288799225069596) (lf 1153051260133146692) (lf 237595)) (node (lf 8523341871) (lf 9371954879332323426328) (lf 8523341871) (lf 8523341871)) (node (lf 1558297153620230170) (lf 1130494776001740822) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 900799099506311300) (lf 3408159) (lf 1153055654958497812) (lf 900799099506311300)) (node (lf 3825524745) (lf 117653515894819) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 9371756724247253647390) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 828753601303609382) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398543) (lf 3178841) (lf 114362363281476) (lf 44533509398543)) (node (lf 4362477615) (lf 1008922877850550356) (lf 4362477615) (lf 4362477615)) (node (lf 1495239061718728716) (lf 8265006135112823734324) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16040943787) (lf 1130517868967493702) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309074) (lf 117660831105059) (lf 1153049058962374692) (lf 7822230220957885309074)) (node (lf 1107989974287270038) (lf 7896071233846752313360) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003002018649834406084) (lf 140747891343368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 134149546344456) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 17248821441) (lf 7674638245168773726220) (lf 2483200005)) (node (lf 990895282651873420) (lf 954848888547205148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702576) (lf 1008892084880769052) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 11007123492) (lf 15101305045) (lf 15101305045))) (node (node (lf 1140957189) (lf 3162419) (lf 7674674279463350894614) (lf 1140957189)) (node (lf 10920940896786848186376) (lf 1008901980485435427) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333810761) (lf 810743593928343596) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 828759098861748272) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697043081) (lf 3514795) (lf 135253889826896) (lf 114908697043081)) (node (lf 1482931) (lf 6641512492847125954576) (lf 1482931) (lf 1482931)) (node (lf 999913480043151502) (lf 9371900858127027437632) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 1098997066737025112) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893331) (lf 864780748316999696) (lf 8707908129171172032550) (lf 10268893331)) (node (lf 12953526453) (lf 7379400274593406222360) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748119) (lf 936833944040112140) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537856004198) (lf 6789194527430081380360) (lf 1684415537856004198) (lf 1684415537856004198)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 129751902421006) (lf 4764803079)) (node (lf 319523) (lf 878297595452440606) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 16846028880) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3547567) (lf 130852890460196) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 1008905279020490804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 1008911876090232876) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 140749300785200) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3244399) (lf 17181818990) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9371648630159615164432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712273) (lf 1130481580922486792) (lf 1712273) (lf 1712273)) (node (lf 16040960177) (lf 5460866824533992112136) (lf 16040960177) (lf 16040960177))) (node (node (lf 1253401) (lf 1143993478645571600) (lf 8560226095687728234544) (lf 1253401)) (node (lf 2056381) (lf 864774695634173976) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 1130511268139532302) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001717) (lf 7674728314962298044424) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355901063) (lf 3162391) (lf 101165002326036) (lf 13355901063)) (node (lf 125355399856260) (lf 1144001175226966046) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 954849988058644510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474257) (lf 747687708499165220) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671497359) (lf 3440973) (lf 118759067680816) (lf 10671497359)) (node (lf 105015240155279) (lf 1144019866924638272) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443753096) (lf 7822284274044454305838) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 3187075) (lf 7305739405685070168100) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 1008885487811002384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610195) (lf 882790748243132424) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248690353) (lf 8559928836122088685576) (lf 17248690353) (lf 17248690353))) (node (node (lf 84122774184073) (lf 900803493189935128) (lf 1153035866164822072) (lf 84122774184073)) (node (lf 532541) (lf 8264952076524132401176) (lf 532541) (lf 532541)) (node (lf 14564384969) (lf 792718756500865044) (lf 14564384969) (lf 14564384969)) (node (lf 17248886969) (lf 8707836055084459556872) (lf 17248886969) (lf 17248886969)))))))
set_option maxRecDepth 524288 in
private def p38407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b42e45389808216140a9846f0372238443fc97f10fd4e1e31985c8a6ab117c027847c9bdb23cc6f687c286d70b8439c436586d60d941fa44db8df2118426d9354a70b0bec95d46ef8dde1ce29c1c6ef09151f1e3e386b8a703017c9b9439787260e5c1fa537f91a225ea9bec981128a1a6a6f6c93312f1239e6f688e6a6f71f0c4b5897192fe25c23e2c7c5011900e622b803908dd4dd622f9374a6f304040a653019126227a471c2c907e91f1698088e28f8308d40d146918f8a1a443e0537780724bd29bac05309ce11fa9b9c4590de216c4246537185fa4aea9b7c20f01454db621a866704ad4dae3c687c2a6d323cc9b4870a9087210c4705369926625629b3d2ed12a14bd622b86c70b0611ba2e8c46109a64bd22e7c5cf0c5617429b2c5f926c715c42e653618f2a1b6c35c52f78b0a11ba2cbc6db0b2e4bda92fc45f24bd4d7e37885b7091921964998864a6bb08149adc07101410e8e380807509350e861d083e107454d660218133262d21ae4ba886aa6af1ad435493558b86126a9a9c01303b922164b18884a6a313cc05143858aba4b921c0c38507b20e029a7c2210c961084410925304954d3632e848f0b914d2e0e386610b994d260c586430b454d1e2ad93458cae1a22412c6630e8e209294bc433252d4d0e1ff840919994d06021809b003a035a99fd33f20fe07bc889533f83da07cc84348518fa2214299ed33d267e436c1559114a67f0abc15b90d0a67b3e747c982ad1f194cee8b190e506b6424299ccf811f3e0d6c7c6533784ca013413d5335883219349685333a666421c88981e321594cce999907f03d641da999c1f103ca4292998c15b03354cbe2b0860f10721a2a996c0c525ae1cb416d932b931622d64b488b485071b7c1415329815a034a993c105005d412606290488903117c36f8283032e1202992c42b07354c8e0ad81dca64320f4345490590ea149446f8904a63f210c4a8531d82b6068298dc0ad02214c6632e863ca62f02b406b468d8c42189429e468b8d1a188434548cf87aa237c467531588be1b6c24086430b3a110a12cc43104b108fe111823e91d7196c34245738ae61e6a421c84311d6122a989c0210d714c46379848b88b2122a987c45900d612324b6c96312d94c3619f83f4a6170814966530980a60672983c2670dfe1ae22dfc15f0b7e15ea982c6570a7d4c0e37f8073051d4c064c08860921724cc4854907a5da241a97fc8eb12fe217a97ecef506aa384297dc58b25f3262448ac97d12294bde22f84e925eb012423f52f38d72204c3cc863c930b105c21d4855930a2154978c9370cdd4bbe1fe843c890f116424352ed92fe23aa975d2eb25da43bc14890daa5db0aa414e90cca5d7433c880829721cd4ba603780750a7d4b9e040853ea5c7204c97152e58cae1a12971c7970c794b860ad819c81bb199c21a882a81b3036400a80dca5bf153c0965261885a4982968d2d10cdd4b76408865f0fba20a296dc827071a0c4a96cc41712454b5e204872d10314b561ff864925a719c4968c43f259f24f449f88da84af089412b45bd8bc619b2229c5bd10ae2282118c21f0cde161c11841a58a0e2054331874d10560f8c390419f833e005c0d2445184ca011c36e836f0501029622983d708a1028e052801301454b3603880a2908f014c23d48458022211c42252cb90221f1c414862b0f354b2633892c790464b164c88934911f25f444752878012000494352c3886620b2960c6d108f1218e9528862a57f099c14752bd84ce1c14147487d87762032428c42f104d166e428887c8b2b16542cd863ca577099c37d828ea5731ecc40552b7867e0e7295ac0530341248e1ff843e909b213449185ec905b204441652b388be1202958c45f04ca015401752af8dae11e2956c6d7090121e64c0887892b725fc4ad4ded90a225ba295c5270a56171431e4deb9bda37ac31e52ab8dbe015423e48a9930222a2954c585181902de11480b6a54f0be417a83f4a50f17b4943846ea54b258c491529f8a5e14b4188485b914e19c442d8940913b4a7c44e52a38e620c42950c10f06214a7e4c98934a53b06540c1802ea53705fc0c7802e847b190c11e5299a1fa416429790fa84b31994112810f04b14a5e40886630eb220aa94ac40f089d4a261119288a527239443dc96310f54a464c088e2a51f24d448cc99312314a3644989369167261c459528ba4b224da48ec9191326260a42bc85712394a26207823ea50f238c4c08920904f2044413528591c626044a95283918a25f44c4528190b2263293fc991130549f61de9250a4f70e941f48314a4f309a413583f4a4ef0a5c8715275a4d210f2939c8d51127261c4495271a4d210ea937c46308ca18f2936c56b0b7949ae10f8230a4d3496446a5267882206242215265847e08ec20881a0a4c7064410d5261844a071412b525f8db611fa46ec85b11b9250e42189430d3522f64b488bc9173264c45c525d844a096292dc5710b4549664c38984a4af234c92ac9931139494e4cc88a5927e22924c8c993132149462068448a49f26444c988d2a49b105c1fe821f063610fc06088db0466216642c8898a497087c0608233249304b4923c893130e21c211ec223031608f2221c2230479110622183c50881491610f83fd0461490e110864d0832092a920c72107de18f291fc5070a79) (ReplayFast.packedGroup 6 0x97c83d90192142054c01d80a91089507e86b940b282a4b6ca0c8073283e5086996814aa83f41b4a0ecba72837435486c85b3214150668669417a1a20a8486d525f8b3a497aa0ac07509361a74024847ca8071fd487253f380ea25da96dc04907461b4423f860d25b601d49b090d6a5b74b6c024814b013d4b6e1d18977230f1d942a043a3a1ae0e8c03a93888747435c9c4804920da435c24d83a30d3a11fc8c3820f281d49ee215927aa30f183410a859d101541b6a0a906d00e2461c4bb93f3008a010c024940321ad41b6038918712ee4fcc0228049002e435c96d820503ba10b492e862b0c42196c30b87f70b4d41ae836849f20d5505603893f3002e264aa01c205012a500ca05d05702324062a01cba727ca4fac4ba85a117522e942eb90d8a30f4fcc00b8071132601c4101940321a122ae4558288a06f502c8c984b5230d40ce81b84b52065504e37e849aa82341bc254906ca80b41bc25a906aa2d745b425a916a920f241c2a953f3a80a01c49f990d0a81f436c25f90d8a81b203c3ca880ca81712a424f918aa80b01c4a0189770a821d848725403a1b650142a0940325ee502615990ce86ef0ddc2cf540780762112a02c97d21b6500e15090cca7f3056c4c953eb8c5618cc29f53e388560e729e9c53f08c64ed6284802ea713436c25490d4a6c3436425390d4a6bf033c0175197907e02928c8c65b24b945e6320823a92ff25fc8c884a9232d459e8b39179053245b28b3c2a10566459a996c54125ef0bf4972c6ff257d4b6e96d9191093e462296dc4b3094e461a932c83b0149492e332843524b9490643d8010932707744c3c42d1303199492e497f897e129c8c9497d8e0a126a4bbc6f9093525d6972865727c525a60f2938892c7117c9da448184ca12024a7c42f25b5253611192649297101c9254949844a4f4a4a3c409265924fe40a9240927b010c9fc493380de4faa498c45f26c124be22c935e848f0884123424d8442093213bc25d04ed08ce10f8232845b087c116422f843e08ba127c221049d092e110824a84930884124428984be0a22246c4590919237e25c92f6914f237c453489b91be226a43ac8df10e9232e49f88ca920724fc49e48d1927e240a429c8d110a521b6468886c90cf2344433484f9266213a492c933124923ce49988f2910f24cc443490192d2240247cc96911f122be4b488ae90e725a443946cb92fa1b2a47bc97d11ed23164be88c49193261c46448bf930e22fa47ec98711f923364c988cc80db264c036484b92c6212a496c96312ed24264ba890891872604461433d93020cf242ec97f10b921064bf88408d97253c365469b929a1a6a495c94b0d3524a64a4869a924f251c34d461f9262187a487c92b0c3d2436496861e919b249c30f48cb925e187a464c9290c3d15be487856e918724342b743d5919a0f52460c8cb07a922fe46483d4867b230419e485d917e0cf2425c8c3067901b642e806c8023212c008484990920042420c8410021213e427801090a7214c008538d84464e329c1c06527054d5e03f9356a6a3083c9a843a388c20e8a9c0c4af27010a0e1328282a607099c9814573902615ca2dfc4650b7d20964088824a62301ac988484788be211a957c45f255d4ab622f92aca583117c9604161844e05823cdc8130f350b2e13482ca90532044414482b902220aa11cc223047108ee111823a8483088c120428184ca0a0213ec26504f909fe132827e88f7117c23d4721902a1c8224dc461093515ee232857a84f7099413d4255844a095212dc22504b5094e1128252a803102c40b447d88be11f223cc45f08f14efe33193be8b8f1c042e3538580f24e129ffc42f25b9037640880dca557117c95553fd87d20f8c1ce428f805e1aac14753fb837a00ba9fcc13d01354fde078802ea7eb01c49f9c20301414b3610192cca7e301cc13382fb051d4fbe3128542a7db1d2c3c253eb826e026a9f4c74b0f114bde02092f6a7cf012427a53e58c424f8e312853ea7c31b5c9aa53df8092028244cc89907aa24fc466430784ce4c0c1818307070d22b646888aca7bb082c02293d6870f0e1c1fa53db809213a49ae53d98cbe4b0a98fc6e9263d4dfe3e18889a6fe22229ebc07301414f564ac870aa7a710b412953d18c66174a9e7c65d0b994f36133828f070e4a9a9e5c9371227261c48952f788ae1b0497b53c9a4e610e29e1c459278511be22b846ea78f1ba424553c5820e00ba9e1c5b309194f06058863ca77f1d6496153bd82a607940dc539584124e5226dc07f09b54eee29c863c8b8f118403f85c709354ee638b89458e721a6c4ae898112894ede00580eca76b014c23e496192ee258c4b0537188364b2632592c8801b1bb438b87c312e625ec4c088d1128a222434d800d037115169b885418a8218b42a253b38d8e16243d4486992fe21a24afc97512bd4ec61059394a6eb1b449ba53af906a196434453ad8202028a9bac59926e9231e4c988c707a94eae0a981e50b0a01040bc53a983de161c2f653a5a74a02329d3c8d111114e9643388d111ea122622c8488a747062406d53a18416011404e539f8c0608529cec7d707414e6e0ff80a08b53011404d45a58b4a188c2d453998f961ae29cbc8e70f514e5602280a0a7271f5c2e7447f88be11fa9c8c48b271f03b443588eea71b190c11d538b8c66)) (q (ReplayFast.packedGroup 6 0x257c49680ef01da1f0c34880ab0d2a1e4421088c9132a1bbc41149098a8225d43a88a13121125562a089750ea2276c484c71327310bd617a800b21a613ac86d42f580060194005849d0dd2122c976895105ea002c24e86e90e161afc2a2d40321c10e5e241854085eb0bd415990d085eb1ba4032848b25da25441d190dd219e1dd4872400380060e5c86a4003800640e486a4003a1aa435c17a811f01d6002c24e84d312ae000c2a9890912aa0acc86986c10e161b9c868838d21c5000e269870500e64afc2158461023e0c5c13390d30e961b04170849d0a8a437c18880430dca0b1c385802f12a625440a8929110d221fc46f907b27f2428403080ed000611bc2f2906692af0bd415983bb21a10bd617a80eb00e60e5c9969176872f002c26e90d885eb03ac039800b093a435c8198113231a502c71f8e4121aa4bdc49e84df09a61c1486f81df21b6434c95f86e50d820bd4385895312ae4a4495288df20f607fc850854f0bde16d406c90e3046a0e5a833c5d7037140ce867903301d601cc49e90d70016151686a84d30a8940ce075807325ee40cc2a09039a072002a832c50b119940e626f90daa067002c075807325ee40cc030849d21aa134c86f90d321421b9436081ff20f6237c81bd2850e1540ce86b800b01d601cc97b8097013201cc133849d21aa1184269870521be434c95f86e50d820b84385895312a24a44434851711be03b480c907b014e00bc0bd80d49157109c22740eba0ae433486b80eb231a22ac005849d206613cc27590cf21a64364032931105ce23bc43580ed000623b494892f50532434481ac7f921c140ce819829d21b540ce07590ce9157002c45592eb01d703ac3bd90e49157137c86a420b885e0fd2075c0eb0416002c45590cd21aa436c819849d26224bb44a890d30d821c2a455c4e921b103ae07590568be34dcc2d8943481d743341059033282e435c005849d0be203ac2ea800b093a4354a0d931121ca23c449687e90fea438c9b590e081d701c449e940b21aa116498888ed11de21ac031825f203202a4075824303ba4c8c0a8940720f522161ed823e8be3002c101820900c6175424e90d520f6506c850931111e222149de43a38d7a1c2a105d0cd20ae002c26e941721b201d486b83a3041624f42f8437186e2167a105c00b0406082486d806304be077c22b849d21ae22ac05c90a11c7a41ec02088df0b0a054c47088e5108221ec95280ab041522ae86b85f18a2e40621d1c00b09a6434a105d3ab02ee17c42f68403046619ac2d788cd112106ee83d90d103e24362005c00b00e6082c05180a1008625f4a10400ba0ae433400583a303764c4447a88ad0de6019445550178d8e11ba455c28905ce433a005c00b27e643520ddc00b27e6461a005d05725d64334836820b074622ac0518113206a04f486a903700c24c4447788f110d62214a0c906501d6002c05481bb202e16dc3f79038a0cb0e8c86b931111e224b4476903308b241b40d790192846145c02290d324be438487287e926d6438a81bcc0f0b6e16cca0c90e30fde436281ad06d214122ae10590d700ea028402480430a8b507c80c43a38416435c2a283a320ca01cc4be93df20d50e8e2a283a30416435c45588030a8a435c10588ab27e641a414c918720cd22aea0890352809151610588ab00e625f481b80730142010c0518545029540de455807312fa082c86b93df206d42e685c80ec915745ac1d188031155464e0249428915743448b588ab219a461ca19518d823e433a8b5c8ab271142de3168688a0671bac37991929157082c83690d700ea25dca09849b0dc642dc03080a101460124021811322d640cc054918d05de03b443588aaa31b467425a918ca16f4f7c85b5035809201d405043a3a1ae4d8403a8977281d082e981820f041650b41d1903520da502486a87f70702428483d90e1284e0d6486854279a4616dc3f590e2a813083c0219431285604f4a04541d881e110a981d057260650b41d1906d283a023ca1386fb257e1d2c2a05427a06a41b41d1942d283a04f498194370412435485090d90b664f94a138d470ff241ec2c390e0a86f433486894338532433a981d433285a15043a59302a8134344a0490daa86750cc82b543591e24a942f75433a85a0e8c81a906d283a04f4975541d8a822524a0e943301ca506c3a58d08a867506c6565431841e5062a17c34102c150b603a897d12ee40d4a16813d21b6433414e90cea85b01d4a0ac043013d0e8e86b83a3282950ae039809e92ff099c01743a3874625fc81a80430da2183423f5389a712435aa12c34502c125fea1290350086435c4bf94298da211f2a13d3eb0ff2168aa12d0350086435c03a897709361a7423f860d281d459e8b3918122d20a748ba5035a032435c81a941f8a2e434aa0ad41521aa127c869541580ea25dc86984b521b542e64358848a16f42e425a90b690871ba442142fd85fa4c0a81ad03520ad4b6e1dd83a0a06b4b6ca0a93f3283e082c107859721ae502c2a08765029640d2a0fd41525b6435ca0593f320da15043b2814b2839505696d9415283e082c10785970a82435ca059035011e052c97b9418a06b0e045c890d120f60d648705017a02e16cc81a541fa82a507c10490d728164b6c836941d011e052c2a0942525ee4332a12d0d508b24c44476942380c6) (q (ReplayFast.packedGroup 6 0x19843eb81d90b9902d632180b5015a18f41ef823e83af07440eb802eaab3192c10f88c8aaaf0b1c1885555864e02140985553885a19840ec8256aaa319243258d42aa9f10b40e28252aa9b19840e38254aa9719840e38256aa9310b40ea8252aa8f54d4946866eaa8b54d4aa1d28d0ce15506339812d10eb21d44a0553f864e0224098553d8c6618b42e643c9849a0b7e44e866e85b30b7c1e482d8aa7717e4a8355399322495421094ef049a1cc406f8546a7a319749e88546aa6f1edc0d3934eaa6b101c0608232aa67192c3268ca8aa63484c7fa84a5244954be24f84b71fa154b625b84b5200d54ae90b8fe709864872a94c0fb09321502a93c72d17c154963978784aa471e9c40d92f92a3d548624c802eaa3f15ac2ed858eaa3b1f44412551b83120e02a85c3fb0636542a8b7cfab23360a8c8b755198c3a142c2c643138cba12642a3430f86260f8c187551783164e32a75c41129d55456080874b06620c42a89c82f27fd54463e793beaa1f51e496b550d8632542e16082daaa1320d4a81c7492a05541e0c585a0aa0b237430f5503886620aa4cbc9971041493e9278820aa03184ca4c54ff907e52caa6ec83f29b953f6160831d128d53ee2bc8160a9f3011404f54f78c261a1aa7ac3c329e953661e194d8a9eb20f422654f38c461732a78c40d077a1132a62d4c5131153be2108653104553b628480b6a9d7062411c54e98db209faa73c83d2901521e0b19486a4fb109493e545d880e51743d3889b131e53423ccc7990af54a8e06f92a29163231c45882d6a9cb19049a254e3877e1132a70c6d904f9537e41d946ea9bb156c309868aa8af18fca2b54db90664a5aa6cc40f0899535e45b885904595356212832f089d534e39884830a8d49f6196927ca9a31cb440d54cf8cb220c434354cd8c8252e2a65c55f0299531e2af94c6a99320bc94b54c78e9604042a154c5922a163aa55c5092955530e1459324a983213c49554bf8f3a5002a5ec41b104152ee1d48984a97320e49a354b78c2652d641c94b38ab61a2a4aac42312a952c631f94af8c0a0e12a56c4050f4e205a3acc75908660c42a55c0f5016d52a619f837ea94f49a440b54a591962632a51d271102d52863db81a70741527e21d949da4d22062a4dd4510a39526641c9480a92f06442d1435f880a0d7c40b54958db611f2a49c6572923156c342548f8e960c322bac57502c1245e44d8916a91b06241bf548b8ae2172aa44c4970d71521e3ce837ea90b20eca41c3c3014952062ae868aa68b15749a2547f83220dfaa3ec079005d51d63209474a8f720ec2275479931a240c3365477877e0292a3ac83f268d51ce32d9260a8e34cac16b546f88460ee4226546d883e1084645545b8862516aa35c421104251a6929824ca50705ac935435fa5060d7aa33c197088551964658998a8c724542c554618caa17ec343545f8c8250721a8c83d28b10b761a882dca8af1954a2b5453a8a6147aa2ec401019a05cc11654598c0a5162a2dc0fd2321516631f8686a8af17cc343545581fa0c42446c88d03e9514e4808896a8a323444c6544f93162404290488d91262232928c42307624942a26c05104f5512e0d387b7073d51263969052a88f1b4c13e544584fa09ec34e8013257d510e320823ea883108c1db844ca5bf0314072831d049a4b7ca1fc873114550f60ff9322a877011c13f53f3a02e137c0e680a0a02f137c9f949638da2258a3e0c589202d0c2603c83088347012c3e081a324f24d7aa1cc8c711620b6aa1bc03509764c0aa1ac04d04fd50ce36e827ca8231b7ca0854318cc24972a16c04d02911f0602587c0a8531b7c02a827ea84f014436e83790501508e48d85b8a843013c23d541f8dbe0154959541b8e3e0b2aa0cc63d02ba15eaa0bc15b06da0682a08c05508fd50262cc8846a80f0154942525f80a6497a9efc6d127bd4eee29b93baa80b0db41405403931e206a9fcc33f073d4fde9e193cd0d3a09fa9efc4d108f94f0e1b4827aa77b245448753998dba0a0217ac2f5013d4e2619f842b073d4dae31085cca6c307040b0532d808e4a1298cc57126314c0e2c2846ea56b07fc04d52858da609fa8cec31b1675463636f827ea30f25d42d9884d909a23c28bbc0710406026a8b5c04704f5437e024809ea143010422b815324824eaa836c073013541ae32e85c8a0cf01d426f809ea0af199412b5039809213ac04f503582b64fdc991430986124b92819c15303c606d24bac0692785255e3c692f50f8624b44724955876e1122001c00320ad230645a88c0921319bc46489368ddf01949c182eb271d1a560ad92b48d230cfc1bd45f18e064afa2f5c2c90d71167631586330a8503ae318863b0a7d002e1758738800703ac00180650016127486c84f309d2436c86986e90d824da424542f58c2a026a0ddc073265903be2ce92b281d7000c03290d7090603ac039800b093a175417a846709ea1bec95f82e10be206ec1c6838b1c7a438ca0d937301de23c495285eb0b0640d22f8c003090603ac86b8073265a46320ddc00b01d6000c24190d700e6175417a846709ea1bec95f806504ce127486886910376438c1cc8955214202640f58908837743442ea85f103be07ac0dd93f921411a4671e80730df64afc170849d21ca03bc3f290e281df19ac03286f126e616c447788f110d6) (ReplayFast.packedGroup 6 0xc246bf82670c76089c31882291b56011c9d6c02f08c214fa6d5c2a91b553b2e9d68d7f1dc6099c7238227045255d47978ecb08c200bc02395878552435aabacd7f1dc6099c31d82270c6208a4aba80472b0d55d67238d7f1dc64eb4133957b2aea145c78382a91d11561e017958588c214f2abad5751b554eb631d8d7f1dc60fbc31883e50df64afc188853d07ca0fac80b84df275a36be1dd81cd1b5d548e0b79522ab0738fc1528e4a9dc7391c49f8ee32ae21db473d557b844e08a422f8049005d55e65ab80cd16f14ac6359872e9dc739746d38229044e4ac428b8e509b0b011cabc4d7f927e391c771957b1afe36143ad8eca9e1f3c3c6ee83091d4536166e18d8d1e5e089c11485171e0e4ac45424d7f9dc639a46bf86310c6e36141c58803071a1734ac0c71512ed361649f8d851c8e0ac47254daf8fae0e7a6c2c76d1b3d35fe6d7957b1b0a35647238227045255cc95885171afd3aa636683eb0c6e1c6c35c87f90fda1e6a6d7d57b1c8e089c114829b2ae636bc75492b10a2e3a8aabfc265005d55f61588eeeaaf73b8c734956f8ede24fa9c8c63b0c62151a7aac7c126ee381a7a3c2a705623a12799d2ed0b561232798c0a927213c2e4ea85d713993b8e72382b51ad53b5e357872e9d9718ec318853c8ddf02a408b86ee9d6b014c998448d80be123274bc2971d013a462ac814e9bd7117c23084fa9bb7175411386290c6e08a476183711bfe16842c281e51416281c0174371844e088c3148637033a0dc40cd4dbd844e08942e181dc9b6f017402d8e9b071638826d2c2b7055e3afca028e8089c31b5c270847c9b231a9c397493f927e391a4bfc0c3187124fe736897f127e35ac6d280491b2136966ac8049008e01146f58dab0552370c6d287f11ba136966d28dab1b760f7431483eb0c6e37341c185a71bb524fe6d3897f127e0ad428d8f0700aa2a161538e8e927f0a9c49f80832ae6089c11492b10536146c751493f856224fc37a82d112fe4afc6db873f150936de31886371d0a0e2c1c68e1b1d2e200c74685cd0b6a07a41dd8be4950b006c1ee83eb00a21b4ca239307150a1eb41bf4a8587d618dc1c68eca927f25fc00c801b07de18ec31883e50c5218dc49f8a85061a3a4415382b5056236f41f586371b56370c6db86d30df60e3476b4dbd8c5218ec4bf86310c6e24fc1f783e5150a0c3474882a7056a0ac475a8019003636f428d8f069b7b36f428d8ee29b7b1bec1f58637071a36f43698ed78d723b2eab3879a9d6b006400d83eb0c6e01547478ecb1d093a461f783e5150a0c3431486310c7618dc49f897f0032006c1f58e911d6a119c6e582a9054a36346bd8ecb8df61b441c686b90ff21e6a75ace911ab2146c6bf4e9187de0f945428311020225fc0238deb00920fbc1f28a85061a088c31886371d22372c6dd82a9054a3c1c771838d07164d4478b8e271e0617342da8c3d01862df2748c97f008e37ac0228e910a3636aa748c3dd0c520fac31b82a9054a146c6e18da51b6e1fe49a88dcd0b460e0c6edc58906b633426e5cdcb00aa01246b74dcb9afe011c7444da391e62592542ca851b46372c6b79573056a4afc37d8e8e9b97368c5429573054e0aa495f86fb1b19371e32683c89b47369c4bf8a850092368c6dec51b1d11368e02482a90522146c78392bb1d452a161148227256225fc0238a851ab20a6c6d792bf0df60ad46e14a858a3635fc14d8ea3257e1bec15a8f068b8317041cf497faaf23d1c1f7822707ca08a4765897f06220c34133802f08be2a146df8da31b7a370c3bc8dd09b47117c6c8c51b1ca12a166f582231446117c6e38e911e16030c28b89b71e6204e41538d9092ff37ac1138229150a368c4bf8f5505d23ad4147c267051d25fe542863b044e18c411485191bb6372c799853d05d211844bf8ea89bb718ec11386310452376c133802f1d6f11842a34dcb845208942af81109b472a141138229044a371c6e582e905d636bc6d18267022200bc22f855f1b7d37ae6f5956f1b8d37ae16682d11d21376e6ed82eb05ce3ada6edc63b0c6218a431b8ddb05d237aa765ced71d9636ca7a3cf471dae36ccabc8ecb9d02089c11485190a363b2c761845f005e099c3528e9b08fa1394ab6c2951aed3d1eab68f472afa55e4ab887632af555e611382292af155f66d78291053a36ac9428dc2aaf7089c1148dbf0a324ac4754829121ad55e613f82650d4600ba77fc419087936fe6df85190a2a36ea6dfcdbf0a363bfaabbd57109d655ceab98291054e35caab9ce7f053635baab8d57105520a7473f55719d1e0a44758556d9e8e089c1148eb52ae200bc132956caae33d1c75a956b2adb0a447484f47844e08a4133802f0d4655b46e38f4704fe3a427a3c45f1e16145c79882a90ec63d1aab6d56d2ae255ccabac2a91b8555ce22f95711b7614543b18dbeaae3117c28d85191dfe0aa43b18f06aadb1a8c22f95710a3609fc7444dbd9b8e1c1c6d987851b7a55b2ab8c27f1b5555b66d9829d1b5d2a161138229150a2a0c0174dbd844e08a4133802f08be36ecab68dbd2adf0b3c6d5556d84ce089c11482b51ab2011c017956b8d4609fa6dec4611b7a128c2ab8a96aad306bc124484d8b6221349b9556786de09f2ab2c0cd0465558e5c485e3170d558623284610b95557e36b86d50b3d557693a8818aab7)))) (q (q (ReplayFast.packedGroup 6 0x18c403b854686e300dc10e8d7f00261b3414083b507ca0fac1cf4245848a3c3c74d424585360a7c75f421d809a53a201bc0eb043a35dc6b780eb054a00dc6bd421d843a3a047a387ff1d31087615582a71d7e1ffc76f413baae63a6cab68e80806339b43b88030806f1ffc6cf40319cda0f7407584e1006e09b436c94e900a2559c018827d069204ec10e8dcb1b1a36246b08d970d8212e498188e510f625b49d593b31aca1e341c78d9a843b39a41518e42827739b401b86d904fa0d24270956707ba53a402a80510b4a00c4026826d062e03ac31886370716034c1c685cd02760dc410e8de51bc2374c6f78ddd2aea09149bb43719c5e389c6f88e2b1c7238d436094370b0a1e349cb421d80b2087479b8f031b82381c79f9575022a07843e28f54843b08742da8f4f1e2e384c3609437048b4a4c9d5421d843a088c112837104c2098c54f8a4314e6101c12288b086e31b9c70983711b9d1b9e4318e0b1c1e380caba86e712ad218e1b88dc31b9a36ecaba93770f1a239a1b8c1e900b2045405490a11e0e3c4caba93a910c6023209dc6310c6e17340188dcb1b1235846ac8d651aba366c22b93ab0b0a054c05480610b6a21dc58a8840806f00dc6fd40d39b4e01e409d403781d637dc6b98371002601e46ec8037022604540698dc2806f0f7427080eb1bee0e2c70d8d731e6e0dc40408f250b6612bc747803703d2016c9d2437187ba13840758df70716386c6b98e8f006e3cdc0f4805b0c6218dc1c68f4f0b9a0dc4434885f011a1274257897d1e4921a62da81e900b64bb4434887f27023c9495e82e105f637649db81b886e303ac6fb8d730446044c1b88dd9022a03646e1413b82760dc26b9c2af1c7d138607584e11ae636147254d739af636ac6c644e181d653a43bb8d7300264bdc70e43dd81d60f741f5877709c23a1436c94e900a209f41bf87f71ae6369c7444d739bb636346b982a11af53a2631d87771d0a53a400986311d953a1627080eb1d0a35ec6d587711b193a162708e850ee2392a742c0eb0ee23612270c77701d613844018e8489c353a402684e09d0b18ec3188df71b4e3b2c318863b25ce37da069c2230452034a70ec6310c76369c2a14df79c3a37dc6c64e7f8096051a473c8e7276537666f282af1bb1386e71782af1c3537ee0758d6a9bb7376c6fd4e4b9dde0abc7424d85856e361270ece1d1d620a547474e1d85460abc73f4dfb9dde0a8c74f4df79ae60a5c6b74ddb856e0a7c7584dab855a0adc6b74d859b1a0aac747493f839a08521b8c229044a0bec08840eb927e1dc41b88e4300e603ac7238d852b050dc60758e4b05260dc249fc0eb1c9639a415683718c5238fa075c3bb0c7618c4075893f06e201bc039807500e23874710829d1bb50dc649f80eb044e08946bf8043014236146d58e1703ba0e3c1b84dab9b560e2c70d8e21055238ba6edce2f1d52151a49fc62901d6385c1c58e3f0ee224fa314c04729d10dc6318863709be13cc2e440eb81d6010c27040eb86e203ac49e84e081d701d41b889330c5203aa49fce43052e39a21b8c6291d1237dca748629034e18c431b80a1013624fc0998e8b1b56137c27985cb06e237ec00182911bb63b3a745c63b044e18c41148267275937dea7486291d120284abd82671bed3a2631d863125d136aeab88daa9bef13acabb8dab9da63a5c74d46298c5204fc0a18d7f00e61dbc92046299b56028c04d84ef09e2136403983711bf653a431b86290b4218c40d385cb1bee3a2474595871d1a0a5c79b4e8b9e4a0a5c7454e899d120a5c7834df79c160a5c6fb4dfb8c6e18a42d08631034e172c7568ea71d4637ecac3c5b30b0a079460a541590060dfa797c4a509153c8609f94149d974bdc2a14da785f601e497b8da69d87194c1264da78c7618c495e853c89c313843ba8e7a89c313847978da69ce3102c40c4dd7a4ae10f26d3cd7f00f618ec318853d1afe01e40378d6b0ede3cc2377ced309623b1a270cf2f1e421ddc3b785570dde157c6bf80131b4e35ac2708e689b4f36ac03a80a3041e3b2a270c4bd098a0ad476184e11d9d1bbe1f783e50622391c6eb8da71ce239a414e86ef1c864af472b5575897a131478152bd81024af2ab7c8b511b13c867978f20a483391c734829d1c853cc67988e9b056a3ac2798c29b05463b4a797c75d1cf53c8631d86310a853c3e1588e9e9d53008401186f51d513bee92081789dd31f3c2e44ee39afe391c6d381170242375c0378d6a9d973b8c76584a309723c82771cefb1e0e12b47814ecb9dc63c926d5c6d70092139423e4d7f9b56391c6bf826504ce55c26bfcd7f1dd2011c76595891c8d3ba67658d7f1c8e089c114802f05660aa4787809b0d463ba2787cecb1c8e08a4113802f0d4624fc6bf856505520acc0508ee99c7e392c1d982809dc7128479b4ecb9cd236aeab7893f927e3b2c6d58ee30eb63cba771cd7f1b56391c49f8ee30db2011c14082b3076a3ba2771cdab2b0e391a6d5cd7f1dc6099cabd95752b1636ac25484b51df536aeac595751dc63b2c37f92bf05c2391c6d581250e6235fc133957b050a563477d8f0f0dd20194798558d8a2e36aaac5ce472aea3b8c6bf8267044e08a4230802f008e56261548e3eaaeb24fc7718d7f04ce55ec765875b1b56145c7834dab9d9624fc6d5875b1b8536ae7238ee31d96) (q (ReplayFast.packedGroup 6 0x10fc46a9259067e096c7468e2084b7106c8c983ff087e234c92a8f1711aa224cab4919307fe106c21f88d31322096aabec079257d3ab68c98eaca94f529c21f557ba94e4b62abbc60307424af49c9425b867e10b454281c5073e1edc38188210c8e096c08592be9e2f194c78b55758e621e12ab9c3d706fd3a6674c8cf4a6071c5498153fb83864fea75fcebf11a955c64178850aadb0394641924d185d55a66419535185d559e6649535189555560de8574a64f042c993553ba4ae092aa91c6631055541e2fc8571269151ae20e824c928f0b044a353c5821a4f12961c40b292e49aa084c7130f62202a081c10902051f6619f822308220624710837b0dba1f6413f92c3009a51aaa68c0e5083a3b2aa4bd2812801523645a8896a6374c6c0099316a90f199c930547d91ba4b62965c181032600ba954c42f067e1c5441792cb10a21f44954880d27fe1cec3a08d59073a0e7c30a83dd260e00b40ee546b8c420902a33d273087d50fe0e28dc0a87b495c21f5437a4ae09329ecc417083232429dbc1d704ad1d162ff8744a7673aa466453ad8dfe4eae03e92bea7530fa41ed83ef0bd54e961f483db06f9040e081802ea72f05f40174eb788c63ada9c8c3430f354dde1be837f00a209fa989caa515521ae2965c3430f5a4b2a981c61510154bde195843ea5d31f3c9ec52e78a0e1c8296fc341005d4aa63d88806a5271c543c048e78812239ca9a487191fa21c23edc6330a791f6621988110fb61f642f55283a04e0a5c80d5241a276435c14b90ea9eab110c7aa823e8bd749e42f583f4a3270c8c1948cc8a14301349424f558096035a7a7d27308813d1e1948ea89e7f1d7c3ba88509e6f1c5441787889e6320bc5394f2f82464072792c45f08c213d278bc0e504993c4e23195849e1f254497693829e0f495c21c4f03809e4aca77dc0b305953bbe333843510591d563aa86b89dc70c8c96c4ddd8c863772468c72d11a13b7e758871c9da7237421e4ecf8c16541a765c65104993b1e20c824c9d7f224c4314eb1905e547238ec71d1a613ab667a8ea987fe4b5c4a3898f079e237421f4ea7916a542a751c32b08813a7e2088e029d0b06442d2471d9a8a0ffc1da8e850e461c7440c898d131e216446e832b08820ebc60f833f1c42218c63a471d86561c72742cd45076a0cac7428c1f075e110446a92591d3d3a16742833f1c4231d467a95351d1f226c4c792d69d0b0cac38a83ff0f621eb4746898f11ba110496c843f1a32105420c8e85197a1f7c19f8e8f073d3a7e96b8cf49d3715249f64b31875e110238ec3ff166a2cc43d887ad1d1a26344c7885911ba4b6421f8d19082a106465e8225067e3a5c40a871d07ea33d42088e99aa6a31d274bc6b90faa0a341ce4e8f838a0ebc60f4e8d8f3a205a3eac7cb0faa1ae2468c0c505b522de46888b68e7b1cf43a186b89d0b2cd4598873f1d093a2e20884429d1319742a14e858aae1e02740c0c52aa91d1624785ce8e7f1cfc3a286b882f3107496f403f807e05e2373c4c50dcd091625d8244816b088c05a4e6d87fe5572240c053090136de3218db69c971b941d14e3980be3cba71ac4052a4538be2b8953a9c571944ab44e278ca651aa710c4112919387620192829c37010498148c388ba230a2b7c45d0add2176131885c9097098c425433d84c60cf2709c4072ac9374e3298dd28c7701d431d4dbd80fe36f2707c4bb26ed1f0602087c09c1701c4a1e4e0788125342701c64328cd37fe02693c2925f01a44974dfb881e08f26e0c6651b8103be36d80ee9bef13ac8c9497d810225f2141c055050537be2109255132237ba6f8c4272a9537be3298dd304961edc0d385cc9bcb4f24ab24de1887a49ccab24ddd888608fc056929c9bb70ffc40b8dd98ca6260c4c792551322237412694ef05d64b626e9c4211041373e205889324b249aca4394009b9b05b46e5c40b24d5370e32c842f10513706218810f04b536ee325866e9b6f065c6d9c7b30b4536ae49a866e9b4f1f441cf4da58c9219ba6cfc749105e03726cdc1d91291114e229824a9b2f0934a1f812e9b1b150c31286829b13104411e4d85815200ec77d4d7b8ca206bc1254d7781fe051a6b9c5df0ce535be3328d6581fe49726b0c66f1abb4b144104d598cce10d44144b158f66525a542c1c5085a0e6a539c74701b9290e1868311015a51f24abc0c318b1239e44d898f103121a6205823290c7030c11947cd88661d2441347c78f9a1f1a3e2c4350cce037441487410f8d1bbe216825682f3161c1ad81788dcf1b0481b93768c77136479040ef80a603ba318c4df232513867288e630942395a245c1330a7d0f760119312848b07bc95440eb81d62cfc0b68b5281d705cc0b78b36806f4a2c40c40319cda00c401b8dfb1e62091410e8d7f010200dc6fd8245043a35fc798807901d509161228ed3055e3a02122c2b5150903ae6fd863b0c62151c38d803707d618dc79880eb0716091415a82a71d1e1b6410e8d7f0046004c983828106de0e343cd4371893a4aaa122c03701d61bbc7108ec71da636dc15786e91d02122c36c821d11ea35fc7718db310ce004c019808d1b4a07846ff40eb81d60adc15a8ebe81d755f476940378eb600dc10e8d7f01d635ac1b8824500f202049c843718fda0dc40758037043a35ac6bf807d048a3aa46bf807f0c76) (ReplayFast.packedGroup 6 0x594e16394ecaca309a4133830cac9f0a2ca618077061d58ee9e2963aac9b141c98c5469a9de10843299468ac970decb1f827eab371854acd5649867e1ec43d68e9691c720544715647ab664ca2b22c1d5039e00bab1dc30f2aae0a2c01755b3809601341c042f3876a0bcaad1cf9d1f1e0a5c7c6557ba036409c1518f60a83718942848f54a07f02cca0d4f79810a30227b3cf671ef2045408e903ea9a70fec21f4e8d850a0e6a0fcc8a1111e07e2179c2f3105e3a32a44c26504d60df2805c5430a82141ca4442f3ab4653f41794e03885a56ca4a3c7b30c8658ea179d5a3128e3a34179841115522a9467a841f067e10b441d960119be55ec701825b25b20dfc6768be711a6064c0c08991123219948059327034e07540ec802f19e2142432785db0ad616eca698822ac8758fcb20d43506f5568e6648e8d107658047548d02928f5904b00894727b23aa4ad14947ac8258044a38d02a897194c21092551322512ab20c83b1d1958fe1bd86dd06fd251e4a38cde8ba71edc2e9563d8822064c1c0804d04715886a76802ea6574cac40d557b8f3a337c1ff957a8e3b1c746a24e8dac4258040898e8cab47337c67a83ff2b7e495cad155f18ca2176caf8563b832e496ab19c37d0db24ddab10c2f308221136211844caba7031439682d883eb228444781f4aadb0b04b1455679322374a8c9d48d05b50bceb0a82f318be312c61f831d1d513afe142839c9d1b0cd488542f385e63a3492682f31d1a10dc12d91931d7e33d4ab695d29d7f0ff475f95be9d1b096c8c983fd06923324ab380c1112e224c43988d52b7e34645fa84371d1a3b7c9258d0b01be021c09455bf883610fa746d3d9087d0bce746834905e658546818cdf0816030418e82c12a6a0cfcb1083d72b7e037c0728981194d56fe18e889710e658cc0948edf2b7d5886203837d06fe09b40b19620ac2710a4b09563985820b5292dc5f724b55886b10822cac2b20ecaccc40d28dd0bce74696151a06337c204953501820c741608897116a0b541368381031a0cfc1be83d705820c74a9a889115f22bf41799599194d0bce92a80e5083a3c5c6a2882f05e558de214883729e158d630a96318e2a203ab0ac40d2b4320eca204e8dac62585462f91932b42312c20b8c5f087e235492c8e8cab7f56fc60455d3903a0d2466f8be723263b7c67380870186574aab6c0df01ca492cab68ca6ac67107c160831d1122225c45c8873116a0bc4094829505a958c6b0a879d292e337c66483fd2326105c21f962fa4d25002b16c79d292d58ae3d887ad0e7958a62048e0726562342b13d2bd0a8120ae332926085e7107492a88b9049a0bcc323882aac4b21644cc5497a92e54d2b11c429106e112ab10d48d05a9587e15691aaa807226ca01561d8182574ab0dc41d083e32f2b0cc5572b353e967d98fa5055a3edab0ac40d08465852b0bc6350c4e1682b0ac83b0899584e41b9522ac23224420f92551e2d573eae78f9321d20a8c88a560f8e06201ab06d2730879582e2b584538ca2114ab04c1c31291581e1fe960582da49aab01c29721d1580619583211a0557fe00d802d033957f6213844cab13194c210833f073a57a43db81a72b1157ee2058862abf30ac415a829b236157de9938948abeb15dc3e487ad272157ce97386b8abe315ac22952538842194c92994eeabdf401c1548faeabdb180c2e755eb89463fa2af4c33f0735579e12b807724b9579604d9071008a08e2838c0430135402e99382529ef33de4805812320e1578eaef8d7d0566363aaf0d3b50a8d577e6bc8ec1056e3b527b3cf791ece04647e255dd9d823a7414f8d78abb7123cad4c65d0a793dfe15b91009ef756a47de47db8cba1f6a7bbcf771ef60ab47bf557d8e0655f2aebc06f2bae026aaecc06f013e575e00a8110abab15ec31e55d390d2491c09455d1aba20aac14f90ccaba33e3c1498f8cab9f573c150829f1f39573e87782b71f1d2236205888d24d557361b383f4ab8b0714ae28a84ab97058c10b55c9a3663ef41559172ab33199412b959924b9571e15690ccab8b0e7c38192bf00f2094aae1c33f0fa20e72ae0c603043120ae398882aab7f021c69b55bd8b0e205aaddc5d503f956e62ea880aab6f0ebc50955b581463e42950c431254149b62ed926cab671f5c0ec839eab63069c12b55af8a9a04baad6c519103156ae9f585caab533ebc14b9006ab4f20bca91471d84b60d240898c1f0e3a569c05183af1f25569e60f871d010e353aad2c3ff102d20b63ee882cab47320c78b8cc8a5431d2c95055a187fa0fec61f559f8cba25f2acec7b303220e02acdc71509f956660de93268f8b037439d87c4ab2f0b24973553f8a9a54fa3edc7db0b95565624784f6a8cf519c43153bf8f6e4efaac9c7b71049548e3a39522ab230ff4431425b8782096a74cc06f00ee084a12dce9904b6106c19f8e210f3a563e1ff832b294d5636769899aab17123c2a055879316381a97bc54d08d2149212dc25b29923d1c67a4e9984b60ffc74c841b067e561c97b55899ba6494e929824aab0f10ac46988d524aa2644449943f2ad2194ca25cdd32896092a756c8930652561274cc25b07fe0caca648e9911262354756843eab0b235421f558384d64b7a951d4ef25463b0a9d9d28110d13ab620c943f1979096e75891931d5a4ecc8c983ff0836))) (q (ReplayFast.packedGroup 6 0x5d162d083790b3d5d0e92081232b455b1e86796c722015d0600a801302215cfeb72972eae7b198c77784350b8e095ab9dc8931c255ce6a878c36ae6f488c91984b11fe55cd62a58c28a1db450c7cd82a321d939a67348e43054635aa9c3d3870a795cce00c80daae63450c374912e9e071b5c78146af8e5e1abc2bd5397808a4e5c050572fa1ce433c14a8f90ae230e9c21e5059adea5c426d1c11b022e3d8239bd1032202416488290fb0dca1c5c03284ad0e6e368c9e3572d87fe4cd45b18b4d16c25cae20b96dcaad355a4b959023022a3e62b95c119023a3d82b94c0752e4f011c04f5569a0b640240918f74a2db4164ab490fc9f53193416f824a8417204419f820a9f4f50a483984fe9f4b3ea48b48fa7052e0abc7d251699f520adc1508fa49f4f3e9c15191689f533ea48b6829305563e928b6d1b1052a3f527d4d18122da0a7c7d45717831a05f4993570bae165c5a8d5d1ab204604847cc51ab824a049c7b04f2fa1fa3cbc7c84fbf9f7e469c8d582b71f613efeb938fc905423efab93c2a3053e4732b92c49b0d5215ea746c6b92ca23a32b91c53725e55c8681291390a2e4482b81d6f32e055c7e27a86d70e5d5bbe14990ceadcb5bbcb72571da5560dbc2d2571ba1da444c1509142a5bf1044111927925be0fd2b8cc9030ce15c5e63d8c89063a2d9ab72d6e519820c9c5c2571588825bbe19596eeae270ffc21e54a787fe529ab88cc89063231eab87c31b0652558ab86d25925ad5c2eb858c7706462d82b85c31b06522d8ab84d2ad09fd5c1e3268419113b19c444e824cae0b31ec1938b66ae070c945b057019f3643fc15a9142adff229412656fd98f65be45b356fb883a371a52dd2d714b55be62a780c5064e5502b7bc62302c15bd618f832518ed5bce326841907915bc63198546addf0c7c1928b72addb17945d256eb8bd2021c2a884c8add30c8c1948bda8b7319242dc56e788123302b72c32106322ddab71cbdf17da53f45a056e1a5ae2f7ab6fc0ff2a9959a63d59668adbb384c93994d2adb710b46b756d98836106465e56d781fe492ab6ac41d1af55b4e1dc80a48eaf0a343ab830e9acb19942138d64ada315c46f756cfa4fe2062b66c1c905160e82837d337289a08e2717c6431c5d3a36746906f0d710e561ca83f4ad97190c2d056c9830e08e2b63c2af1f215b1680e8f91022a4162839c047013541be1ee802902213dde7bb82b720dd41a68349073055e3dda29ac53b0a6a13d2b61c21f044230ba934c26f1f5d26169348984ab631994ad8547f8f6651fa9dbc661276d5b061f09642ad1b010c10848c1843e5a34460822cad7f0a5c7fa4f17883e3c5ab52c16b2d4959fe215967ead7b09bc87241f583ea092ab5dc7d703b95ae613790cead3b108cb4e56b791a6534ab5ac65d1bdd5ace1ff8818ad631f242bb85c8ad5f1e744025609a64e582401752f38e024bcab4bc54d02613afe0b7951e9157103c45548bd880a206a451c0df2d2d0cde44f88a3117e22f419b8ebf05e15ab68689677acee49aa746c027004204421e9c3d3066e3a3417856ab8096066a9f7c62127dd563620d958cad53009400b80d4a54749544c892a286bf1e9c0b7835e9b83069c6e0546787fa519ab53c78b0a6a1e0ab3ed26b2802058cb3e56a582de31b2b51d673250252b2b50c3ab2c1a3872769d03f1da55a7e30187d710195a761dc844aad035a044695695a4aa264417994ef01be5a52b4dc17320215a663288d56ad2f069c3db873124f55a563988314ad27183410a482d885e20b2b48c6f90d7123061aa834d11820b52b46c4012d195a3e21787d1106620a2b3ec79d24b540fe205967c860b0c1481f568d9122225c46388b506970f4c1a582d4a5430f6c95055bb810656eab45c41908715a2620c843ead0f0e441855685868e5a0e3d58572ad034954179567fa4aa2644a2583e9254555de3eb81cd2aed41be155906ea6cb073432e9364acfb224c92c926b2cf70d64a0056798d9e1ed2b3bc35b280159d63d7880eace7100c0b9926aa547108495156719bde2242b37c2af24090d7644a88c506b959b600b801f013559a63d786b8a807102ca018868accb01349cc5603ac064452b2cc46508be167aaf2c04d00960deaab4c11d1f21559eab388d28eab0fec16b474f8e9e1d527bcc3fb05b53b7e1bf805106f93b0e00e801301ad3aa6329842104952be6021942a85e71084761425b85e6096412d47d98c2a13fa38ed64b008e0dea12dc3b505e6532412d966905e610ac19f96590e3a2be43ec8ea919051f66179833f08561c74b2c87d908121044111965905e610ac19f81132b12512c14588d32bca56fc7bc8f911ada4a9a57ccaf91906329cab484092cc92be63ec944b0812224446995352b7e317a3ecccdf19ea0ffc20c843f2896234a12dd66904b6329c12d834915f2207476f8d3705e61d2457e8cdf0fb2317c0609535112e21cca9f4af984b62be457e82f308560cfcb368c5f0446104471088e32c9159b612d8d4519be0bcc215833f2a6a512c448566b8312590ca75566985e6599e19792509d533aa46535665a4e656faa28c52528a24b5ab31c425065e1122b30c2a11f79597e0d38248acbb1edc981565b891e56ae32e95aaacb30cac1938cdeacaf1cc406f830eacab0754a614279832609e41c0560f8e1a583aac6d58d1045) (q (ReplayFast.packedGroup 6 0xed429c85490aae1dfc3bc8e9f01be5b94b9785d512fd5cbe95c957d2e9914e61a1883b0216043c29c833510763a7cb97977badca5d5ab97c83b0e1a5b9495f977325565cba29cc3431076043c38a860909fa13fc23983350f0a4ac429c575f84ca4baaba1cb4f2e862d7abaec4bd24215d265a58b430c96152ca878b3aae2f529caea56edadda2d0ab82c54b138d578eaf182b1056a3bc27dfd2cb08853b5e76b8fbeabf3192c33855bf87fa08ca7d9cfb324321294915510789463faa7d9c4b1097a482a1a1c83b2bf20d0c3bd83c11f650d0eafc83c11076037c41783430a9214cc3bc852f0a52441c7bfd75f1efe4f16b82832b2e91441e1e0975ca20b10fc20b841b199526de1ff95be868757e41e0883b0686037c41789b70eda441488385d50fe65deca758f2f1cd1441e1e0821b031a53a499e5105a56236441e0866502165c5c10d86030fe6126c1c0923f13831b6439749b7868657e41e0976d1076037c41787850fe21ff4bbd8219043653ac797815b031a5dccb72810f1cd2270c9e289c1064a26da4e1c9c30bc62722875d13b21d60a8c7cc510384ca4cf24ffc7110e1a11844bb95f52aca0f5c74641f3a1fa3e448829109220e43fc87b910309821bb4362878d03e61c5c5018c0d13fe24a42eb892d0f855de62f485e316895dd641d96e5257a43dc7c8829f21cd5d7e32697070ce224d449b953924b25c0e96b8ce0adfb2cec2f48b78acbf152c5d555f990760d0c06f882f076a5c0c2a4877f0ef214bcbae8f7f2cbe1754afc97052baa5d7c0d39392acbf5b9433997012dfa24d419f842b0fce0cac92a839f2e0a54ccb2f575d821e5b947bf570386860ed441d80df105e5c0cbae8fb30f0a3dfcbbe8f7f267a087479797792df95d7641d976d01be1dec3f8876d0ffa5d74bba977b1e5e5de4bbed11105623e62bbdd5b3262d5de6b7c83252eef2d042f28b9caeeb44e42a796fcaebb43f4881851521f15c0e1a183b510761994087810502163c4c19a96e52e061e146c892bf1f7d5c0e3f897752c7a5da2afcd7072eba57e25a3c5dd168d5b1e7c891010546439aaf9d7412dca53a4b6355658e1a1c443f8876d26ee09ac1f495f280631c8c0184e699cd2192c3378935126e49544499564a6c315e49b056f98a962de294cce8f1c2525fe06c901d1f22440494c897f096255e2aa0c5f127f125fe339893b10e6550409796f9011225faab2d7631b8e0bcc1e28b812aca2d7ab7ece692e065bf42108dc6aeeb4b04bb9c0d91e5e407487c90fd1f2212dcabc57178cca3c4cb8b5771a22244ec15b8f98aedf4b5c5b04f7fa1ee3dfc7c8576da55611e442386db07015dae95787848d9f1b3c369837cae87192ca8757238d5e11eab84cc6101862e8ab4acc6f0bca2f1aaead5d5180a177c69d55d58bca175c60353298836529a377c0d9204914e629c8461264e073c37750ed97022e3c18d8ba29f6f0cfc1be457b8c96106c1ff92d086870d0c2ab871509f258643f98801107650a41c080530af63ece19a8f0385f6573a6f0c4071bc139a65b896f3174514de3bd95ce868720ec1a1877b066a0becb8495d5068620ec19a8f03021e0bec17b82ff26521dec24785390a6e155c06f882f09fe43b4abd95cf285239a41e08fb30cd21914ba1863d1f6e4ab4afc8569043e192c1799695113e24d4464850f0ce1575641d83430ef60cd417d95d52e132004ae755d590763c0c1a18335021e19a43ba959705f60bdc17f80190ef60c5c24784910a7214dc2308557105e13fc027847500a601543228e6921da1ae4b9197092af657543d6974307ee202c1d38fb7255a57e4b4a84211122234c9358439168205b45ce55f9967217945b552ad9762177c5a54fb796b2179459b4d618c963582781c3430ef601ec230855710763c0c7db92ad09fe1fccbb4810706694ab641d877b066a0bec8d5d4291f493ede2ab877b08c201ec781883b100213fc19a810705fe0bdca1492df1f6739ac72082af1ad93c0e20881930d5e08e427f804d10021fcc1c046af8822064c0278238868714e429b85570cd23c0c35786150e2a13fc3c286d70e4600c41a192b29e5f46ac7974ed7abf23b5c14e82b31f653b5eafc8fb705323f52357cf030a7214dc2ab86690e2a1e14391803106861abc27f88010fce1fcc19f963307ae53a41c092e1073d1abe2ab87150af74ab43c24343891e155c00b86af10021fcc1a18edf07be191431e857b0d423b5a1a1c0170c8a0d0a357c0170e2a13fc36b86452baa0f7c357863cabab005c322834300aa014caea87f50705575600b805300aa19141bd834387da0d0caea4f039e060624b84c6150782086a781c48f00f61184781970910021f9c3f99769004a041408381dd257a0e82bb4c4112b060dfc1be826525955c2678185570e2a5c243c24f039e0620043f9963c9e07064c20885570e2a1e1427f8f0304715d9e1ff8efeaecb069c7d4576396c2384c5a6576181863082bafc64d10b60922baed70706525d6e5e485e918f95d6618d8b86aeaf0364880901d21fa3e4426181232af15d5623e80190d715d4eaf280daaea331ec7098c26ae9f1cb4640574da202439c15090f6a5631a94958536186824d826c8c69d1b210b7e32682df04915d169559744ae3b0db4b8e574ba2da046c08f8f98ae932d841929704ac07580c8685747a852) (ReplayFast.packedGroup 6 0x3dd406c95690df25cb47dbc66f25163c2a7bac0d92b9e55a417c86f927f219bc0d38935126e495444992592ec6490c7854f5d821e0c4c3b4877f0a821dec0c288010c2a180c7db4313830a20bc08783130ece20ec4c3905b0df21d2c39885d50cde24dc4a0925911ba3c2c1ff974110321cb48824f038db64aca75bc0e52df5368e7098b808df3192c3268b70862706147ba841110761be42ea810f06261e1482d87232836150c3239008862706143f988011eea1044b1e8e9f10763d742ea810f105e19a42a485570ce6185c49b89410cba496446e8eb71e0608fc6d1862506265da478597492ca60ebcb8a4f03821e19a47ae81851eea3a7c2ab86170cba1dcc3f98801082252243f3941b1d863c0c2a385c3092e45141d04f75830a043c7ba89871076416c37c87850baa1c8c8808e8f96c23a3cbb151018c9a4026337893724b25acc7854f75930e20ec7ae81850baa20bc2a485571eea4022875c4191af54026339894111ba24dc92c8893126a4954ba497432ec63c2cbb3924303c649127bac10f1ee93d760c288010df2043c30a86031eba15047d3c97d1dad3d760c286150c1a20043f9883b0df217544c3810f105e1524bb68673126a24dc44992591f4e0cfc71085d51eba5d8c785842b0c9a512c1ff84192c8e4b427d3c33f1c423dd27bfc41925dd3d76b7280d922023e4487c901d1b464ab2785d2d716ed35fe4be8540974f0394a3549c3abf6310237cc7fd0309047e7b3811b022e047c7b645cb88c23a2424c93b48b8f18bc31c854286f319742e541f3824e04947ae4185907606141da821b03120de406c92630aae5db43bc87730ece1dfc2a4817d031a08644c3810f105e19a46d18f7f138619142e381f30cba072c75b95e083e7086c0c480d91b460864bc092631e16270c10d818902fa06340b1802f067e07cc06c850929da594c2a383e32ac6191c20b86712e9a24d4b85944b2e5d171e230807f1f6e00bc6bf94ed07e214aa1bcc83b06f21da43a587310df206141da821b031205f40c6821924c6043c417905b1f4e2e9c4e185c7201219740e593d2a01307ccab184172eae43b4b8796f92591171e23085c72c56202a7d3c185076a0de43b4874b0df2498c27e973f09fd0de608785410df206141da821b04323e9c2e3880b06f24cf27d3c2190a8201fc230821b031205f40c6926309fe507c95980d901de1a949d296208df3043c3b085410df206141da821900fe11843bd821b031205f40c6926320b61c5424d8e890a125db406c802f13865c824ffc62b2de11cde03f849a89031c1435c41f3973a175c5cf41998c9a22444499255126e093408f8670830b0ed4087883b030a1d843b3874b0ed206640f98e9f2ef507ce39b96188333416c4ff916d1f3644e48a190ff09862de4bac8b9a830b0ed408781f31d3e120495c81850aae1dfc06c97011b461f5c2994185876a07cc24087b3021e15049f7859d174e3e9c2d181850332167c2308e9f2e8a036423e93a52ad21a94a7695210a653e9e0878541076a120439bc4931f4e4cf2240c1f30f660ed408787790ef615049f7859d2e8e4e94af183112ee907ce41d83b5021e20bc0f985490aae1dfc3b987792eda12048b687371eeb03646d1d6c51b463dd409090088e6f5db4240916d0822506c87585470c8e197433895d5126a24dc4c892592b4a1e7440587b7297a1cdc194956597d217a467450eb8822506c7db831321d63c0c7db84972206573c8a2c461257e565c215833f2c923b7cb1d50eb882208e42309103259653b4163905da57a573a240cf9b20ba450c87f91452242046c25e872d16f107ce1da810f090243ac0f98ba722da0364ab44fb792fa573a0f9d0eb021e1504230859d10760ed43bd87e50fe21db47db81f307ae0f6c18896e4a1d70ed438a89ff93fe13fa5d3cf9b22260adc8a14481876a043c2ce854108c210447db8481174e1c14875971a9f6f1f943f893912ac912069f784111d161c5427f848101de3edab76c42125912e9e9f7823f0a82506c7618b439d12126a299c5331686177c5d3516daef25bb2875d0eb0a9e152cb76505ba2da5d2c7ba812720b55cfea0f92bd2e7d46e6157829523715e267e784a31fa15e1e8ea84a523b147de8f984a523ed3c3e7878e4a930f043c4c35785885a49729b3ce4b26ce38e2bc1c64b25a5441e7f091071ff95e0603e8ed6aeff1a7424d577d8c6618942d1577384b20cd2b8cd719133135766ae8670ae9b0ffc21f92d311aa192c3248893248a31caba0d72f0c9636ec20d92c6ae5f43b419183291995591e192832b170157ce284853eabc70f841eb837cabbf062410d52ad897a55e27bfd121204a146c8a24f2fa59e1102781c025002e035a746c51b20452d1e3d985a6821f043c3b483b5168d39a63b48b478ec225fa4ffd41f267925fe1848ed68ae7185427e4539abc6577a299c5e9168d0d0e31786390a79043e08783b501be20bc1a185490efe14cc3bc852f0a5220ec7bf4343876a14e41a1877b1e050d0e1a183b5021e20ec29c87b31d3e591c79780df105e39a42ea92630ae64ae43db87d712fd15ce08687b30e2a1c3438887e50eda565c4ff868d2cb20cfc21585731d1914e641d83350686043c41d8e9f2e8214e43b695f292ff4ab47138b390bbe2db229cc7850e2a1c4423e96e52ee5043e1a1883b021e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c017939702a205847068d8526ba161479c557384ca1b4ca9045c18b8225f2240c8151026118424040058e4a00149be541780a2505aab4c4a30f81558e36084bd00715556400878aaa43205440984612d214c5e0268135262d53c6a788f05096a3cb2a78c4b9097e3c023e9c7d30b914c760ff931ca74b1b0435f8f14a73701ccb935231881e08e2916c5b10de21f0a90dc36d266d485ead182af0546433273fc0451cfd46f61f49686a36f106432692d2a35f235446d918f91264964481823184625002823c65b084e095a3eac36f2cc91c86038804527351bdea7892171fe1112e24e87110fc21bdc3f587e5208e006c00980190896014c02491af274a4afc8c787d50ede1d8c16487212efa4b028d7c7e52a42411c22580490fda01547f3518fa31e46bc91684ab246946be25784c12451463e8008ffb094e3fc27f3d5c9053e0a4c7d7444b8fd61f942258fe71f7a1f5c80b4fbda46248a490784b32459112e823849d2a421fac3f2877d1f7a011c22593a5231e0a948d7444ba08e3ef43be80470fd6006400d95210fca112c8db918ea35f47948ed84a123ad112e38886f70ec61df43b795210fda1f9480b852f0f920c3c2af85270d721c841f183db08965b948d7829322f93ef624e877d2a421fac3f294f11f79411e388849d0fca1fac82395551fce1df4a9095631f7b3ef490b93a5243612ec8de829b23c9486e8da829923ad485e90784bb24593ef63be95210fca3fc47e68299274a3ef27f3d2171fce40042598ffaa42f486c26084bb242d486e90d84b72469558e24e847d29e353c480084a5243553c625084af1fcd411e3f587e52aaa411c8a584a1225548c6918921b093e48d2918c483094e53c28c7d18f233146de14982a5236e46a2823d5550fd61f9482391370c76558a823d5550fd61f94ab4920f245a411c25994f10ede146c9185569a0ce157caaa87eb0fca558e8a5912b09664502aaac711093a11f2a9cc1e90b6617b2987c6f3261d54863f287ed223553c690b84a1245153b686890e9052a3e4aa65c5d71b49493e20d864f249e26daa62c64b2e3252f2a44c143013d51ae31f859ea36f46dc25091b4a837058c2d253e18c6618942cf53d38c561a0a6aec64b1ab94ede03992bea76b481c8d0829323854e963eb897ca74711a48955391abc653c28c7d1950942463a9c3c427276d4d86211947aa6670f0c41d9634a643184c99052ef9b964c0412552c79c3a4c046bd52a9ad021102931c64b07fe106c3388935126e25044c8925911ba52f440b843d0f6e1e741d3880a904f10cc413525fa95a1e9ca6251cf880649aa834c0792575093e210824e96872d0c2a04f779eee41a282ec41f1ac140d6bc384bd0962473a804c5a70b46133c9f04f5d876a570a77dc3b525513b3e3218ece95f304f457c4de5881e57f26edc17f2aa9376608396528ea31d44acb4a43aca2290a4c3c6532a7125fe03b903492d3115c4b44537880e37921e4c41f1bb5034e1da80d285bf0ff44c3428f8fae17220bec41f14bd043e20b8dd881a7034c3b48761021e157c4bf814c81f7192c963866e81a74024087853701f603fc198877b02fa157c069905d09fa13e43f987e70bfe50a4af1838126464fe2069d009021e14dc09a80f501f60cc43bd80d3082208e40c98181051e573a069c10f20120cc43bd905d20121decae7810f0abe0d0c804853701f603fc06f8333105e0cc43bd831702fa034c95f957d067e1a743538efb05be4ae440583c90cba4e1a1e4d76d06ce4cf43ce827f00a20dd400b83f503ba1054999971707923d745e842df867e17543f9937707ae0e7c0d382df2ee2152cb9a8c8b18fa5cac6504537821e4024198855f0a824af429b5009821e157c0a680f501f6053c92f846124c6104406897692b061fc43c290092c85498e087855f029a03d40a792ef0eda498a977c7850fe256cc06d525f821e157c0a7854101ea03ec92f876d0d1a4ac49318e8b25964ab635186b10e5d498e06d804d2679497e087855f029e150407d81010f0a1c443f287f1257656cc13f9105abc64ada804d2b125965d4a7aecfb32e6e39a67f084b51ff909261be925f06f50636203823282fb0f040be4185839a4e4a0bec1851cd205f20c2c17d0ed244120bec10f078240243bd833124c603ec07a8185043606340be828f043605f40c68f5c830b043c804926301f603fc198877b062e0f0441d855f105e1fcc3f386150c06061419f83a1256e0804ab9418586ce175406f92bf0d3a0cfc9bb83d707ee4fe40d38201070209b43379771126a24dc2a5925524b2092465095ad0309498e087900906621dec2af8541257a0f04ae7514587fe4cd201bc0370cdd4416a65810e9eeb3dd458585d7160d40261e0810f0abe40243b68d91029a040407d92bf1dad44061e0959ca0130f04087855f0f0a1ff43f8814f029a086c05695b327453dd62ee85e316313d767d2956b04363e940c6957e930f583411945cb82fa4d821b3c64b0c9a192465d41859282237449b88b307fe441416a83cf087d043e08783130ed21dfc2ce81850cd21dd42a0883b1eba1f9c3f99391100211842e393ef0ef6261c11184111d3e08fc745963d291206042e586170922133c06b80af25ce1ae4370836707ea0cd417c95ce930f043c189877f030a20bc41d87e71002261c3bd83170baa) (q (ReplayFast.packedGroup 6 0x45dc75c8143053a3b6a12fc0010072020437493a51e2a05844ba8e37008e3bd415082b31d723b6c1cc81431b2a41b20b0c08111da23cc94889591c3638440b08ef505420acc75c8edb0eee0bf47ab8e4b1eb105861b6944c80031bac0008161074a1fa412f8ee1053a3af212fc0810dd200e44ba88ed2522175431a86270b3e050c12f8d86874b069c1f383ed0735058637580390baa18d4313859f02c239141508e4c82c3011c01c808102c20e9470f806b053a388c0a1825f1be6210c46f43a5808e01c410191770ab202820b0ce291d4a45dc14e81431d89000637580390baa18d4313859f074a00042c185871c5238140b08203282d000637583a50c5e120c01c85d50c6a1724313859f008e0a6404095b91c1216c46a380011c5215948bb40018b6202046ea8921123e4a4497692f500024dca6eac62f0906175431a85c91baa378a704ce3b1d7645dc14e81431db9378e02380811a8e38242f64dd58baa01c470f829d1c461dfc40243a587ce0fb40d383a48dd700e49d286e90baa18d4313859f010201cc3758dd512ea23c44968de30b063c643c6922c9bc716cc31784830baa18d42e480470102461c7048d469bab18bc24180390baa18d4313859f274a1bac2e48073008e02046ea838b1c7638a42d885831a8e378c704c1df0aca026a6f1c5b1250e21326eac0390baa4e9437582991015365602383df07da36540ff837f04f536561f383ed073d1bae374803901020e3438183990dd625d471282b31c460bf49f88e3327063752375c6e901024da2233c1eb230d00e6040803908ce1bac6ca8eed1e860adc15082b31b163abc76887030eee0bf49f88f3b1e7a3c3c6f14d958dd6119c01c8e7d0fce3bdc15b82a10566367475d84ef2736050c7244467807239e43f78466891b4e94374936888cf00e47a187e91e89097e023836d04120836b3681a080730a642418eab0072083479c8e0909f5083601c8eab0de20a6422c80810ff613bc12f848d1b1e3664360870b12a6254494892ed2ad224bc6b18d671abe0834a0b857d08cd1236755825f053212344008f52891b017c37880810d824c7c775425f90023c6a01cceab1c5a394c3fd86f10532020470c8d95040e097c36080390afa505c2468d991dd625449768e389dd702043854e398de238e2246c6c10de21624385895125da38e46b1403984be1b0414c8e19040e36543fd86f108b20204313863508ce357c2d3803908df36646b190370f8100e601c8ef91e662382233c0810db20e2c00284671b310016360878d0e16254c948956308de00146c9425f853238641038d950ff61bc422c80810c4e18d47a68d8f0d8e1e3477588e125da12342d58ef31df2169c6af86d907163d24759825f12861c5c7a587671ea53be66068617010a159c5d24ef38afa1624a0b8e0c9dd71b1c04087c1007238342be94169c3339ac04086f10d821c2c4a892ed125e3862716c6f10532020479c8f050d823bac7169369125d3bae14c8f391d5638246c582a307163aba755ceab1cc93b3628d8dc49d571bac75582990d821bc40408eeb056e1c2c4a892ed125e3b3445685389dd73be43b9877f1de63b0429c851b053a13bc6dc8ea1027e4e6a766cd951c313aae7728f1b05323c243bf82b31d8905860b08ea49c13011c78286c10de20204313863508a2167c7a0870b12a6254494892ed2ad224bc7048e2d06da4c7270acd930eee35e26cac04709de4d726c3cf5b1e3655a470a4d5f80a2501258acef3056e364a375c2991cd51b8e3bb8e6e8b2f050c051446785463ae21f9ce0f11c24bb471c42998e1a1b4c40a881304ca054635c801b04fd020614c846705061274a08815101020fcc9ba8e591ada12bc732446782a2020472c8d6d094a394a1f9c3df0c4e0fb431a87b3282a168a14cce6b0102054472c84b11ad905861508ee482a3020472c8151094650a472941518102054403780230c5e205431c881304ca39ac36986b90dea151a0a8c0472ad61274023809f01420fc431c83df07da0584233829907e6054414142998c720fc424e8047013e058423380a101020f7c1f683712762083c14c964304f50a66023849d0142020431c83f1013e05842338371041e4d741f380b7026e03cc13d95410532394c24f8e5885333b3477582991d55119e7908139016d0586023849d01420fb431a8265005e09ec9cb81bf02c10fce24e804701420204313863506e20a0c58a941086e30dc41f98f23093e3cb21f9c4b309423c7a1b8cefd1e02129c782408181020dc472941518b2e119a040c2651026205423080810d721bf4371862f0c4e18e41f992f30902054425a84b9097a1b0422b943b1b16361c6ba8d9d1b2a14bc6af82ef0dd6097c3bb8d930e2e1ce44ae937d0f1a366415087fb1af922b63bf8da08dd70a746bc4467a762083c1bf408182a212d425c84bd08ce12741f383ed00ae361ca78804700ea02849ae820f0b823bac1508eaa80af1b7436c86c108ae0f9c1f6852f2afa015c03f808100ea35d46c58d931b32357c375852d1b2a1c5c17788ad1b3a1fbc1cd48ad84be1e3434d8289915a0a22abec6d92afa011c0268d932aff146c6ad557d8d3a14bc24d8d6d1bcf11841f8863904ca18ec05080b7005e172c13d4151aae639aa031c25f069202840ef845707e218e41f68635027204fc6f38dc5016e) (ReplayFast.packedGroup 6 0x1b8e32586490c8e152423084630dea2cba369c40b11264964ad688688a731b9c5878539138e153c3738b0f0dc6118423288430ce2191c324864b16163ba458945398dce2c3c371845f08ca1b4c58387d50a72227c49b88ed0ce21524490884d0b3d2486230868d27ca1d1c06f80ff16260bcc535463b8a2e145431d48f3a50239c2476c64d0c9629acb6b8b128fab1b8c22f91210faa22b649b889324b221a428d8e708fab1b9c587846108c619cc33785490c8e1f52369c6e7161e1b8c115845f0afa1b4c8908e651cc622b449b866f0c8e191493748ad912649646e5858928011b4e2be86e7161e1b8c22f85390b8e3dd43698995225619ac2308465107620bc5748b13297a1edc83546e78dc65264373484d8b421e740b192c28dcf271c371840b0456006c22f80290186218c06a889b131e50043ce86e7160e20e482285c7209d1b9e22f846528d51b8e205822b0036117c01485d5115a1b9c4e380d50186218c449889b126e263c6d28e71161e1b8c340867d0cee36fc6d4926e8dc7117c8228dd10a2a1b8c82546e7915a1754373822b043e00b400d845f109a159c4768b070ad6184c502819d1b9a05b441c8891212e419484d48ed8c0a21362ea86e7109922b62ea86e7161617ec426cb0f0cde210e49b88931c262a5a373c46108c6191c3738843161617ec58787d58c961f52421c64708c2118c32787d596261bd63a3853c8dcf1b9c58786eb8d0239ec37146e78a92102c33989371126218c2af89c68dc71a0433a867b1cfa49ba369c57d0a7217947ba8937140a19c4323864d2ac2071c535463ba76639c22e3c5830b0a4b0a2d8c45f225514e692c889308be50046e5879d02c6161c2d28b068713118422f84c1095e48221c3c389070d14b609f907089ab01cc9ca448d881e5352240c65b0d0d0fce1f99143227212a4897446f88de42a42da913488df16cc2d890b288cf119c84085832119119e2c38585224d0dbe154836e87e70fcc89d84ad22590fce25f84a722610e9631f868487470aa4152911486df0dac15691c886d747f415291de853313a49554161881649d47384151876a4ae2000d42900020dbc737406385f6171a02bc20f0141000672985150001001626e93b08003000472f8063000a015c0a88f271e12363c31d8ecc82a355cc9968d8280af001472f800100ae3c9c0a887ff1e5505460008ee70efa0ac47644057aae639ac002c00500ae397a040c0712569015e0008e590a5a39ca002ce5f0e0e001402b80810a72397c002808100ae22b415b8e4c8103058402b86e500c61c5c040829912a62544948895b02a20dac1d18d811b32146c3e08d5b2436358a1b5c36b25790e8e0a8929100c602041518ea51d72146c3e08db1243637f20a8c8130dba509c0a8429980c61af477540578002015c764877f1e55015e12f8e48800b397c0b08005008e01d426c97290272379cbbf827e800b001415a8d80800b397c0b086e500c61af439180810a360a6415a8d5b0faa366481b84570dca02043e08d631abe015c2c180051b3a0a741c68d7480af362c26a805685330c5c383853882c3000472c40638002018c79487731e55018e13284612ae605847848f490db21ddc2408ed51d660a6c6c7804700ea1364b94806305010586371816084bf13640a1972882c30fc41f381611c920a747224161a53e4af20a8c7fb07e500060b08815102609941d180010da60542000c2990a2a145c0008f49043a3712000c25f00020e8a12fc2990a2a145c040836f1e923724a1a93170dba37a4246824480030e9400084830c7218bc29f800109060c24233804d08de3a7415a82b31aea097c750446f809a000424182a3053a0a846bc8ec104bf01bc099825f20e5119e6da829d1b610e9628b829985320e8e241800106850a6614c8f090da62054409826502a31bd40a8429981021ba414c8ddf048a23cc4ac836f07463c321b7c81513810a66374808105323b1415982b5053a3b946c08ea508a20e349d28f190e162544976892f071638a214cc00109060a6477282a106dd0a66383800109060a646c082a306df3a9418483428533011c03781371266097e04f820f09e9091603293c6842f0c2429f41618002397a01cc7151e49000601c85d50532120c0408813000213ec0b08f091b1e017c12f86dd284e585c70687b5048a07bc2c2836f042e21347788f51053e0e64759425f8532058478480011b1e00e40408f4d0b06383c47088e525da4a949c095391ea238c41cc8eb3053e3bc43f48f5282c31ba40008039010205846c082a3056a3a94762876b0eee3c447868e4b12a24bb49c089751e320e64714416182c21ba414c80390baa0004409825f074a1b74a1383f386de585c3da43a5853200e400086e902c2097c3608081074a1b643bb8d5f08de0ad43738eda874b00e414c80010dd2058412f845901020e941f98d99056a3b6a1f9c5830dce36843f480051b390e9601c86e900020e947ab83f31b250e9600080390ed622b43748081074a4d9c7ac43a58dd21b9a12fc5391afa1ddc58a825f0dce3bd212fc6dd286a146c6dc41618dd20a6401c800101020adc15082b31b0235d470a81610dba50d4abf41619b020e9c2ea8d990b06119c6b383991015000602380010dba09fa000c2991cd600e402380810dd24e940008f1502c225d471b825f0716))) (q (ReplayFast.packedGroup 6 0x2b6a524c66f1b8a19c2426c8db120636e40ce94b50712118422f8a39149e2924324884d0ce119e66dc819d296a117c6db8a4f1492192433c88d511b6496448195a50cde1e742eb8e85148137164768f74909b15244264d678c8e192c32686491acd36de1e08db70f3a006cab5951a9b6f56944c788dd0cf126ae5858f751b4919e61e0819d067e37444db86791b8a0cac27d89aa8cf30f046dc819d296a0e242328b0f1472192c6db8e211eea1e7433c4dd1867e06741c486a30036374451c8411031209fc1bd4dd189f60ffc0ce8dc514aa26aca43832b2d12287a6e2c33f003610440c4964a9b7f10bc7ae4db988c206126d8c0992bbd36a62a78670924352f43db89209b43192ca5e4d9d871236045744ab1a5ae2ac26ccc19d1471365604f8fa49b271ed44074d8f884e50c26adc19d1465259e0c596ca91e70ccca4243898712364c2538d8f11e604e46ad486d92ce21b40764d9388be363c230911c9b1f0e2425084b90966118409c91309b17117c6c584a1095a48726c5c46108be483c25c922e9b0f196c32086869ab7118422f8d5b241a12fc9044d5b895a129c9094b1588d22bba1c4c01b0d4609fc230912f0036008c24e8389013e117c6ad8d87162a050c8f084a323a5361e6ad801b004612741c4809f0d56118c22f8d87093a006c0118389013e117c79081430ede41048e9851b23c5361e6c381370eca2d0a6c3d1dd093e474a6adc46108be356c6c3876f0eda3ef26c3c45f2286128c8904d5b88be361c6ad91429b0f361c3b1801b00460e2424e80a108be363c24f83bb1b15363e86b82a5077647ea6c3c45f1ab6361c47983170f0e1ffc6c5849f21ae0a948fd4d8ba3120a948f848f3893a006c01188f30711361e18b8023093a0e2422f8785243248e4790851b2099356e25182a923112c5658a9211094648ca58ac4a9093e4862479c55f013d1b1e016801b08be119436381a08def4f2c2c6438988c2117c1c488f3162a1de437b4b159f6612bc26284bb241923ce1c48d5b0ef22c54230845f11e612842568fe29ab7118422f86f68d8f167c321819a87130e243634b1588c2117c883492188c2119483548f39fba12e47f646c788c2117c3638fe11fd6127c7f946c788c2117c36384ab096e482a363c46108be484425292228b8f118422f85c689f7118422f87150c2a026427d46798cde4a2cad2467788c2119414745b188624972270c3a3033a52e4320932f14710fce32b8f128747118422f83f2833b118422f819d07460fce2d8867707e6138472b849f0d0919de2308e590946127c09c8e6a87e71b1c2d8846308ca19e41f986770cfa18f21f9c46111e604e41f9467988c6119433c867f0c791b1e2d88461226e1bac2508685229516c62d8846108be394c895911d1ca2129c6ad91208747067424e86a308c2008c00d845f124204e4363911d223e448c25884ad1f2a448458a820f013e09fc0a190d3074643e258ac023003602823b9c45f041e0acc88646c7833a248409c849d00461b1c25284a1094644ec8a18f9d162a44543b980b9027e21a49d088931136422449b898f0ce650041ac86e68ee7067436384a3124204e489d9153204e146c3b9914c962b008c00d80568d8f067424e8461124244b409c9131226e12f47cb84b9225e1184011801b1002443c04f8143056643ea09cc461027244b43bc913682732c5424e84550046006c25284a11b0e45048a58fa308961fdc8b291630d8e1e343b1876f013e02849ae915f22b604e40ef90b520c601842db800c9b0f2c5425087fd0ef244e258ac45f22561de488f4921833a118422f86eb11d61ff4479911d094e4482479c4b3093e44ba475c46108be23ac88e84a9224523ae24f84b522611bae230845f2256127c89b43898712118422f86ea915b12f4af546eb8dd63f742538fde8dd712cc2508fe8871312ec1c4463b91e6372a2e3d1f923ea128c9024563924257ea29cc26104c622fa0cec5390c762c544568d870ac62c7cb5185c70dce23ac3758b1f04561184016801b08be13dc04c8a13033a05b484c48eb9b0e22b42b1863b0a7208ac37588eb210a1854aff48eb963e05b430a8a128dd722b42b18d87163e5a8c37385590a71158e31d85630d0b1bac72e8e5f1ab645022b1c63b0a72362c2b191391b1e361c115802d003614e46c5846108be158c27b8099033a2c5431d80230b8e282c34288eb210a19540f281dd2155363e6c3822b005a006c29c8d8b08c2117c2b184f70132067427a8b150c76364c2e38a0b0d1642140f887ff2221362e29c8d87162a18ec115801b005203546c78d930b8e362a6c9d1390cfe452a6c7cb151b1e171c7328e630cae49ba6c7c01b045600a429c80d51b0e18ec6c5c9cd018615848114d878a72360430485389b07103419f83b11b9d22b658a88ad0c7614e433985d51b03155c01c4d758ab227026b3c46108ca29e47748a80962b14e42ab8b149ac7186c33849218186514a2d8c9210b62117c33c867f1ca639449374b158c76248622f911e8c7714e420588ed0c7624842ea85ff0c1e18543048b2b14262c7c2b58b149ab719f433b926e93831184231866513812c56b02816d112a24542c6492191da17543698920938303fc29f4921926e17fc371c6e30cdd23b62a48038909b1c5427a4843883610f23eac3af08791b9e4ed825b15c1) (q (ReplayFast.packedGroup 6 0x117c5099531094629f62588fde949f20cca6c4111905e0442509c46108be482445692248223198c08846f5864a534a088d50308c2008c23180290221151e967843c82231d1c2a386f514e604421b7c43525b90dae1b7836a8deb157c37a49db87b6588a1c7c42f0cce095c6ac838f0149245e20e92c68deb118423186630de91b9e3d9860d1d091aae0c5860d1c1919e6137832522e9163eb3989170b1d081e52786e70cf2293c4ed8a13010a008c00d809b0d562bf419586e707520ffc1038a7d0872235c44781fd0baa0e2458787151bd5293e3558afd07fe29f45708b1f166a293c5098df3111e235c21e4a4f833a293c5708b1f0cf22b0a6f9c20708c2117c6f98b0f0aca1c5427c95bb09e937ce2f38d99811607f259ac19d149e2b8458f86ab15fa0ea4adb8ac39bce2b0c5874ae18d562bf455995b714fa0ffc21e88d524b2366440c4ac395c2081c22f818908d242023b9c77323ee3f5253ec417083610645618b351b3e29f2595c7a7211919e61a486ab15fa081c35186b50cf2379c5598603161e2c7c3da8b2b0f4e42341008dfc8d571ac435586a30d6a37cc9894e058f6a1e9c8704df39be62b8435886a300360a04137872f1b3243726f9c3490dce2d1e19992509567183433c45c788ce421a245c7150141081e011801b040e122c52785c71c1202822e3c2070916293c5598a1302d62b843d9816308be081c2458a4f156616947028b470b8e118422f84b1097a44725a3c48b149e058c1038ab308be169470284611f2e3e5425185c78c122c3a245cb47040e284c2e38643163e05bc3738e050e0e118422f8559091613e25a3c5c70c86081c58783890c2e284c58f816f0dce188423095130abe3c4c9f28b3513821cc406f946914f9171e1038a1302c637cc0b1941d15fa381438382071426117c2328e0d0b4e18245a387fb0fe62c3c57083ab0b8d38167088023040e381400d809a9c2338141038023003602847088a4f1c13081c55986091c1138467028e110917058c1038a13163e05bc570841108c2008c2318e8b04721884296848a9c23006c0118e05040e02840b186091c192d1e22f84650c862d1a6f9cb1f02de37ca702c2071426058c22f84651c0a276c0428e11149e38540b78b1f1c1a190c2d387f71f39385670286e69c23081c509816b0dcd3816230845f1c0a0e24587856509ed383622f84652d9538261038a1302c6117c559816b0b4a1ecc5704e05840e284c0b18e090fee200c7028e0d01162c3c3048b1f156605bc5278ae1082252a2702c2071426058c7024e0d90061fdc230845f1fb23f3c2c48b1f0c122c3ca97855f1fa538267ce8207142607b40458b0f0c122c7c0b78ae1076a4452702d5b7075a2bf46e88ae09be73a2c5704dd1881a37426d3c4352a952aa619f842f1b4d1dcebc484b1097a47b2103caa9030a180c30a860d16562c3c58f8207040a37cc47587730b1237f43f981388ee7117c891911f0ee6050c87c4df388c2117c3fb87eb1bfa1624853911d0b6e44a2103c1850c1a2c7c30a8b0f040e1a8c00d8e050b1237cc3fb827f26793816230845f223a44347ca84b1056212ac89190f90efa447a103c207030937ce230845f1f3e37cc8994aa9830a2aa4103ce050692081c351801b08be180c30a860d0ff62cac5878b1f1bfa0a042c4835b21a538161e08ae095530614011801b0c2a027c5544dfd88c2117c85891272266128c2db914f0fd64582554c1850c062cac3068b1f0ad6185458789db15522bf42ea81630d461ad422f8211034e071453e84190ca21b9c12d824b1142215c2dd87b50f4e3e7c6f9c4a5224d37a68bd917105363eb2554c1850c2a2c3c41d83c30d561a8c011801b014a0ccc19789db15524afc04f827f01123e943fb939124d22b826f3c6150309378e1ff94a29bbf101493894ac9bab49cc9354dd1867e0ec41bf4dc58d621a8c00d845f0052036c3978a2325ae1cb44c6921f20a6240c28b86729b73157c8a04d9d867e0ec4211839a9b331cb45544d81884e538a56dc7150f1504e623091370272128c8a94ad1a51a19ca559cb1f02da284a4d5c41f01f5259e73e8e7b24dd23b67d1829521e9061633c8d9d12ce0d24a5a86a300361ad422f8465030a0a04476819d149e3b3c58f87b50f4e43841378aa891db259c476842910665364351801b06920a040ce90e504de288a476c18512ce10144d58a1f0c9623b4338893724b2205c531c79d2665287e0ce8a549357259c3518349030a1ad4232845f1d9e1ed4999418592ce0d24a5a83890d46118435a8b0f135637ec58387b50f4e451c0c28f74937b260ca5649ab871236624b3c3891b0236641c486791b022ba4568840d07861a8c0c494eb107653641f09640909b5744a7646798cf2259c1c48ad1296a2b8442683ff08c2117c38a84fb09ea26f42a4832b1dc6498c8db8ab315ca367c531496792ce2b6c1ff819d109a0ea421e8eff0836287ca438a5492cf52d41c4845f08ca2c3c0ce8db91472259c4d58b071b6f24dc92c94ac95b719e442686a30d6a117c2328ecf0f6a119422f8ecf07fe0ea42208eff06562b6c27d89b095b70ea41ff843d08360eeca4391170f4e2c92426c679296a0e2422f846511aa49644268adb161e2b8476794ad163d2b6e42688db1206235492c86791b721194ad2879d269229243248b19295a) (ReplayFast.packedGroup 6 0x4e408889e114320cac3638b1e934b04e420d8b25134a2cd61ff8dbb165f250446e87d4964b0cac2bd4b1f81aa1184231866f0ce6191c2a4853c960f28642f28b2491d70fe44754a49805227f45808a67158a2bd2475c3ab08791ac621894548a635bcc99a82eb01f504e6298838902721ff42af88ea8a6314c401486b115d235d401481111602299c21089fd01aa118423185592bb6150457a80df0bbe371a358c6eb0d6229ac06a846108c6157c3b1853d01be197457e96f28d63035435886a308c2117c2ac85410e5e1c5427c81370f09270633785d514911bae2af89c087e715241f941398dd604e2572c0d508c2118c2a495a890870ff4421402d884600b252dc3b1256d288e06f876381aa11843b14a1f8aca259a505c64b1b511d8e2af854080531384103811100521d8c2a48a1f0c9606745118a058ce227d6b8689368f0717541c489f4805b0ec49fc40298ec6157c3c1898d120620ec270820715ca282c3b18549003600a406b802d0ce219cc2ea8d668f0720ec3b180d50d621a8c3978a5b066615943c180a5160e281252dc83b09c204445728a0b0ec6006c01480d7005a296c55882070a921934338893508c2118c2ab8b1f130d00b6207802d003636040d09230963f081c323865d0ce2185c49b838924b2281258ac40f26c12b96207864315ca1d8c944814126c12c1e401838895cb190c20780291ea92b162108d7a956f3dec14a82af238123b647690e495670adc1568fae8627459c18982a505520a448d8431386260a4cb0f4a8190761c544064a798526446252fc7fd22c9282e5058763078620eca41877d0d46006c13f80230aae027c99e4a418c9619245974a2d9fce446a509c101061d282e2af8762940b4b5c54b49678e2a1e224aac40f12a91d8e35886a30e5e13841038a41140a1d8c06a883b12cd281652080d508c2008c00d845f140a4ab491392151076259c04f8a0b094a3fda505ca97003600a406b9049138d28165168a410046006c5028a0b0666027c5094a2d8e460354516883b0f0d28b600d86a304fe435c0118a410666027c5164a4181aa1ac4351872f10764a4a516c32f0ef64aec7fd82952375282e06a86b10d465492502c72d152d259e199878691eb12a42618fdc8ed720e434440d581aa14c6270820688cb15ac0b7925e878b53bc411864f14f10c4e8d38297239905f62b5816d2a32233206ac0d50a621dac23240d58e960354415817c81ab259c00d802901ae0354358874b11ea109c1128967005a006c01492312512189c32181a10626379416583648627109c33282570ed20c4c8bb8b3481ab259c3b583c50036117c01480d522821d7470a40398baa0e2401c89f5960e179450249b9907612324b3c3c5138223d63a5817d8ed614c432587312e3253bc0be8822903f2c54574476b878a1dac4e0881f0e9614c432583c50e6211842a58a6b28da53bc07d89990baa2294126824b01be069cad5818515f9207e29883c50e621d2c40f8e2514bd207e29883c50e621084711476b8a620f1439887630a9e1d2c71289b88ec7153cb8246e38bfe00e235acf0721d514c60888531160220ec3718111078a1ad42a789e10e9627045628a81083a1c544e08a8108c2118c22f84f509f2175404c8a191b8e3ea406f81af0a7e197459746e3878a0444589854b22821d844754531878a14c43b087690dc604443a5831f15891b8e08890fd0a9e2784230845f0ec613d427c85d5013228641d7844111b6240c2ff86e28ec723ac589453182220f1422f85310d6a153c2a589e116261d2c562831f0ec61d6c3b291eb0a2a475a3b1c46108be2c7c27a80990baa286433786c7875e3cba35ac3c5228114c608883c50c9a2a044e089e10a9e45021e2c1110a921d9c1e2855702722c4a1e2c3c50a9211963989371156e4b221e2c3c50ece1daca3b43c58ed61d9c2a483c508ca04e4a418de715d111961e2876702221a8c35a845f08ca2b946f38ab316261ed459284690f4e4882232c5490e624dc21e2c54902221cc41e284650a92044439883ff26e2287c57283ab0a6210f420b874b158914c646a88db24b2240cad294ad0ce61e7459285d51bd5119650c864b0836119441143c58ed61d9c1e296d313f911964fa840508be26544cc9259120652b440b866d14161e742ea86c70b490f163b1876708ca17546c587630ece15240888731078a155c58943c58c964b2433883c5126a24dc4c89259103e205c3db96ae88cb06742328a2d11ea2b2a232c767022200b400d8a4108ca066c321853112cd23d63b587670b4f103cb4e446591ea152422f84650c8638342d385f70f3a5074aa8840528f2205a520c76b0ece152408887310d4600b400d86b50f6a06847188a4115de22ac6fe4e3182de1e9c84f4e2d864e09bc8174e2981be51a22d8c0fd0b61389620f8e2381f6175401c4e21ad9e53ba55bc41f0e962ada70fc5152051386620b843e9c2b447c746913c9b8b02640a648f5833a3712144c28911e93846a96952a9c13101c16882329bfb2c94b768a709be7192c3268a809bd7190cb2c4b35881e112258fc46108be156427c44f7813613da587d0eb24ae3bfa57ecafd140923ae475846108be447c89684a322752c2e92b92d895fb177c5854ae187fa46da561c3ff236d1b8e37186728273117c09c912a949f10a45274a1388c2)))) (q (q (ReplayFast.packedGroup 6 0x1a8a440c3291e9e54d22cac7d11b850cf697185950f69047689f9061023a3e820abc157067a22040dc487d8fa221f24cecdcb1b0a21a24bfc56b0c9216ea497c6630a0e1d342a14375809a0dd49cc45b7925e16dc6f6401b80364e1a4a3c01b2ea9248600d8fbe920f006cbb4484980364b7a422c01b2595207e00d96689027006cb2247c7803658223e2c01b27f51e0e00d95f68ec7006cb1d474f8036592239fc01b0e9d1cf600d900a8e33006c39e46eb80364c9a081c01b020517ae00d85ea8dc7006c9d446c780361f1235fc01b1bb91ae600d8a428d57006c3e346a380363a5a34ac01b0e7d075e00d81d68d0b006c94d467780364a720d1c01b0345191e00d897e8c73006c983463580361ae2017c01b005d18be198830e8a4b12a4483824489f70124269847c87e70ed495b43ed80a24a121b8c59904021a5201bc64b006d0b36024847a80c70b340318455055a39321acd27f1ba50b367358e7d0ef639ac73e82cd0ffa39f403183590fe2189c31a83ed0da2167c1b88ed11db614946bc8ec50b0612ec690437180020dc46be82a51ae10fb600083ed04ce13ec1f983711ae113ee13395dc87db006c40988150e1a1ae21b8c001054e0ac4743435980020f7c1f68358859b39ac0318e7d00020f7c1f682cd06b31fc41be42cd9cfa018c73584fb0ffa37dc00d83df10260d6440a86270eda1de4388870d06e21c8435c82cd0886009cb9944fb9cfa18bc3f284fa8c5f1ff473e43598ffa0d243f88359008a189c31a87e509f607fc0ad81a11bee167a292c0011d823a0c1ab8eda89f718d431785cd202e18e43b087790a790d6600084fb1d0e3a541ac8df886e3333c543952106e113ee97e835706b63802166c001059a3a0c6da82d31db113de6348d272d463522270cc29192e117eb518caa87e70a941488ea080c70fcc22f8e491cfa1dfc1f980630002391414b8e4088c704dc96643f387e639aa230c13d26dd018e2308e7d00c61da4724406388c2018c7244343ae1a2352031c06306850b46039869d257d018e03192bc859b000416682d11d250b3616782cd1b9111861f98e6b08bf0aa422ac0011c810fce3ff8e7c85a30b446d6419988320ff41198893033256121e2c3ab161d08be0b6822e87473b8c92b8f1685b309bc16c4389803603449af4207a14a3e4c0f0907e833b006c73f802f019e066a08dd5d5023504e600b9352823734f46a085db1811044667785e517d10386892858922ad0356b6380d51f3a0a6c87740d5856a0a747c7403987520c94220401b8222006a014c3b32711006e08d8029126a006c270820708c637cc01c819d14721aac3388ae5138100a60ce80391bce118401c802909c2081c09c89911b421edc92a80e12486069caf6841b08c637cc12680df003628e435589c1128223743b189c701aa2a5a08dcde70071038600d84630072379c535401b80720e24306801b01c2118c53884e1040e117c2a584690abe447a070c01b00521384103813901c224d4231841b24aa37cc1d140e180720e24306860309c2081c2318df313810356014803b8836008e19494d280370e242ea84e1040e00a423180d508c2006c2a485511362150406f96f28037118c00d89b102721384103802907121754592401b89c2081c01481390712175433989351322495401c860d0c06106c2318df30442093492183f31e2e038401d81a70052138410381391b421edc01c83890c1a180c24e84610046006c58c8abd0b6e0eec9c4809f15ae02241d48fd08077018409c84e1040e00a423180390712180c20d85d50ce624d44c883c51b421bb449b891311fa37cc22a811b133e11a401d88cd0a3a147c0ac8717017e1ce44af884880771bb430e87190b1a162c39c81530f1a25749be88450d8a00ec292411b8272138410380290712175433989351322368449d88f908c2117c2db8469241e482426487fd0efe046c81a43f3871217542708207005204e43398935083649542318df3049a490c030822113220f146d086ed127623e449b891308aa26744e689d50ad61ee40d885b712121c640558469098e13242c6858b0d7e00d4a6043a39446093209cc0391bce2c4c1c485d509c2081c58f893724b22ac2014c139007213ec0148111160200e41d18a6708422ba41c48613040e18343018af50baa118422f8d611f5216dc40f911c87471bac09c42f581fa553a0c2c91511fd04e6014813902222c0209cc029007204e457a8603030904e6014813907e62bbc2318a6708420e8c10380390d461184011801b0bae3ea46b083bb0b6e44bc89b827f0ffa0bd499e4463905600e21f9c6ab00710e8e01c8029296a18441d18ae8807300e410394b50d0a00e410380d507e504e60148d5a8073067436385d50712118c01c8a390222295438a84f680731b1c2ea81391bd600e227bc46108be13dc27a40398d8e0444583878308c6175401c871509ef152493141398f3a044423186c70baa56944c1898d1322240c09c86470cee290209cc4630d8e17541c4813908c2008c00d845f0ce2152437184f715f91b8e2a48111071224843718b1288c71b1c2ea819d005227f451985df0bca044457a8aef1602251c6f5864b15961e7420288171306263492a89030ce2035423084630a92269429e46c78d8e00a458f893724b24b5c54849a58cba199452446c7934a) (q (ReplayFast.packedGroup 6 0x9942eb866f1f5224dc0d392590736205ca5683d70f3a0df4514403b9442099c13583bb150a286c328841907fe00ec52589a78bae0c94968403b9442099c21b80e11b7e2944503898f11ba00eca8089a6940f099c21b80e11b7e2944510826b07762a1450d82651c0e1e74af1958886bf35e41e6835e93f358bc21e49f187fa5834b0349eb85e6595ca7749dda002432c0f0909c93a3069c2dd41498c9a10f416f88d311b602e492a8903049a19c406f8549029126863a4830c8fdf19542f986828917099c134843113a1113e3f78d58888f179433742e59322231c1728822859f19345d3413b884604ec1ef844f059e066e3ff819a859f04ec1ef84488337099cbaf413b8276066c133826525d6008400c848a833749940cd84472905066e0cd89a104d209ac1fa82651c7e0b3c723419ba4a249940cd947a862b1c54975419b888e103c00c802b2906066c18a909088ff4a34434413b934204ec4ee80a5081e10344f5826704ca11fc3fc8dac93d727c4a41831504ca27aa4f8c79d003200ac1329483033627c499d8a8693e3099484982cf212927ae88582cf21c92776227813b84ce09a4135826513ba04ec1fa49dd888e099c132884c88ff37a423f91ad052a3f2a4e8c0fd06152686132826725d6006401089a113a2439c6b8829507861c540508f9093a3099c00c802105220a941538f8f21d20f0c24549a184ca099c97580190042433486e90cf05361db47c6871529060282418c03107e911fe15382911f750e1632b8350834311f42d040e1a96e11fc07089bf296227e456386a5003200ac35b87b503422cac57540e1a96e1acc352801900561adc13280e1070a1ed40d0872f1062268439689eb02de2a6a4d0d0dd06b6455a418d08b211a1e9c3968a9a870b0384418864107fe11fca5b8605299e281c4d089dd070a0eac77f83c511a627c44e84a0790621904a5749f18caa5b42070c8310c8211fca5b89bb295e2a1c35986a5003200ac35b87b503422b4c959872f0e5a03848454831a96e1a9400c802b0d6e066c4f887b5140e20c45148ad302da20e48484831906205bc0b58a3c906342343d38b210b2b20c42ca49f188fe52dc31f8605299e52c44dd89a1134e28644ee4385803200aca5b83850c0a06842fd89f114da26b44dd4a6d8c820064015894d004e035c320844307ae35bc5368a7514031cb471a49f1936626b641c94e4879f262c4c788b511ba3de41e7843a870b19041c289ad0b1320e46c3447fa65e1a9400c94b7296a181423f802b03421adc3da81130042027441c826514021624043933b13e116261328f951f024ce47cf858915a5280600c802b03421a9435b87b514022b345818b2b82de2caa503d4b71aea281a6e1c0190042026c6dac26704ca36b690b95a321de0a5486d4d8b9126496481f96ac9b0b099c13593e292cf15844b34b21947a2864590436f90620dba6bec41b1af32a94a564d7593e25a8c4f141f98ca206bc0fc4d6d8ad216426b3c1cd2739155632b85550d052a964c788dd11d516ce1338021005609ac552444584ce09ac3eb839c862b2a1c4f5816b1441019e08985b31ace35b41d383b9151a0cac0338445062a295a6b3cd670b66044c6b6c019004e035c6b64d719ae235e26b6c26704ca406480d8293203d359e2d9811304ce00841328d672032406c1938067052e0a548138f6120721df43b890211c3e408a6b3c1131ab7006401380d6954b0e6cb5d839c8b6702e408982670032008413285b32ba235d404d94eb2a2e031435286b70f6a088c5438a9b07521e9c5468e750846103c93c45b3818a044c2d98d6d14ae359c18ac31513d6021400c802101360c5c6ad8fa2862b0c5c089826704d20ecc1db8a87066a2a34215841907f210e446992550e960c5406f82f3049a2ab43269297106a2a926b6c11304ce0064010826b04ca1114a768a850135111621683bb044a044c00c8021013627ac0428d6d24f21114bb945b3822635e46be806784ce439c13290cf04ce4bac00c8021052a3e448bb9351013e026c8339039214643fc24e820921f643e403385b320fa1b244b44d7d84ce09a41958321151a2a0c212948e9af3099c13290d121d20a4487b4d75818a030c5104d7184ce0994b7790e69acf044c133801900420994b0194ed2072027c88684f10a2e44426adc26704ca3e443bd95a283e7040c925411f9ece047c0f98f7d02424032592c0c50186310258fc07700fe4f9243ac12f10ea19c258cc25b17512c4e6eb824a960f1b9c955910096030cfca614afd867e0ecc1bf461d81860b7a117c16d045e11a444b88951202245428f861d0b192bd620b831b2db92bbe20c8323287a2e9a574c1af0bbe3ea24a4c0ff12912b9621880fd04a52b5e18d8acb88322af63968a549563153c8db4a97ab5615040d3873124a52a4643a812e88a71edc2294a718cca29ae92e95e70d7d007e012801f120d299e2ef8da494ab0ffca4e843e94930ff40608ead0319290e325885590aa52b2520c3c1042928e6436873894670ff46ea88428b47168c75a859e944749549214a19883627f61fc96a093c3155434541f9883207e412549d5875e2c3a4e6c41b1ac1163e0b9858e938f06bcaf847538ea61d3431a49c1812e024c01749b1a7d64d324d2c7d7039a57b24cfd25d0d530f5c11f46a38d4e0ed419f86a90d3a) (ReplayFast.packedGroup 6 0x4e14076c2a5221101be24488ef11e221ac95280ed0a9e17ba02ac04504ce01cc1a2802f07d24aec2158e77265a438c5759149006a44a473c942b0142015489a901726ca068ca554055890612842e78d2304de339201ac1911f4200d46fb9150806b06447d0805509ca0a6401a829b21c60aa4884806f037643ca037c29b24ed00d614d90e303223e8402a82a9221200d4029806f026e026c104895085371b7c01a805304fd0a660c88fa10c62134c02a9150848b0a7c8794191806a06448a8824505030fb487142458322454402ec2a700ba44220c8d429055e438a02ac03500aa44640c890e3055e0a5c7d084d521e5064636f8d5e80ab00d402982b7055a0a847d090e321e6372436f941103220a0201ac03522a2015488c82b7055a3e84871804923190156122829921e6015414d8fa1006a0abc8a8429b809213a410793d6853300d48a8927700aa00d48a882a305323e8202ac055048b50a48714055806a454402a82af1f4101568a4805521c60e5c89a803522a21ba427186c3055a44649b4803522a21ba4024829b221225d485993f522ee139409b913f048a41821cbc05521c600d48a8829b22120124269839709d60ab488c44eb80ea027c09b80a1052e43cc17e959f12fa167451444e380920a6c884803522a2127425684bf226a44fc1cbc0752911015631491590dbe50d4815851900a9048e1598122853700d48a8942905230aa48714055a27e1394955403580ba442401a91350c623e8402a8290806b01748848035227e138c6fb92ab1f420a4615390e2806b383401a8549072d01763bd9164806b423c275807700de01ec03c90b31f4244d487981e1006a0a44871829b2212297c8a48ddd095e017497f930e9c2b297c8a44e0d8ec24592091c05722310176850902b00ba0234091877d227d015602a93de89d713aca0390e29c031ecc40444eb852243cc7009385221213ac15390df1f4113ae9c2910909d60a9c7d04e01820241a26fecdfd22310a4614891091c0201bc09b90389c030a547d04dfd900645226fcc7f722c137ce15b8fa092a3446415690e30c5245644a884e909de44a44adc515227d254615690e3285216168a48707093a44a44ad913509ea1ba40a1836d21e60bf48ae858522320ab4871862922b2392c4a9895125224bb446f8975211e020485945858dd21614022908f11be238497689751bdb0e2c8594585a0da45dc0ef82092166461c2c2908e9bd701cc0238ad286db1ba414b82a121c64464023845122ee45848598583230e0794847836d22d5256e24e84d9227e256c879829721c618a46f4c51522b1256e03a86c105fa4af48ae82e10dca145c385902b12a6254449e929112b6237c39c908f0e2e08248ac9119043a379e15690e29bbb01dc03d846e868f1f2c1a3839e9baf1c44b3a4dd58e5a5142225c8090896203a354c25504a618843544dc9808e4f5a6e1d4ad18550dae1b590d69b0f037c0d395aa9b030ff496845c7aa36507c2e34d798fae4d92583c7b32c6a2c1a6bac82f0c1a55c41dd87d10e761d0440f88089acf0ff446988d524aa224c92181e524d51d8e21587628e9f0ed43a749679072259a4bfc5d712fd0f161fc83c4965710346c048ad896a22b2590c3e1237905e632681788fdf18fc3f74b038776359a040c0450101007e00b801e94b7108c52d4aeb89e64f72554c3b5155109162548244849f194c12746e387c61b8a460c40711810f4e205967c879b0f341e94921880659da3b1d6510ec51d3e215874e8e7b197439e43c7882224821a5c3c70695234620488d095c30314a9f4ad380024fda566ce9f2e452b1e1d39168955b0f04a3f4a9b87765a7a371c3f10dc51b1e41786c694af0d1c3cd4a45acfe234a373c4190045151e46988ea891710a441992dc88674404a1486e68617151c3374269862e04ec5468a45063e26cc541848b0866295c556842b04ce09a4186830b0e6238a2543c2f305d653ba174c26721ea099487282e905de442c8318137052a3e8a542c26721ea09948728291221529ce24d854094db49dc879411987fa10643268ae1087e0464a1b443384ce09a42194a5184ce099494190189497106cbc148638806218a522c32b064e2a324d8c48f136128f62c985be946b0ff421f88d5112608ca514c203041e1732510c3bb2aed268613382651b5a1ffc42644338866268250dc3a90879278e4178d588d6717746d246adab5a19c2341d4f30d0503862b393ae813b1964a84403b8076278c04e80e114961ab452886b30baa17a42f285df146a28f45228a078ae227ae3eb934c8d67281c2bd46ad905e1ab45398a1a8d5b20bc52589e308322ba49ff8a4481c310dc07086ad14361acc52889eb144a043c96b8a2093d7099c1988a2911a649544c889ea94530ffc1338eff074e10acac446b384ce36fa356c8390d661ab435286b70cb64cbca2c8a35128e4e8c51e409d8076370c01d8a2913c6006401088030e2a28d404e808b1f3652d42f48a4a9453099c00c802104ca28a438a809d109928a600c80210136440a503c325144100ee21b826704ca0eec6b38a45140e292c0709101007628f2503c2670776359c522826b150a286c328841907fe09945038a3d220228a45368a75834e10641d48b1294db099c135839b264a0e842178a250f6e2944927831b1441281e328826704d6))) (q (ReplayFast.packedGroup 6 0x15c215874b061a0fa4164881f0f361b8c38880d480bb18fca49405b8f6650ca02cc5710bee19741118643009a19dc98c93bb0b42141c2e487d31261015e3a5802b00321d8a02ac57127de557c39e404d8c8619dc92d40418f121c6c3c5403f9072518201ec15300c2210201ac061015242e200ac035225200fc8a88015093a128c25a84bd097244d489f8fa122920104884803d04be29b2020c03f22a200d48948015097a3e84251913500ea12e48a4849d00b500560269159002a01047d0401580ae43cc01f91511cee39e415a82b7055e442488c801521c50106026915900ae43cc020803f22a200d4894807300b2438c15482ad2212446402a858480b30134314915880af00fc8a882a3052e3e8431490e2809b00fc8a880352252013488482b5053a0aa41598fa121e6438c88c805708a245840398041006a44a473b8e791bfe0c1c8ae8059226a13644ad4059807e45443728041006a44a402c913f09de14b48a481df0406160c8c390b280b300d428a9128809b010401a9129007e454402690f305463e842c284ef12b501360208035225200fc8a8805d009a438c1578fa10b0a01cc02ac20f127a13bc02c404d8082017401a91291cee0154569804d00ad017601f9151223225446f94055807e454473b8e79003a004c0398fa1056e44649e1827b04fe0d8c34f92a700b9010601a9129007e454473b8e7900823e8415a82b705460abc884911921e6438c02a913f002a456428d902b009a05047618ad2802b1b64a74827d002a004c1b48363279a4a9c353805d85960e1a02ac0352252145c8158de9007e4544157821d21c5010602090f3007e454401a912900be438c15482ad2212446457c902b00aa4524107859700b9015602090f3007e454402f90e3055a446426a908f0552442417e915d00aa44d437480352252237c47092ed12ea4e0c859846320c1017e02a804121e601cc01f9151006a011c02f91090566048c88c914908a24fd426a846f0b4a119c2e78d4680bf4e6c01a912915f2050c02cc05d2055015602090f300e600fc8a880552212016402dc2a90246011c871405980aa44248a48059008243cc4be85ab2b3e01cc1338035225200fc8a886c11cee39e495e842b0142027c0e693650052040485985cd20c201842bc8969005e423c0d18dd880b300fc8a880470521015602090f312fa16ac382959f00e6099c01a9129007e45443608af927e24af48308dd9007a452402a908f00b2011c87182ad22320e2c859806112d10166039826727ae00bc0e6834529f501560228721005e05742e6403d95f24af46ec82f905c21c149f8906112fa01cc133803f22a24f742e1908f2166054c030803d223217041a2802f008e379a01ecaf9205602a401a9129007a115c73b8deb26de438c089825d2171010601a91290082438c314915900aa015e28d902a80ab0104871803f22a20a8488c829d221200d4894805508c204f489a836d2291015601f91512e5204f414e9108808300fc14b9150807f00fc879804121c6029c53c404180824cb47d040418502091401fc0571f42010487180590082438c03280571f420154847838b0376200c3fc90b311ca45248b0815310f600fa020c04100ae3e8402d910902424284815405b8082015c7d093852142418408a902a8083016c3be804080b30aac88c404180ca015c7d080352252015484780412212017c830805900d223a4433808d056212ec6fe4069a212015c7d081bb0562446202fc05b00ca015c7d080352252015484780410a5e44d4252805f011a218494887c100dd016e01a912900ae3e8489f806900b6446415590e32142145c8154069a27e3e84093811d270a442202dc0571f420e2c859805b006a44a425b806500aa423c020808d10c24a443e0819080cb015c7d08055211e07b40f08ded2231017628b913e80af015c81580352252017489f876f0a36456202ec0350a2e44a202bc03522524cb487186c900e64aec2158055211e010c02e8057270a0c2418081330d72419ca15809b226a127427981bf229242cc03480ec80bb13c47904057a0c2010c0398055227e017402b9135202e137c05083bb273d015e8598061006a44a499690e30d9201cc02a908f0906127c076914909e6015c03280a081db11bc4b44065a65a438c02a908f223208540328df880bb010c01a9129265a438c364807300aa423c1c5911927e644d424f80ed040a452402e8e1a81db24f40764065806a44a424f87c100bb238415292ed22124e0c17e915c80ab099c01a8e771cf201542d5806500ba3e845758073008a405c8a492bb085611bc0ad81ff0102382c1c8802f0c8e4974163862b0c4218b41fa80b7046a06741bb92e080bb019489f80352252017487185150a2e456410e902a8503029c88c406580aa0a047d0829909da135c0329148853338541408fa100aa16ac4be806588de0e2c032428180aa16ac57584f1202e4524390846e837700d489488030ff24524707916083231fe48b0405580aa029e3ff916480ab01540328fa080df45843f8916480cb4464155828080ab099c039804525760b8402a872102b6020424e84df005e044c0799135014e4184032938f0911015603992bb05c210ac99690e315d64524022911904ce42cc9c4839f03d60d1401780a700aa127427884df227e44d4034806f20c2) (q (ReplayFast.packedGroup 6 0x2bfa1ccc91b06190e5e3e7934c87230c8ca3343898b6a493a1c3c09904250dde34c8693132a1f0c6e9436d8442117422d8653152e232406f889f05e50da62478a4686cb123c54b4363a8c6243a186c45d08b206bc2dd43098cc2522a183c085075a07f214fd205200e0a7c8e043019b86309217fd25513222a1a17eca0b05f74a34431400580be190c111848f00090be602f865d0c86088c2fb85710b924d34002c49900c64c64283850900090bde22d845d11910ba62f294ad24be263430c8903088d0b2e03d89768563578caf442a584ba221405b429d8cb6083c12b429b8c96193465b40e18c82038214ccdcd0bca2b42148c32325a50a3e58c8d248513050c2a042818c261202035c06b05124c42026c04d05022efc0b98c0c850305ac0b78c62809b31445fd816d1a410016002804c84ff0014538426b800a35d2134c0051381099e002875283e700140f94265800a1a8a12fc00514d5097600283888037001400d4245800a0f1a11bc00510890876002881e841f00144094209800a1f1a101c0050f8907fe002878283af00143a741bb800a1cfa0d1c0050e7906760028718833700143754103800a040a0c8c0050d8d050600286be827700143554127800a1a52091c00503ad04860028684821b001433b4107800a18d2017c005005d03563919574800b0014086819b000a041c06a8d70820f3614002826704ca0c4c3f2810c81ab001409d810701a9047611c823b07ae04563108256821b00145424107864a09a206acab5063209a2034c3f91495019e8b78067237e0a548014067855e0a5c7dc406589e61a2a01dd04323fe14649034021aa56384491b84bd1ff50066307868a800b019c1338265000a006409e88ec80330194033855f028e001400c92b100ca019c2af826500421d9406a8069052e00ea034c267020d00ee91b90510a3248f2015c2932381009e90291b3052e4612010c267004209ac9f785410f0208fc11d84df07ae1c849ca839a8033019c1998019004e036c086802b004e006406d810d00d200ea086c005205901a6033833100d203345414069800a019c133826521ea4394174829722be1d948a94005821a0194033855f06660cc418b826704ca1da43ba877b27de16742a08115027a294492080050056047409080692dba2a0a090c4170832297208ec06706622894034c51900d100ae54680cd145d00163528019004200ac11f823b09f60f5c002811d129a167c3fa85b2823b099c13581ff04120e6a08ac77b1b690436b6d8066820f470c8dd8519207903b620492d70e5a51c206ad0d7207614648d040a9956e3dec8b982a3233d0196033813704ce099403240a78c9a2bba02bc99124aa194c02b824a80df51e4a56406780ce01ba04fc6410cb6156c3b54073834e174a037c26500de26cc03989bb04de20ec872407380de20ec037840d089a0ee4037c07313660064010802700de026c04f89bb04de029c06b9516814f26ec35286b704ca38144e4409f9ab653aa039c9bf13664a6401d406f84ce09944d088ec80d3099c13290dd21e2417c14b82ef229a1d948aa405b8e46295202cd25513223aa402bd4a11ba501562b885f30b9900c602f85710bee19743a580310662016402a87150efa1c443b885430a824fbc3a88057103e4f844b1977c80af099435b801904ce251c833884d0ff2167a02ac5710cba17dc02a934d00620cc40379363259a1d2c02c805b00be015a026c81f0099015e3a580570efe20143d994331b59015e2a1850700ae26840344057903e01cc6d6405580de01642fb874b0f921fa402b806900aa1e0202bc65d00b200c4198806f0bee1f8c3e4874b00b6017c2ab87770ea2015c31a80730dc211dc6d6809f00ea4b34a45407380a25c7413d405784ca008400c805680df1d2c018805900b617dc198805f00e61f240538dd7101e1ecca1980a90aae1ddc3a883dd00de207a054c78125621cf2053c07300b617dc2b8877f0fbe15049f7925b0b3e123c24c942900a63652039c05b0bee15c432e85c9269a4ae4406880b09321dfc3d587af28661cf4037c0191b29016e2fb865d04ce016c1cc838b0722203440596830efe1ebc39e405b8bee1f5c9b1405980620cbc198874b05f6043417b82ff00b2016c03784551c8a0a5c735406f8e2a018a02dc5f70d4a006413582650ae2016c38a809f00de0fd423e884d0ff216942cf823706ca104a037ce3f1c860a546b5405b84ca016c03484450bee15c432e87e926c64d349668dac80d34ac43c0405b803209942ab805680b300c4198805f00b2123c034881f00b61d443b8877500de2a6c051406fa1ca454c1578fa280d3041c0868059091e00c417d83310bee19743eb936303a600bc02885f700d10146a1480510b4901a6034880b0ef62022034d2cd00cb36b43bd88ec80b317dc2b8865d051d015e04f8dac80631d2c02f865d00ae0164080803080b30c3c2fb87d708564d8c188838b16420f6c1f783f100b1017e2b885f70cba125c3e940318fae4d94018405985925a0c2f5881f0e22202a018c5710bee1f5c9a6806300be0c0432e85f70fae4d8c1c8838b0ae21724297849708560434083805700b2499401893ed00ca20c2018d6830e2201a431a83f500621d42034c7110c6a1d44209876d1c01019695c841280bf17dc2b887d7269a028c32e85c9092e) (ReplayFast.packedGroup 6 0x6140ef8477036a2932186c115143a11dc526818514a6106c18687b7038a0eec21693f914560fe450d41c9910e25e43df4115830a04540e483830c92174c2f9882b135d174e32481df036a153ca878a8e836b192434c800f00121174349869708b217cc33789351282246446e85b90b763b8c0da8883110e257c4bc87bf0a9e1ce49b84383839211dc1c189d8889b115c22d844d2d6507260e4847708ae116c91880b90ba619dc34a46a78e5a2a9a33bc4771bf62c7422b845d11fe24542c5879d0f4e374456f45d3839248c405c845708b6192433b85d30a962714b0989df061a1edc1e1869f8c2a2a0233bc649246202e422b845b0a9e174e28f88fd126e19b20e4c189031611dc0e4818b030e115c22e845908b619244848e611c9e1a7c72a41c98ba62c7208ac185022a08f4a8b83d907ae03440678631017211dc22b845d08b6072453d8aa70442194439688cd11f6148a0e4c6490be61a9a0dfc1bf03920972318cddb0c6a080c1294115830a19dc08a817b030e058c22b845d0d56163448889190d4e062423b85d3031205ec0c3816308b225fc0d386310d5318d435446ab8c8e29ba08ac47708ba116408a8b1d14de1924353811d034e2a742dd891d25ad045623b86ab14f61ae406880cf0d6e045457d46b988ee115c22e94eb15be1e9c553858b25f2381a35bc47708ae116c05c80d1019e080c5538ae50e5a2b0429188b72a151aae324845d08b21a9ca7586ab123616ec0d3811d092e2982355c45708ba244c92c858b0f4e4b5c54446a78172034406786a504062522228c45708b61142352c45708b6114452c46a393164b5a08ac203022919de33b81848d3f133c23d46778ca2088423b845708ba116c33b94eb0172233447d85f30d2b160c553468588ae116c2c18a8e8cef194411085f306c711dc58e836315bd191eaa786358c3203c4017463188ba29bc92f8a6088630eec98141038862040c129436388ae117422d87a706c506160c289e508ee2844324845d08b218c43db85b910ae24e423b866f142118c623b8a110c92115c22e84590c62282424b89f308220ed431a81a712fe246c489858d0b16058c3ce94a88c6b0cfc23b8a11073e10b42f989e68c6311dc50886491d3e27cc2e889fb07521612313c619085a190c129925d039e18b412e82a50731186607b95488be7117422d85eb84422422186c64908ba11642dc847d10ae0f444cb4185861a06bc0c28a1d085a56c22c2c3ff0bd506162d581850c920c340d785d10be6115c22e845b07fe24242f585851c9e39840f185991be917ce0d38a65085a415a2f7c3f9075617ae22e845b06160f4448445d1881e537a2e0c88f060d160e3968522861b061422c845d0c9216ec42b89390cdd06160c28477149a2c741868b331e6229ec1108651035e11521ccc10d27190c36327847707320c3453d44e3885a09fa1ccc47709c60e644ec44e388ee3a7c56f84050c9e2a9c39684e315f6106c1d5927525ad138e321845708ba116422d9289283a109c05c80cf0a46043447d80f71232274412943998cca11dc12f838395f63d1c553425f881e109c12f418588ee0e642718583149a29ec2e081850ba227620c2c477030a188431383830ba7125c56f43838afa507c22b845d08221abc98a85d3122216340b1838304720f841f480cf2bce21222e9c5ab0b0a13ea0c2c47708ae117422d8aa70e5a38d456f84111d1608fc0b180b90b1a061429145d18afa16ac23b845708ba161412d84fb15be24440b7858c8b8317042d5857d08ee115c22c9121223a3e5426e86168b83170427145cf84b62b7a2e0c57d0b561614327845708ba13ec22a89110b81160e27185830afa16ac2c245c183c216322d9c0752efe17422cfc0752825161623b845708b2398472a85851c9d160e27d89351b4914d641d8b2a822b109c08a941c89c70e642718a7f08ee2ccc324845d08b2125c2c18da515c61edc49a89190b76069c21683b527f1138e23b845d08b2138c53d8649092e369429a8a608b0b133c30b456386664a52271c4e31ab21edc24b85630b07117422c85b9251e3692271c833092e115c22e84e30b1a244c49b8da50ac711dc2c18ade89c7125c23b845d08b2116c2b18ac915be0ffc324866f121224d44a083d11232237427145638b0619242b1866e8b0711dc12d96d713b1158e22e84590a6b24d448c85bb0a5b069c55444fb88ba116c32788cc88fb117422c847c89e7195c278c83928b10c36210830d1af513be22b845b0ac513b622b845b29364b5a275c641292113a64d48a311aca287222ac45d08b21152272d24b0a765cf202ac65500a90e9630283a489c716ec0f1843c89bf0fb426cc5b51ba5135e3eb82f889ab018c31e449788ae1174a5684898f4e4bea23bc47729691206320949288ef181499785fb107211da23ec2f7284511de22b8459226e44ac23ac47b08f2004cbbf446f8442117422d95052ecd118e0bd820888c30ff41d593c91c39067619f8e028337123c1bc87db2b5615dc2bc87610a6a067423a819a88ab0bdc48d85ba88a34b5c396844d9316240429144459ade26a21fac8932bf50fc632d86410d110fbe28484f509fa012409143998ca2088422e845b0bb623241cc43ed8442117422d861f114e092a1eec48f2716576a186c8a110ae0c321e3c3af13e10e6e754824b0832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f454a854f09bd0f7632580d507be11bc2ee85d70baa2c141de83dd08e6133c26fc71524c50f762a4854f07ba02644a48d77038606f412e423d847a545c4da8a5907b20f5c06880cf0c61133e0c28a8e88e737ec0c28a9c88df177c2eb8a090c861774501864b0baa0f7c4f387150ba227ec931854f1346199407f89ed0b9e267a1efc45d08b60884a3283de81ab192c22e845b01aa29dc11088cd13064b5c55040d581aa2bcc6b289d30c96115c22e845908b6153c5058935126e233447e8e551c9e11cc72d851f141e133405c8dfb108e48c206ac41b08de03542f28b171d3e2b645508497875612563968e6c81ab283c06a8583162d035650789d30c96115c2f18b090132035424a8e4e81ab0ffc20d845d08b6233446488d3130626544db88191046159438a831701a9125600480070d261a3c22c8e551ad213440468e6710ca4f52237c45708b20c2472a8e4f092a2c5c2f1846e892b115c7278e9f15b22a84141826f1c7911ce22b8e4f08b239542f4846f961213342a78e5a87bf108426f43dd93a6175c4e543bd94ee175c537436d95e6175c57643098c96117422d88cd036f24d45054115822a192c22e845b036e08f4a8b950707ae0fdc05c879d2a96205c4c188cd04421a920dbc115003606dcaa98308842702b41098e99008600ba184c5e30c9617541ee8309031253ac05c836d077a08540d383df08420fb21efc457135e29642a78dd486db499c310862306da192c40e845d08b6088421088c9132a227c41087b70b9a069c1cd436da9d602e435243098c960c2422e845b159e29a4a56822129490c263258309126a260c33894ad0a922984247836c87bb178c2ea83d111e60f72184c45d08b2116c18443dd88ae11641ee82211caa393c0fe84d314d10f76325845d08b623344648983132a52b45648a61159e56946d083830f3a1edc1d3930287a306242e594eb04ba072c047821283fb115c22e822114c252b43d38989122a16440b183bb043503de07b954d030e05ec31a41b7822a192c22e845b036e07f45768df114de08844668377926a0cf62a5867083fb077c2d5864b001e002420d955314de0fb40fe897b274e06e20dbc11503be16ac00d85ed123e249443f897112b22c140ef85ab0c96115c00780090d261a3c22c81fd14de06dc0e390a72152134438590ae83fb117422d822111920dda08ac64b0036175422e845b022a17a42f284d7160a554c53782210842233449a864b08ba116c338854903fa23244ca830d9042208c3db873107b907f622c81fc861323340fec48f1ca902d63308e9f0ae2190c11180b524b6110c2d0823b0f5e0f5c1ef8473067a095c0588122816b19842b88183032a06d405a8123005e125418441b58cc215c4321822304aa49744cf812307ce4f0208ac11513da061639684ec822b192c22e845908b6152c501848f1caa23344c192d713d9006e08a8185061a07f4274801b07a2554c0da89e687a3192c22e845b1212180c73040f7838e552caa6811d07c20f5c07b84432dee097200dc4e90c96115c22e845908b606d41e889090cde0f2c49b9259102e393c7308e55099e2b349558e3d2812006c6fa835b14c10f461e884970afa192c22e845b121211bc0b185d31592104422b84591c9e398472a8239099e50822e9c64b075e16121e8c64b08ba116c48483cb006e0f443968a8e87a3117422d864b12120f2c337893724b2205c1e88d610d321a4c34785ef26f61ea22c1c5832a2d173e05c84508b0702e42288aa089d3192c22e845b12120f2c01b872d154111be22b845d0dee19ba0fec30d030a04540fe436388ee02e4353844c83fb11dc59481fd08de13a453d82210ca60d8c508842308ee20ec2b189d9075a173a1b1c4771bf60d8c12d88f313b113a61d3883b1bc911be23b8b2915f611bcaa98a7a88fb11dc1d59261142111be1ff841b088a234c21f865304421a64349869705ee265444f94bd10460bcc005845592c21f0a222c6530442117422d88cc83fb11dcaa98a7b0ca607f42378afa8707194c23741fd88ee554c53d8653044207f45088dfb06c60ef4301911283fb11dcaa98a7b0ca6088422b845d08b607f491880b9119a2a9c47d858283fb11dcaa98a7b0ca6088422e845b02c60e0c58e819715be233444581fd0b322a9c141826f21b107f60b181fd08ae448423b85f501162c321c1c6530442117422d93bd08ae11742c6401b8cc2115c22c8d8f084e48c405682570036013c89085c322390da62b885f72ab50c3608a830d08ee0da4a898b2886d306d4a898f3114ed0c3608a8b2d08ee2ccc0da955314fd090e96b831b130907462bc81d1030250ba0c2c477149a0614325845d08b60c341b482430bd62872121c24309d10da61868a3108ee29340c2864b022a291c22b845d08b2116c484866f044224ec50e88f91be22794b758a3706d2155c2a78f1c861b11dc52681850c9617cc50e8115148e16141d3830d13ca17bc0ce8a2a861b198493041b58c9a17ca0c2ca53022a544c5234115822a06d450e882b030906d608a8477149a192411081b514a613ec6d541b5822a06d45188429044211dc5268649030a0c340d383b708fa1edc1cf83d910665102186c11508ee29343248454836b045423b8a4d0c9217cc23b8115149a28740da8a53061a236c4818dba836b045421a8445022a) (ReplayFast.packedGroup 6 0x26540c88afb07fe52b440b8dd315be1e743db83c11011064623b8007149a05de2079440822b001c23b80b514f6001458e801b022a2b7ca898b3302ea2bec23b8007149a1044a37417588b6117411086531192227c21b839b03d60e0a08ac16f03f902d623b8007000a2c74526811502ea2bec05a823b047218842088aa715be114423e80c513b216c456084170636377a05ac477000e293408a8005163a006c0b180b507ae0f8c11f862503fa2b7c0c48181032628440ff85db04a22ca405b8122816b058c23b800702ea2bec0028b1d149a04540fe8adf082206240c08193047e2844310925d016a18d44ec4175800e11dc5268115000a2c7421392312512188492e95e702c611dc0038a4d03fa2b7c0828236822b001c23b80b908a22a9a05ac477000e001458e825b15be11f41af400588ee001c5268643000a507457d83630475001623b8007149a02d411a800509c629ea002c00708ee0014599866308ee001c526819715be062c50887d12d1e2bec17c83c51651001600384770ca610841f681a7149a006c2ea83df165200149c940b588ee001c5268643016a4a2457d40b588ee001c5268195030602d420d8419082e2ccc53d81f3158102d623b80070d4e02d206ad513166502d623b8007149a065c56f818b1422003e55296b2800f003c05a801b0baa001c51b85dd0bc6291c51f865d2a2615c4529864b01aa26a4b6f8a1d1bde0dda06ac00f0036001c51b85dd148e544c52985e3147e00c4513841f0c9615c405a855101aa0bdc1e58221143a37c41488a3081ab107c32580b5001e006c2ea8995113e208416787b726962872003c00f08ae155c08a8a4702ea001c06a817709a6393a0bbc00f0442287400d85d7147e1c542ea84ff08e2153c0c88f3514a620ec9318a3081ab003c1108a1d2db626a2003c175001e04545238649016a117422d817701aa26a44798a31000e20bc0698a53145613ec20288c91306205c4ca83bb0f3a59746d0400781aa1c540ba8177093a02d40ef8009000e08f40468fa2847b1a4c347886512b21c2c8a940d5801e0454523864901aa36a20bbc0b5001e115c2698099135244ac007882f0612294a0bac00f0036045452386490aae02d42ea84592c3202644d4854f1e3a03543384115816a03be24789a481ab0bdc49b40b5801e2794007801b0bca28fc2ef8a470ae217a451b85d513d5025ea9e8e88802b0be4002953706f1003e00d80d5001e025c00a80b50bca177c591848b162d02d650b8a090916175c5074015812e1a6434980b5142e27ec50485d7141e1f3c07789e70c9a00543de888906d903be3e789e2816b17942ef8b2315da2c5c3e780b513c629ba05ac45d08b608843268419119a0fb446981eb2ecd025e04b840f01de177c05a84d7165903be2078a17016b20cca3740978baa115c04b80ef142e02d450785dd022a280a077c5d508ae17a42ef80ef016a2c2408ac82f032211c489540b58cce02d43e7857109ca1722077cb11016a2cb204bce9f08ba116c04b8a7f142e2bfc57182210c9a10644668546812f3a7c04b845d08b603dc110864d119a0bdc469889f01de27ec50792430b6a1f4400a40f793ce177c53b40ef8bbe2bcc56c83ab2ecd025e3e782f8801f03dc00d80d5012e3a7c0c480ef03be09dc1a4869908ae003c003868f2102449c0bb859b12de1ea2077c01b01aa03dc04b94eb01723a7c20884570f3a0aa472780ef1c0e2a72077c45708ba116c4c1898b119a2404335851e812f175422b81150f3a05d4591882f225603bc04b417588ae116c6fd9517017205d41aa898b1202148c28f872d0a9e08f21aad5a51c0e2a3a0bac45d08b60884326890d119624044c695a50d0904562ea845d08b604546fd818b2a2e541c2d280b9050605d4579868515fe19242ee88fb15ce23342388221032229920bac44d0e5a2a24557882f2675045622b845916462b54417912b226e507c99d818727be21f207bc01b01aa15f42f180f7022a05d4a898aff26662c4213bd41f07820e020bac01b01aa15f407b81150baa05d413b42a9809e4c5213bd51315fe0f0c49f41758f3a115c22e845b02c6062407785911c9e244448a88cd13121934a568a611b4e2b8a07bc01b0bae178c06a85d508ae03dc0ba8163031207f456c8acf0f9e20bc38a912b01de20120fec45708ba1e9ca568185a5f216420bac01b01aa03dc1ff85d70bc615f40ef85d508ae003c003845d03fa260c4c4898b131e245448088dd04ee16442338175012e449c0c2941f21c20d541548440812f11bc36d83dd256611e43ca8097009e086c11c823b0fea0f5c310882888df115c417912a88cf1a6422b86930d1e21dc43c897112a61ef43858015030a1e541ee87df22550f7636d92b30d5e1ed20c2c45708b244cc8938185229d09de2f1845708ba116422d879d0f4e161c2338df521062334335851f210a02e426694eb159d07f62be80070d261a3c22c92d7102e52b43ce858708ce420ca0f907b04ee22a44a9870b2112061626892c081ef0ffc2be85d501ee205ca56879d0b0e2b8c0c483c10b8d03de4c18aaf0bae2cb42f18b110baa117422d8451030a3d1c05c866b13be53ac46680f7013207f21b6c00f001210640dc83ec822b0db45278b2d0bae2c8a06ac01b022a192c06a83df08de17742ea83dd1bf6545c05c8451151e)) (q (ReplayFast.packedGroup 6 0xaa45e1809d183a0cbcb338bfd023e2f54afd84210ca6224492a824d0ab61d2c06f854112ce25f4187411f8cb60d4408f41318032301c08c883f03922fcca3a8bc3053a04c45ea429dabf6224492a96131e2e3072098d4751786196c595835117fa047e5f2945d1829006609884770232006414e832f107e072406c86570ab61d2c4b387890f0e028c388811f0e5e0b2c91f429d907e0724afd80c31122225c44d9255116a263c2469613053a0ee42668e070f3a0f7c1ee8d0909e608bc68743dd8c1e58c214ed5fb112e22d46478c81053a0f72266ccc71e2e33ca246c83f0cb62caca2c80d9033e40440b5816d1a51006600c811888fb1e9c45e40198392156c2798c6b00321234197874b2cce259c23e448d839230b4b098c7318923c5c44f88b307be30f200ccc6b107e0724595801908fb31540cf8c3d01b231940b780c50a9a404a23bc13108e508be061854d0bce08ba239cc5d08e34a6466e446f810e5a5a233c16d25dd1176924886888b75084423917888b3183c2aa4131a99a0462025c4110095046608c81310392350422bcf4719e111467a38be4823304640e484510a9e07247a3845707fe07241958a4b1b3e33ca22bc3ff03923cc46798cc70646292a228c1c9026233742a792d708831cb4062898b131a24044818d630a410ec6afd8893126e282a16acf47187904c616a81311a2a17440e48c1b18e2096c6968e1d112e22d4678840b0333030418e82c1033104c609882d584b20462098d613023207240988bf329fa2f92098c83b026206de207946e8263072429a81b70a9e192c0e48671126e224c09895351c3a334a098c1c9026231220dbcd1718e633cc697831d081654d406082c1112e22d40ccc26f05a904c6a7e8c3c825704c4175812a823307241d88119183632e47588d4104b634b41d583ff0832355c32983a32b1a2c4c4758d150e62069c46988d924aa264445782f31ba6037c3db927b050a0cac04282b904de33c208cc3b1023253240e483b1036e0664220444d9e8e33ca222c32b158511060e483b1023206dc1b38d4305c23374578854f0853001420484210ce24b2449a8937132249646e98e0710321e3437686c50e4e25120dbcca51e8e320208cceb103920d9c2208119036d029e1ff80a6836f350c1ff842882330464680819987fe04961958ab082330b3c92a81b6822f066408c8117024a5c1a220cca5191e32ec1ff83230a9e292a214cd1715de350a1d8c3b107a2072468a84292c26355a214ccb919e20fde78b83ed913e22cc1efc31d07bb0b0446843b187620f4619780b4879710a441994e2877b0cfc6e743b1ac2607242e883cb07622f0c5f98c1d17ca5844a9a43b1816a0f2c18b83bd1a2e31cc67980e5010a58721c1c3b107050ef641d8423077251bc1de83d907ee1034a2583371122312470e8cf8879730b4640974f11cd0ef6210864b198e03940428e271b2e371c3db85510baa2a0467243378842088478b80e50582389c3db833687232574005429d99020c7464740ad8c82184ca67404b8c82510c221804b085a0a740569190850320e41404235863e26da0e4c235176207247988b6c846b07245b68b7d046a2e7c1c8841b07370c6c55e4235846a20ec5be81c916da09645c582c11156379418b80ed04de0ed45ca439184b22e2a1aac31f087d07261aa882f03910d56a8e81c8847b0c6c96c41c986aa2ec45be81c9173e108455e41c9839208f45c58b7d05820d545ca8b7d04de03b20e4cbb116fa5c340e44383881a0cfc6e781c886ab2ec411e8b8b05fe2df4184c98325ad08f65d8823d16fa0c244dc835486ef1edc3ce880a86db10941b1c83b2529014613d943300a10c265be830906ab0c945cf430996b60c5c5be8277077259fa13bc89113063824738423d976208f413b8b95173e0b844e782f7800a194c21083f9087e234c4c8882310421bb4a538a550f421e949dc42a9907e123213bc9b9046b08d45ad426787b65a7211ecbb12cce2e7c4db88d308560cfc1da944a846b4a645be41f387ae512a0e4c89f132a374c75481758f6e069c016400984ba5b22002c009000a07cc94c8aae81ef224449a898304690026798823d02ea00240e483bd01ee07cc1358a7e839308f40e44009847a002453b81c983e6544c53f4009800a08f41338a6503e605d434c800908ba1a4c22c86491b4a161449a89371232224c2dd85b9248a07248194267847a07ccb098a7f1aca277c00281750a9e13ba128c6d104cd08f60ba864d000a087c22e845b0816187c46582f71136263449b82358d5a08ca0ffc5d5012d07ce002840b000a05d40f9889b0466192c22e845b2ab224dc338821f11962634ad641fd8f6e025a0f9c00502ea087c22e845b0c96187a0cbc21d100e1c44b42810683230f045834175800a11dc94c8aa6822b0ff420d87d481ab15c4b5a40b58772499200dc79d15f9001e20b8390800b11dc0038a4d0036117422d8005163a02d453d822101aa2ca42ed8651142223344c194ad15be0eec19f84112cd5035623b800701aa04544178b32822b001c23b801b022a284406a80b514f620740ba883b15f5045623b8007000a2c7405a8a7b149a006c2ea9513166611144c194ad15be0f4412d89d881ab11dc00381151422035423b8007000a2c7405a8a7b0442006c2ea845d08b6194c22288c91306) (q (ReplayFast.packedGroup 6 0xcea899553006616ac0ab8bd90c9619c44a088dd046900cea8995532a6627dc6058bcf0cba107c9648d5d044219c435285d30e621ccc39a8935126e24ec06f80e901ce2d042af87bd24aa23f447c859d0a823a24601824b1bde120c28085d5119205643c885f7180a11a428e851f0992131c01986bd0a8d1f161d797668f8319343dfc6710f1f250446e876882af10643268671126a4954125894111ba24dc92c970701d2088456183ff102e5d9c17188cf0f1e0d3c0ab439b882e0e6a3dec5592b151db65b9876d171d1eae50292d70e5a186ca27479b940a2f7a3cac0ff1b350f4e12182990c96107c96486710e6224dc9f7889324b20f4c3ca429999c24a6463042438532192c33889371126090c3caca05186d0a6663082991a7d1e0e7098e1d19991db63258a048ed72f6c94c8bb88ed30c7c59846a997b6384c5dc4255940a2dda121c40b1c26581466d42398aca2b6a0e8c3ff048506d63218661036a03444cf41238cc2074411c80d1019e18d40918254847319840e881930d52048c31a80b6832710440c982388ec3031466040b7a4ba0f8c05b899e833717fc38a819b2c311d4e69982e91a351abe3f488010b991a9e35786a68ea32d2c2f48baa8e9f1cc4ac5473f855e45f239ec04925650ad640a964c854f0ad4153919e8e4f2acc803412184d2048410d471b8cbe20b238ccbcb1ba62fda389d1cb23c20a848d44451ac06114415095c688a3436c14990ee805701247814027804e00ac15082ad22e50a7e14f84511fb60a8c8d9402b8056467a387c1e71f011c2e99f8f811f2607c47cd4231913e49544499259126a08c20d0c7af03411c06a068d928def2fc42f18bee83c342647f981e1218d1bc6971967883b70a2c0ed939c8dd7131425c8fde8dd317dc06a46e598c25c2443446e1881626548c789988db7111c9468dcc8db313d402484fc8da30cfc3eb842b076a187c9fc837f1dbe4b8231cc63927f9066e2ab93e7033516de37885b68d930c8c70c46c781be0bca361c19f01d64242360c54f0ba51afe2a58671126e250446e85b88d73192c338894111ba0cac4db46b7ad46346a357c19f01d6152c842419b8aae123c32e819b02460414af946ad995617945e846ab8ae217dc4f546a796ae2e94b518b9081d703ac5ac8b4502d62e4a128c48f2bb6565412884fc8d4b193444e469b83b6074c017419d876a067234ccb4b0bca2eba34ac6951c5d1a5e311936a8d2b5254a834693883623aa228c451053d1a3e54886728d0b0004ae64677aa6222b453e92088cd71c3c389810685d305bc17446638bc619ca05bc625016d18c620d971286f327fc1bc461f839a00a2148c54f2e0d072e1fc82908383072c0e045c98cba0de4a9b85c8802b17dc2b880148beb26446e9925524865694b59878d0d8a003222ac6ed2d665694392879f08a917ce46d8903141517be1ff8a4a8bdb17fc23145838656106c32584050b0516f62a585bc8383070401745eb8c062902231c55706190f86aa583e12a9a071c082820908c653ea0cdc5570335174e326885b059d0836022820c8b9f04ec41345c7876a4e222cdc085075a07ea01ec8390cae156c3a5949312ce36343c482cb0d19006600c803d0b3616ee18b94848b730ffc81f8efe8b3700f40e4832b064e3372240c83b29b1115e3098480807b00f4a5b8018831f063c10a403d88ae0b8401e85b9164e166c65c94c9089a355a2dcc03d07fe07242cd85b906ce138c2c145b9a992115a2cdc25908ad05ee081862b02f6509222ac4550e711616417963488af161401e84570391161601e8019039220ac1ff811f1d620d9c2c1c54f25a5148664d87a7196500f600c803d0a420cbca4245558786598a2a3c29d0919148e12c8ca48a43350401e81c90a9e1484652864d140a3372290cd9f1a86282c49b925925ae3372276c69d0f6a583a22ed3012a69114615b9660807b006401e81c908a213b422e8d1518e233c427dd5fb291a0f7a22ed61308b913beb0895fa88bb153c2778a0b197631cc68b80c301ca1172277c935126e495444995fb18920b3c61644ed90760f0c6fd840f29b2520c1f0966b20de13b468a8d2d19e235443d3956c89db446c872854f22821df4156915288a320ec1e181c91bca036441d902d018a030c61e403d83923504680882b194a05e466e4019807a0724228801889d30cac226c65308320ffc52a94a7087e1ca439288d3132252f4a7786ed0f1a133201ec1c900320cac0e48019023200f404e844d04b20b847a3841b07fe10fc4698991153e3204a778dd314aa529c38b86ed0f1a1ca4266c73912be1332272c7a912da0c3a271c41b083232ea097c7c3125a0c3a01ec0190392046409795fb112e224c45a88d5007a20d42ad8747104a4d1c9f7868d00f61c04997849a807b00f47a38cc6807b0c8c1ef89b719e50016002803c806b001401a44df800a2672008c005002113460028852899f0014420400d800a0032266c005124d1236002892a88ef00149be446f800a1a6a187c00512510b560028942853b0014427412f823200640e48839053a4cbc279812f198e342468783290e5a03142a68469120a11ba097c32307fe3d1c7718c8119ca235446c80e5010e4964439812e853b156c1f882d4825f04bcad681288263021cad7411f8832105c64740198262006460381190392) (ReplayFast.packedGroup 6 0xccc1a381110a9615246b2883b047251b41f7446d802a0ccc1a381110a9615242369613107608e494c8b1518d1121e326841d049a092c33780df034e134a236c015068e04442a58549083e35941f74239891e17fc38a823900825c7a1f7c64b2532102496b872d1306496401b8991024620842f687b718520be435643478222153c2a58549002a0d1c5b98b791676584c5c0841f0d56066c5bd8b610bca0fba1a3c46d002a0d1cb098cca868f00542368d6518ee00541998d6508422c541a3446d822200546b2846d10760ccc2d3848b0a9632146208be919d2193435586db19dd11b600a8d65083e005441d83330b4e0d1e32580150222152c1a38441184231f436989950bd911062a5854902461b4c5db8c390bca1aac61d43478c9620ec199854b0cde03ec49b87310da6287c61c4111898e00540888347091611b428f8441199511b600a84c702220d1c505893724b24b5c32e8a0b126a20ec0ec848718ee097c29a9141198a32fc2ab846d1485121e2108486868f584c3b641d9876230ca088c4c7002a122c1a384ed03b217d435594fd022117d6a7e956483b3131c00a848b068e13b42e9864b083e282c6ae8935126e1edc4c888930bda17d417c81d929fa5d6a2fad5fb29fa30e42f48bb68b6715e481644ed89da1d44355869889db192c20f8671126a26442f68a052df90d1e00a85b3107607642fb914a83b3109c41d83b903b206746cd8347273a042c27692be8b6719cc49b9259112624d44c880151076122c2d985d30a8e192c20f905d0bda1edca7e8c7d2bf6308417c8c7f148611a463c83bf0b935db489545b3898e00542458673126e496449a857f083e121cbb7457fa5ae2e022bcc0c52ec1151e96b8c848a3f4b5c6654501891e01ca27ac5592cb5134e2ea965a890f0ee424344c988460ee4b4e83d92895131e00a883b1b71121e02b8483a57a01ca236c6f70bd217946834465990a384c61840739322495432e89871d52374c319807288ab2c945af80cd17010f762a7965e8013005c004435f87560d7a1b9c3730d090f3e32094f6879720e41ee4191905e0642035c6f300d50e5e2ff8396861b176c232426589a616ca12ac40d079508d6215826483ff102c6c5413387f60f3a06ac3fd13f1024620c8b1280ef102c8d740338cae363200ac0330a96024403b81ff046a0954186845501aa322c00a8133188903562fb846d01aa234c3b4446d8a960e6c63e44558bee152c4e68dbb0f6e24d449b82f901aa1b4c614430d8066024403b81ff046a09542a59513036a15242d5830d1916341c09185e524b203ec22a89cc861b152c18685e50736338a186c78f1b750956a89854b1a1a0e6c6744235aa26152c0da854917de2f4460982210c9a048c1ff810f0da614c4ad296b3177e143400a88c90afe30320ffc0770066153c2a580910f2a2e1c1cd8b7880ef00cc0488549091e17fc12a8077036a281c0ff82350c9a0c3423685e51a260e6c088430dade6361c7d442358bfe281c0da82350c9617b44cc899b120623742238769191908d611a8c9283ff17fc50381b50a9207fc326830d08db17b41b2899901be5bfa186c64d04422fdc60c83ff063e4b6452a94a7266a2354286857f119107fe0da8bcb17b2192c2f6831f28fa266a0dac41708361064649413387fe1b4c6b38eff113e07ac921409b87fa0c2a048c09b006602442a4854b1942544c69c812324b24b5c66c41238c9a265444f89371ba653bc75482f30cde1edc39881a701be07fa04dc0330122152c601854b0a9e2e6c07f809b18b2048c0da87528137152c94c8cd8812300cc2a785ff140e123cb0c80330a921c5427a873d0d3a1aeca0f830d090604cc03b85ff140e123cb0c871508da026c2f297771a7e024454b92bf026e4baa04dc5ff091e12742d5809a88db17fc5039533191232a4651841f088e4b142f641338a9201dc2ff848f181611b45e787152c32281c54b85c90db204cc3118579129911b62a78b40861b123c24e80330a9216ac23685ff090601dca9987152c32281c27a873d0d76026c2f28d3f19fe316c20f830d0da6265204dd12f2e62450c9b4848680ef197424785ff2d621f3c1cb8745271626c42bc95db04a201dc3a6866b0db200bc07a809a890700cc12ac549033717fc24787152c32281c12a819b09ea1b64499873d0dae5a9a236cbed177a544c2ff8c0b140e192c20f8c050dc217b21f7cdc701f6037c3a742558cc2123c2ff87150a7e0fbcb2d41579c263382019d5530b56544c019815708da0954649841b0c960ffc597867088db2fdc5e5841b0c964dc4b838671126a24dc92a925904960f4e03085f484ab1934338894111ba1f120abc0332a26554ca998a05198100ce0ab803304aa192c3df425582ae00cca8995530f8208d61cd8c8482af554ca899533006616ac3388935126e24ec92a88f9046a107c9648d5d0e621cd43db846d04421a942e98ea901be069c0d4825502ae1d149e8855f09063a2404b85010baa17dc46487530f221f0c4b988c308d2022c2644157aaa6544ca99846d0ba6095411a8671126a495475481a7083e4b2435282ef01be35743db8731006657d432e93d10932157c0ab859d1d12025c0d187f30d5e14241e98279120d11b6aa995132a66281463d4235aaa6544ca998a0519c1055e2af92bd237503a6236846b0a8d)))) (q (q (ReplayFast.packedGroup 6 0x24dc4498da2832b17440ca41a98a323dba0cac041035a177c325866f126e49640ca854f0da64b5c5a74195808206b432585df032a0db40d481ad07a2192c2ef819503b20fbc29a94fd18690766325950f03b10fbe32583078cde24d44c8841f104619bc49b9259080a0c1a1b6c64b0bbe0d6e33783f5126d065633789371126543c0ca8d83169d0c1e40b866d1272223c49d88af010a0c8418383ad10ea0d6c129c2ef057106b600a80188353005400c811101b220ec1f74145885a49740a2825281971d0c3c44041802a01040658331035255440d685df0cde24dc92c836d01fa16c457281458c42186431381cf04ba25340a2804504750db60d497030352044435e41ad835255446a18523035233740d483310cd210ac96b8a050e5a10244c185490a9600dc9518d3502360b2438a81010e961d5c32186bb27da16742a080f9043a40220d4c33106d9032e020801504ee5b6caa886850196177c088866f126e496435e40cb994a340457882210842337416092d70e5a10244c1898b118e49544c882ff116a3aa4179882110460b6c0d481ad01ce1bb43c980cb0f8624b4008427786662c52020c015008209dc133955118ba177c238c66f126e49641b9d2d7186d09de133827708e2299c49b88930f060ed419f83312542373a13bc47114ce24d449b925511265d445628156808300541b996db0082318462e8111184d01061b380410bbe19bc49b925904ee1abc088c42115d1010641d8333185a31cc2af81110baa17a42f28c6518d61c5450f80410e8608741dc880e86e70054b6d837289cb1ee43dd84e48d0b32a468282351a850dce1b3837304f2299c49b92590d0a08d428f437386e6299c49a893724aa2b14342c8931c2631ec199883b28ee1a121b9c3730ce219bc2ea847108460ccc41d936107720f64369899509921edc6e98821083e323a264c80d073e0e7438693aa86e724d449b88931c263374199883b0992320213cd29919e509de6268c31046b107457441db91a609dca6941d38fae10ac1118411076a08d419f95f50b8e076c471810703a6075cb1f8279005e0df4120c2c706e503e616383db0c86090435d80f9021915a61d78e6c86c70ed41d7911a84cf20ec197842504ce5452196ce2d17750ba62b488cc822b37040fd4015802a096408a4195969e38745ba4115822a0ba40ca8bcf06c62ce47a38bc8832b122c00a82e9022a2f64325832d16722f24197854f2a8a0db45da405f80be08720c1c19503061aea174c0152a220ba21e9c32907f62ac2174c1150b660d8c1748c0b16963d1c5f442e98b5610841e9854f05d22cea1e9c4210c9a19c496486a50f3624d449b925524b20f4c75445b387a20052263c32705b111162a78a0485d3152c2a784c683d703ac0cf9010822b0454a888014822b0d8c00a81eb022a16cc2a786f90062111c5b5411583d604541b18015126e496417489b925ae24dc92c85470a9e1ae463d42e9926e4964bb741eb822a0d8c00a864d05d219bc22386710a9e111436186a708324b5c396898303d639b2361c9b9002911160188b7a85d304541b18015126a24dc4a0925524b223744dc86c30a9e0ba496b844519c10ba63eb8ea9034e171c3e292d7199a0ba40188cda8d8715fc21086f31e15090e215930c822b0d8c00a8243022a16cc2a78e8e8d334a645b045b38ce619c42f2803105350fbe2d9902d169a03345b0411584860d8c06c8015126e045444986ad2ec620ec2d9424386c6005432682430cde111c338854f07de1a9c34c803116b11a9e00a80312eed0fbeb33883b00621b0a121c01506c60fbc326893524aa250446e893724b2224c4c886e50842374c75482430f6e069c2a4854f0b8e00c42f686a68dcb15fc3728f471385090e21082430de70ffc77f843f074e17de18b967e848700c412143ef865e599c41d85f707dd1b6e198865d0e96157ca6385078f121e1c28387110e5d1af696b8c7a8307060c07980f9005d1aee21583310c5e555c145810c822b544449b89411126496446e8465022a1abe96b8c208d5b31ec94c8c268d330ff434c8d671dfe22440f5c1eb14451a6692283fd1ace07c477f436386c60052220d50f18f5055e0ab8c6086c70cc4080874b0abe05340a586992a52010c050432d802a1094196836308811a6608087bc8bef24dcb9d85f68cd719ac67446859c3a384c63c466b82021d2c3de40f7881603da330ce1d1c26335a220c5f500290fbe41d848b0c9a198433786710bd20fbc018969487df152421083ef0881198649a893724b24b5c2648c408bef24d449b88931c3a132466b45f5865a109408085a78e96157caab80db8296053402180da80df178c03744ed976a2f34a2e8bd282f331040bc8b5e89a717fc4d844879c2603348c942dd88121cb470980cd1122225ca0188c7116a0b72236c3192d7108e62ff823887bb087c44c9534868f152c2a78b788337155c0cd42398fae11b2088c64b0cde132449a401584720d1c088854f0a96152400a83dd170e4b5cb099259171e048c0cd8b6287bb08e4088854f0a92005426996130afe0f744c1898d24aa240c243819b16e1134e11c83470222153c2a5841f098f192c94c840925ae1cb44c180371322175441084630f6e45b417c8b5688db0ee454042398222152c2a48015066611b426396131a1a20ec11c44c7802a) (q (ReplayFast.packedGroup 6 0x300a163c3db058e3d52152c03f07aa2cec195809d17d227a4170844d05490f5601f809d064a3d1c5a5841b15790f469238ae0854b09645e4423f8bf6526201fd45b0ace027401f8bdf18162f3c41c89ad177a384c448925505e6037c36d874b27de0a9201fd45b0ace027411f8be9179226b45db83fd10720f4432a85fb007e1fbc3118be31bde22444c18869248a5004ad683f487a32f94279945b179202745f483310ace2f8cb518bdd076a59fc4c18e7128021e741e8438fa55e4b043c5423f935a08fc20d83d4854b159c3a584590a8225f4317423f813a0a920c0c4111d16060412e823e86db03f41b6838f17da2f6c7a38b3c871f5b8ca66839b1676001c5db436d81fa159c1c7883907e21dac1c7856710720fc4997865b074a0db45ef8be317c22edc20b83ff2d4611a48a08bdd22561b4cbb688d52e210db61c7856710720fc4204872d05820e6c1b6438f90720e3c5ed929929ca2ee21c7c5951072159c1c78bdf17d22f241ff810f2d6656943ce865709e653945f18bb707a22f942fd803f0c4637bc4488869248a14641fac58724690f465f196a317ba0884329856b076a0f2cbb68be108d2447c28695ad119a2244434438f88121cb4160839b135a0db65de82dd8632121a07ec0fd07a203f41b68bd705ba2ffc12d8d6516910b761b68bd717ce2fd416080fd08021cb441d85d1178a087c16e8487083e0c5c1c78c1e86db2f9c5fa80fd06da2ffc12d8b4716910db6110841d05820b745e2883b08463ac42b18c1f07ee2d2207ec36d18120fd4a648c1f08362f9c192846517fe096c5a480fd2dba2f12232c32507f6532460f841b075209bc29b8439178a235407e88b32ba62d22223c8d308830ea477f43f597ae30245f383ef88320f56396832514a90e6619885a686db2fd4604839b17cd0c3e5ee969b17c50c1e2ae80ff02950b8e909923309763fd216acbe9054b4a645e34287850e03140618bb6850f2cdc0668b3a84f3054c26f424387525d9a120c31f249d064e0c9863482cf20bc0b3410d906e0cbc3a4810c841f0c942bd4195832a22420d5c41f20ba233c3dc87bb0175065e1d583f90871065648c926c82572244095889482fb21446df93ad155105a6205872d0582121a0b3c33f085e1f44ab88efb076a1f3439d8741032e185c2644145866651da0a0c3192c7104363ac894f13b503f607e8331028903c630c862701e205041cc810d07b2034412e820f0ae905963a587628257245410f817c822b1e9c75f411187363202074d2d71865038e20a95a680db2d647098b7a801f3ac40074041858e090a007c041001e0054071400f80da003c0208015022a044407486490bbe19bc49a893724aa4964875857f02ca151a074c1c919e603a40b2812b11b6240c74f84471aa5059607e85b10c322b94310862d039e0a94122412b89c61bd2088c1110c92177c33789371282496446e87690a3d04460888cf2822b0054020800f00da045432485df0cde24d449b894124aa496446e90eb02562e6401c8b80825704ac2a380fd028a0c5c598412badb6321411e8c92822b07246798d2f092e5b6c27141118736345a074d6db06cd01b6020801500da038e089854f0032038c6b9406d802a003c07486490bbe19bc49b925900da4b5c620406d801e005407486490bbe19bc49b88931c262e0402083fd0c92177c3378937112608cc05e924502d205940b1800f1c262aacb028e1d0cc2087c49a925521d6119492c86d32b4a20643ce87250e52144c28d89090ada01b466583af06620cfc1da837f07020f6ca1486b123ea1d9c8f7406d8c92177c337893724b256944a088dd120624d420b92d9087a07b40f1806c81d309e4639406d8f5225ac16a885d099e0f54242828705c601b2007c041001e282c071c94111ba0ebc751400f8082038c00740bb90960c3a007c0150392003c020801501d2192c05d88d511b64964481844725ae044205dc0e9083602ec2f286f502233a7c67540e9867e106c32583ff01d2044421583af066218c4185958d11a6236c2ea87311322240c6d086710f6e15241da81012a2a593c2a082c92b02075c4054111998e4a6462440e98c961da446a88db120619c4369839b1879003e0208015001e038e2ef80bb88362cd2007c41b001e334c3968568801f106c32583ab07f21a4cac688d311aa264492c8da10dda0fe4007881725ae1c9439487a1153e04ba020c0150082065400c85df2aa202ec5d1854f2a1e338205dc0e3022a104400a8041032a0064074854f044604442ef9551088210b419f83b50176238cb2a81d71dbe0dfc1be8241120d02ee2a785df141624dc49c888f127621cc48981ab083e417407d87b90f761ccca878e9f151602ec66d4115802a01040ca801901d255442a785df0256059c2a781110bbe11045058939111e02141d681148357153c3b087ab1981059e2ef8a0b127621cc2a78e81060e3302095d50f199903a600a8041032a0064aa885df1f6d038e00a8041032a00642ef95510cde24dc44980bf0a9e0ec4b9c40bf96ee384c5aa40bb8ad6153c2ef8085064204ac34780bb017e038c0d5816709a203a423787a30b1506ae2b5858d03ee06ac07441ad876a0ef20cac041032a17440d641d9865e4d820d6c015035a153c22a81d918e631043248a0483b3006423f8a66835b00545af81c914ce) (ReplayFast.packedGroup 6 0x105c79883231dc6236c4818171141630020b8c669033a04642a792d482a70c8c8ce414388321ad206ec225102210d406e8d5924960c149b6413d905e1d243c440fd8aca1f62054c5650ae5023e0a991750e0e45aca228ed681074cac16b403b81be0f32010d6db0106511c3b287710ef61df4010833106660c5c01d84fb04fa00fc14980a91bee023c95d93b5237614548da40a9945a4e14b13403ba40e47fc01d85150e2a1c449aa91f481070ccc14f808319aa0ea466f4083827a0ccc14f84fb007e023c04c8317066209f414982ad0286020c07e80a9193a34c49a1872d1442388439881711b2213b214fc13d22d60084198833301fa0c5c28783952db20ffc21d88d313220aec868413d80420cc4199813d09f600fc18b827d04da0ab41558ac7200e4af43ba82af0efe0aac1568fed200e09b47fa85730a6e127c25383d11ffa1fcc306900528420d5c7b882d319a909f629183a919aa147c67d413d80420cc419980fd062e143c1ca96d907fe10ec4698991057604f43bf829f288a461209ec021062e03f419883330a1e0e54b6c83ff0876234c4c882bb027a0a0c13e827b288a1a7414f8013057a00fc15f853701163f4c7ea84b51f9d0afe27f87e70bfe149215eca210fb2126c3b9853685775b64137854719ea374c6ef87b719da378c2c3879d007e1834405413d86623e9495e8113230a13d43ba8f77026a0aec81840a984de10041d48d03194e586c160872d044222c416b834f116a561a010c331066603f418b83a70042020c09e8137028602a4383877b0a1e0e54b6c83ff0876234c46c8991115e0af415f826f0a8e332467a94ef05de527c83a8519201d02a61d38331066603f418b850f072a5b641ff843b11a626440548c8319ea374c1dd87b70b0e00fa054c3330662008409b8143074e143c8b5826f00060ccc198826f21ae1f5c269853721ca2004a074021874e0cc419980fd062e00843bd94470a1e1c543f6856280430e9c198833301fa0c5c010838d288a143c05485650efe158e29b8395074e0eec01f808b24d2161a054c38b288a0e3495e8285074e143c1ca83bb015200fa1caccdf04de148a054c3a70a1e5b641ff843b11b222bc2c3826f0572022c29b84fd10021fec8ca91a52176158c8d14021872a0cc419980a905064cdc2af80208a47148c66f4021877600fc010880109fe14dc04581478ada15a2010c0210f02051c29b40a986660cc41d3850f072a03f418b80a90aea1fa41dd803f0afe143c3968587adb2320c6ef89fd078a33b461f82f919e1051e0a384f88aff1cb466f439586621d7c3bb8d91072a4af495f80790a810e563ba94e101510c161828394855f15fc15782ab055a400a157cfd7055e480a2bfd18323360adc7d5413b905e24bc09d88248aeb45bc137854719be101420c949e8adb15b437582e28adb12cc25f84c11fc512b67fa9737095a3fa22b4ce691fe5158e3c685b68a8f09bc641453799ce342c1cd8d368a4b04e41d040fd8a4a1dec79f871101fa2092292c55f1e7e1d1c417878089eb13d486b45239a06147e16080ec8a1f335467d81d11a3d141e641826f193913ee1d683af1a3d13d68c0852522fd13b609b8a7282b7056c98444cf81323a42101c09504050e662158398891b1c74108448786621d2c50940f381e6555a1ccc101073112161a2817f0ae90a26ab388428197157c0654171a37e400c95e8137051100461dd801082a74734a239174806b054c0b8803488ff194cb4c446f858208f4ab7875488cb291421e42ed885a571215dd0d70a32460a14ec08f043109ce2ac8dc4811b0eec0df821880230734ae04005863e0ff4329841b087e0a9446988d511b256fc9229255132222bc05e80c91d520934a778dd302a6018400287350e660bb4177829d0022217c45f8793091a212c13983a905760ae4384808c828f14ec0a344598c1a545c0c581bf0429007ea75801f2bbe58f4067802f811e00ba1fac1a72b950fb630084f484c7337c0668c5e84c3098413188c687a33f8c155918a865b102c2048bb6855320e4154430f9096004216ec83907e10aa62fd94b2850f56b428794a483d71a244a480ff163e4fbca0993e4834b1cb496b8ea7131503f60d2813a807f00fc07e83d103d60aa418780d9065e20fc143832d176e2cec16e83ed2bf50efe32d8350865b20fc0f5832f05520c3c06c966707a20cb4709889124aa096427983bf0d8e13b2196c287166e156c3a5878729c20cb21e8c1eb2cce0aa404e84f307a10fb6448925505e6037c1dfc6570ab61d2c2838542861f07ac15485f483d71164a3a80d9050e0fd41df82dd03d62ee45e5872d0cb614d4a01835117d61e9c5f842dd976e2f2432d853506a2067c18741eb83d64cbc0518f610e5a0b740448bbe83d72ce432d853506a207aa1dfc28707da2f6c3548bb9167a1cb444b940312021e742798bf128ba4bdc5f58bef077e0f2a1f6c65307da2edc2778b3a87db0fb459b872d05b9116619983d58772465a16ec40705820f5416e43ed87da2e9a16ec2c1166e101c16e43f5ac262fa45fb8b4b09f62f1a1eac31d090d0f465f48c01178e517460c42e98ca608841748dee86db1e9c2c742a58836224444982ff2b0900fe07e836d054a00fc5a08bdf07a21cb43208839018a13cc22c8c0518064bdc4388ae087a32ef49978e1307a2))) (q (ReplayFast.packedGroup 6 0x14cc2918349021e10ac19f83b5289605d449a83908a670d24087801503560d9c007866f126a24dc4c8925909be10847d48dd3034e1edc2e3452581f635846e388a31f51148e5e985d717a910d660c8c0b183a10d45f443d1981628545e3841907a1143e6188b712a6a321226fd2d717910ade8e38fc3056e4762227c801089d0e36007838c8723003ca658bc125322f8a1c6ca0517d105d6007801502ea2f0a17fc4ab24550af647181d6854f0af415395ee857b47a439f8fcc854b1b3c9bb424183c61c3a0d9c047285906ae1a48259021f58540874179926a24dc92a944b1126092c7658a15178e06cc0d884de821f0bfc007801f01560af40d5839102f23a7c2ee85d507fe1924120810f054a0e245f08bb70e2a56fcad692628713105c18d823d071254ea120ca1517d20e345e341ab872205e42ea85d70bba06ac606810f076a1c54ad2879d10161edc12042bd81560bfc20b800f003e192408c839117b2143c5e98e9f057a2ed2287c5d7063e15ea17fc0ab001e04645e7841d13ee007c32485ab0cd20bfc2ea85d70bba046c601871502ce302c0a88e9f0f6e2ef4410934f1c4e102c1fad62504f10bfe20e86490cd219bc6e38eb7126a037c5a0855f076a059c60589ab00ae1cc4b134179863e45120bac00f25322f9200fc01f02ea2d1c00c4175803e05d4479801482eb046405582ff0a1e584c20e864d0d8205e45a78b8102ea03da0bcd613083a19340bc830902eb49544c8824b02ea374a0bcd29902f10bfe00a88f32c26143c17f83f525320ec45b0450f82e20052239d25902450bfe5a694fd1841044604a802e803f02ac08c82ff003211cc088801f0c9a105c1cd82bd1879007e28783c1082e2b5c1ff8eb119e6043c29895a50baa1e7400f450f801e13ee1cd8be4871b0ff43268417047a076c46a807724aa224c1c6924289eb0f040064473837e0f04239800d003113b61cd8c2087eb321494c8c3085d3197414c8123112649641b9840b046639c407b851305d10bfe5108014855f1074326866f055e24d417f90ec87a3102c3268dc71f5219bc94682788463102c11843bd85fe15ea1cbcc7f0bc631f21cad05925b10bbe367880a84a3260c4c6925510b2092c1fa8dca8413180c1cb85590c6609420dfc00f180d02ae00580ab19ee32fc10481bf11e62e0a0dfc11900160f8c64340ab801632fc005811907de321a005c2090232002c05588f302e206fc32682ef072a10cc5c48cc51a262aec21494970aa21e749998d06872b05c40df82ef11e60e545b983b119950e560b881bf05de1934479883b081a0f041de8421072a1b8441085d50bc61edc54088092c5a2e1a1dec171037e0bbc32688f3171e5514a4b85510f3a4ccc68642ef8c9a05c44798b51088a30ca0dfc8f318ee0bbc5b18c232a8a525c2a8879d2666322a0b8c40d0782062424096c1246102ae12a800b841210cc1e8820907660ef420c864d078205c4510800b198a344c687833f001a311c0ed92551322512c9218dd307ae16d40d692f0801b0cfc208818929d606fc246400b822610641ff864d044200346638ccb0bae15acb7993351f5200dc4e680fb1212018438b87bb015621b4005400d8c9a08241e081df086a345c00685d50bc6342404c87152bbe31243708dd30f6e034c406443587fe175c192933482e308241d983d1077a10641ff83c102e2288400c85d72dca4cd20b8ccc51a262e241948170801b10641ff864d0cde5bcc7d48037139a03ec49b80610e564964006879f2b490ef668283bd2dce33045108d010bae1cb401b43e38c9a11121e8c11904120ecc6448c77192606d41e8843319190f4632583ff0232082451089a7191d0f361e0882f067e2aa43e8842f034e13242ea8fa8877b10cc67f43b3905e05f201ac4190c9a24d449b9255112600d2128c09904a100d6921824d248a00d4adf43958c9a19bc1de8936871b09e412642ef8c96584c649427980c209e493540d7abca02bc06b42098412585408c800f17da2f2c32682ef17720e441c6801517e603dc92a8991248616d438c43918cd2059a177c119001e2fb4177838d87fe2f2c326841913de19a433796f3266a24d449b899124b25accad286c502ce2fdc38c80fb0f1a1bb438b847707210bbe00a8e9f05dd059e41793ff02cd0466b6d882b071a04641ca800f2c262fe21cac119071a0e541dc8119071a0e5441d8de5076501e603c95488767003c59f8c0107622eea1cac00f17f10e3641596db023214d400796e286af4a6459d43058a9e551212ec64b06b506ae2ef85d71831055620f82c1080e087c6d280fb006e24d449b89410e661cac46388930a7206ac0aa926a8413003c5f5400981fe19946b7894907ae06f40e1825d001202dc10442039ade0f8c4a48d772956080a05dc15501750bbe17785df0bca343a177cbf10bae2fca169c42d067e0eccae242bf87f60c6cb1c42bd863e0aee1fe8a3514aa14649694119adb60462157cd8125a20fec5a7429f8836292213ec54f0bdd05c632594a714aa26dc2f7879d0d8a234c2a889911046368438b87b70dda1e3439c930312ba2ae423b41538f965a1208cc82b001e3cc408c8b3d17ee282c4a088dd2dd226da08cc171167e04644a088dd02a64b6208cc669033a04641da8f31169636eca6585d50a662d1438a87b310161edc0a9924e82e3) (q (ReplayFast.packedGroup 6 0x1dc00f802f0bae034c06385ab00163a7c11981ab07462dea017c0d3069205440638189082201dc005841d0782007c3248eb71f5219bc0d3893502fa53ac24680cf01a208441a0802e82fb2e041de8b7681a705440b880c7869201dc005841d02a20f0400f817d018e034c0d685dd0bae06c42198c5b18c60c6c0ddd4a70f3a16120d8c34900ee007c2eb85dd001605441e08649081610cc20e81df0af650043ce81bb0b0a34ca0d6c0c701cf0d2403b800b083a14b47d440d382a258dc063c17d069201dc005801f02a2077c0d6829d018e175c069839b02a210cc62d40d3869201dc00f85d70bba002c20e864902a2077c205857b28021e740dd815108660f0469996350132034a063c6490cde24dc4a0925911ba08f41b986490cde24dc92c8893126a10747d481b11b8e039c160840b10d209e406394010f3e0c3a14ec1ad02fa0d2403b800b02a2007c14e84330bae107432482af29a2117418e92552d6e316a157cbaf07122e7214eceb7055e2d540aa8ba2837708f4939857e835b05f41a48151078201dc00f800b081a0cfc2118aad035a175c47981bb18de2d642048336837710340a8833f155a11741c18bae835b108c19f840d0692002c20e81510782007c3248eb71f5219bc0d38935126e00b46ce944b037606b45af41bba8821f9c14e85f082fb0d2403b800b083a054400f86490b5606ec55481a71f52092c92a88d302fa169c1ff835482fb20cc0be41bb869201dc005841d02a20f0400f86490b56161c2c785dd0bae16c41ff84330baa077c1198ce30b0230ec54c8563037516c61a48077003e163c2c381510b56169e21981aa8b1f161c1a48077001610740a883c1003e1924337858f07fe0c7c968458f926e24d419f8c3719c207ce0f981ac8b0f0cfc1a48151078201dc00f85ab081a2ab42c38da5299608cc1c18c3a8b0f108c206833f126a24dca2581ad188116060d58b7b022e30ea13cc40b04f10afe11e956f057d117622e94d0866f0c7419b457b9306263492a88590af515fe20c864d03b609e4511457b849609e692a8221049a098413c407782a210cc03b4575986e57ec5bb4211843608442ea97648ae720bca81407780ee0a9c0a843f58c9a19c42a48365068d0a9e0c4841104460cfc21582bd15f908ce67785d719e506ae66d85d719b904265af8c7307da31a203bc25902120a9c03b8c7f18422d84a648c850356175c1fa83968357192c610840b0cde00dc49b889324b249ac11981ab0b02144caac4077854e04240a8864d299201dc5a78c3b18820cc41e0835b1b7619c4a6585e30a9230f461c83d181320f421add67f126901dea64864d054e0424170834902a2077c2058573083200d42ea835b00ee2a6467781bb0f6e0f040eb8ce30bba0cb4675407786b60d240a881df05c2042415394c90ae600d432686e1046201dc2eb85e324865d9c0d383a70aea374c3db93888aeb19ac679435b869205440ef82e102120a9ca648573006a2dec2eb835a8ae719340a8857324fa338466d86e10462374c75487b7034e00a22b9d66716ed15a66e985638f6e075a2acc40b11264964ade926a806b1064205864d044219bcb798fa9126e224c29c803504f10a9e084825902a20a9c2ac9299169a49f461394c9041f083c6184559854e19342a3c9f50cdd14de3a4882f0f0d14ce326866f0a475cec49b430f8c9a19bc49b893504423ea46e38539118e018418742a7821209640a882a7253230ac5a684e38bae178c6168251185110d619289b687eb0544198927d01320fd41b38cbb194a138c37088230e62034c50f43f584a205421e8c48f2b350d6e19681c8854f054494c835b054e318c2ee832d18d50a9e084929906b62d6419881510baa026438a856509fe50a406982a686b74a6408485d70bc60fbcb33815116aa0a8e62e8c5904a31c5404c848f0151075e04c930304a252fa0ddd34f1c4e0fd46e941098212075c0dd9667054630dc1ff832b26690a8e326835a83af1754084811302a206ec1518c3b0bae178c61e8c390b96123c0eb96188547044c08b82a32a2200642eb94db19b50a8e08b864d0226599c66d8ce10bae178c3708421003217b466c41bb87c6042608981bb2cce04220ddd667022606ec12c94c905463d1c61342a38226054415185d700320cb63eb861e8547328c14f8cb6821309640dd85d502a20f0463f8c21072e31ec2eb840b00320424642864b083601dc9e2843e821357d43e7810925d106ee12c81bb1842599c61383290af6532461841bbacce054415180c12a8e192400c86030ddd042608481ba8547096463d93c50af609a6a648c8484532d5420c86f483af09a406c8dd8835750047038c2082f305e43938fda82f305e4b37918482f30aac559919e808308a40204175a35a3f2c15191e682a30d2408794c903ae003c74f82d503ae3a7c0ba83d10bba17540d5800f072208841da833f0692043c215801506ce15f4210944b02f2260c338832d1032549c38a81510f6e4d3c6e985af1332143446543d18356003c0eb8e9f07220d2408796670afa14cc1e8439197924a645da41d78692043ca64800f002a06ac1a4810f2cce075c21a8bd883af0d240879667002a06ac1b3800f0cd214cc08d85230722088c208842b067e0ed4471944b03ae234c49a9633054a26dc33883171d350e460d5800f002a) (ReplayFast.packedGroup 6 0x39e2af874727de1674306882f02761c44aaf8780803b007407380990abe002c38a80fd2b360a0c2488493257e36b2084c4ed1845039e00e80e7021205240bd8af507fa088408981df02fa152c549800482f70ff457a817b0c9a1afc674417b8016333c0bf8cd6829302ac32692990d7e330a084c14902f604240bd83f9188230e40bfc54b02fb5c1c8db82eb26e105ee0058c51186a152c1fd831b236d05263268c451866152c50240e7803a20ac0da80e707fa05ec57a8c8518fa192c2a5814882f7324c63b8c8b0c96152c0bd40e7985230846118c310a96039cafc417b8a4619c200ec33104e60cc42af84870e96036c2a0801d0a121c145a141499056416496941218752029e1fe80910b6a0a2201ac035014e316c94c8cda8153002c2ee8d330e2a026407e80a905064af41dd8fa4814f00d400581490242226c4c796a3014d05260a485d70bc600d41514149806a0524326866f126e224c0a0803502921934337893724b2224c005812106e50526415800b02f9050662d813d9c26336a090ce1302f503a692a89910137136475440358242044c0ef8141044203a40bf8035013604f454c8191000a331209ec173075228ca04dd6a31d6233ba01ac3fd0832002c668803519ae026c05585310bc6175c2af8ccf07a2334a04dc00b19a200d466b83fd08320cc404d85e3199e02640a483a70016335c32686e10ad1026e20c864d013619bc1d3835a806b106432681df006a02ac2af87470a8208c415d824d062e0bac1738f37105e544c4be91c4806b044c0058035027a178c2b28cce827b0cc43ac82c9027906461fe833108320eec1d48464827b1d2409e882f0a6e1b342e7417fa53203a20aacaf5015503a60748c3b02aa178c2eb8c3904a230f20aac00b02aa30d2074c19101d206ac0dc8c6f037631ac0bf864d0ce215242a5836518c506ee00585dd0776318c04c85650e2a566c07e8283075246ac33c8331257906e60dc8c6b0cbe15cc1cd8c46837317744178c630e2a21f20d5c64d02fe19ba074c19101d204261fd831b236e09bc18d82bf0a3211ba074c19101d2495408440e9832203a4084c8d3007103a692181a70c9a1064126819107f6044c0ef81b901d2532c2de8c490356544c08440e9926e496407441b9a486069c3268419049a06441fd811303be05fc33794cb0bc606aca6481088357264403082211046208437681ab118e06e419d937e83570b0c1628a388323106432681ab034e092c92a81908357002c629864d035606ea107c23d015506ee2de94cb18a20fb462a41ab926e49640d541b98442231c19c81b88323234c37a417f928205c646e8038828320ac0a08191030d05064158c2b09c620ac615800b02e205fc33994cb0a9630b461487470f790486415800b0baa05040dd81210c9a19bc49b8893036104862ea8c950242224c49b86031b4a32920ddc1410baa20ac613864d08e106c67098cdb02f759cc666414182f606c420c864d0baa05020d8c5d50c9a19bc49b92590832044c0ef81ab1b0200d40d6c31f015500d617080348357002c96b8c3482f720ac0c3817b03235a8c94c8c7e82f720ac2ea800b185605fc33994cb0a9605ea0c3c00b18f24a64612417f926e4964180417d984e3254b518ca282f730b43008c2882e320ac1078c2082ab1064326814187f20ea41854121984e59cc651411d8c1a062c32193490b421ebc9aa410b8a9e2e02082c60b038a0eecaa78485020a042c090410380162e0466b80d385f619c2068c6b3170d031e081817f0429006e17a83bb0035005e00b81870426047204ad261038a0eec04a8621030e5a3411d40a7a5ae333204ad261038a05ea03bc019005f36dca65401b885a006a00fc26f0281006e0e282192b8a02541a286468017006c1a48151078201dc00f8119001600bc06380a701a217542ee85d701a632ac6d8815481a7034c0c8815082ab328c57a8c2a81a30d2403b802f01a2007a073c9371282224c46e823d2ea1034e063802f00360d240a883c100ee007c08c800b01a210cc2eb8ca30636034a068c6490a8d029e063802f00360d240a883c100ee007c324811900165c2c05385470bba175c0c88ca31956105c0dd40a7869201dc08c801b018e5c2c01781510782007c324800b01a210440c480a70cde532c21980d38bba17546518cb71956105c92794a70e2a0dda068c34900ee046400d80c7005e007c005815101a2175c2198ca316d6493461540d18c9219bc49b894111262374287823d02aa309a063c40d2b420542017c01b069201dc00f8119001605440178c7b018e10cc63f40c7a996250446e8394805f00bc4798150805f006c1a48077003e192408c800b02a200bc63d970b082e031c64283ff25a2175c0c88c7e818f0d2403b801b023200bc63d970b04fa2d82017c01b069201dc08c8b61005e0954642402f80360d240a88077003e0464219817118fe30842eb825c8037006c03b8349001610741e68150803700bc069834902a2031c0c4841100ee007c00580d1086613d42eb864902a20abca68801b113d0346017834902a2031c0c4841100ee007c324866f014f24dc00dd2590036381a017c0d3018e0d240a883c100ee007c01785d50bba175c0538d892bbe026467140a7869201dc00f85d702a216ac00584330356029c5bd402f81ce031c0a884f50692))))) (q (q (q (ReplayFast.packedGroup 6 0x13e22f8c28803b015c00e882b001601bc63d8ccd0c9a013c5bb854f0d8219c46608935126e496420294ad102e336c3ce818b0c1a4d24bbe95070c5633742b983bb08563384a258421130e03a42928393260625f2027c057105601bc63d864d0016333400e809b009e336ca56898d24b2240c33881710a9233640d5812319c1026e02b806f0016333400e8cdd005e039c66d406f80ae20ac05492d71306264403786030136152c2a78b6717361934067409b940a1eac32680c516cd01be96b898d1206260c4c89255003201bc222866f16ce026c7588ba2819f544c5d1842108c502a602b801d105602a402780cf19461934502854b04a234ca067c01d0152013c02b882b00164b5c396898b131a240448180cf04a23284a89855f01c634e2054c01d00ae20ac03780fd25ae260c4c689030cde039c02b882b1a76328c07480a9299234fa07ec82b00ae01bc00592d7140a26342a589032996347469a87a701321c5407e828304de151499e406f8c92193465240698c9a174c214405780de01a43268057024a00640be867101de0d1a092c05700d201bc1ff81250c9a05f4a6586710cde153c5bd826b021603a4223417d87fe01a402b806f02fa049600583ff024a2dd2037c06f04a201bc0d6c603039a1f5c58189a52a7a567ca638a2082fb250446e844080df0ffc034864d003a015c0d6806f013218541dd8a75043101be00e805700d206b4326817d19ca152c03780e719d505f600e805700d206b407383ff0c9a10640d8854b0bba0c2c1d38eb107fe19343388935236e0c5c0178cef02fa59fc66241b1805e338a0d6c00b19a6002c1ff864d0226039c66880fb1d62335a034c057105606b4034864b0c923214a89801880d3015c41581ad16c2153c0058c7907f219c44a088dd0d9231dc13493c500d106b600e882b00ae06b464082511056002c63c801d18fa05241cb854b18fe36dc33941ad9056002c63c802f01ce31fa0d5c65f0c06123cb58820883231cc40fe405787de015a0bfd2d72cfe260a0b8c54b0cc5015e005882b00ae05c409692d682e34b5c1cd898f01562374a888435193d055624492d68293062c2b8811d2719033e2a584690b7a186c28e40358c9600d2027c18b0bf238bc9c6804f019e1a540e083868277123c1bc40579d62015a096c171131d015e7a3805707de20ac5b8841b0e5a4f1452a405780ae039c00e405787de015a08bc17b25ad042620c83fb047a042429840fb88320884a65856b0bae24d446685312de603ec4e68fa90a06141403086ed1471042607488d280af20ac1b3800b13ea19c42a48057196632ec29085bd07364ca46568c8f062e02649bc4057a996152c192805681cf0eec22c40e39a66346c23994ac817f026c091801880db1c549f64057995632dc92793290f6e1e7421840398f4e4ca201ac41b0615007601a803900ae00740738574803b007406f80350072015c415813b00da1934448925501c60932036c06d017e0ec40ab406d8c9a2244449806c81cf54d405f406da4aa24dc17986710a9e2e8a02bc057003a037c01a8039020201b413580e680af007406f803500720404036829900ae0bcc35286d3113d039e326800b0362224492a824d082a569c02b406d806a052202bc421083a341201cc035105630dc613864d007211145aa4039905600d4613801d01be00e4326882f06e6260c92a9523082a093201cc0351056309c326801d01be318421086a505e6371c0bf854b114a316c62c89990bae17b462e403580da00d401c864d003a037c20c824d24aa234c7bf811700ae002c1d48b74807320ac02b8035003a037c005803918f22d8406188630a9e225c43993c5025900e6415803500ae007400580e71126235406f803881cf54d4bb1403980722d94194854f1295015e01a801d00ae193406f8419049a227c92a88d307fa04042dc841924aa234c0d6843e80af00d400e810100da20ac02b80e72d4609ac63f40e7905632144158c770c96105cb7a82ba80db4a6401a40578016055463c4035803a037c415803500da193420c824d24aa234c02b8291169d01b606c806d169900d600e80df01ce193420c824d24aa234c08082430069039e415801d0202042202bc6e7045100d6005820f18690076415800b003a00d402b80e718f62ddc666864d01a7153c06940e7a532015e01a882b003a2d5461b83e3184d00d6415801d0016015c1fe8035022e15e4adf889311aa24dc36480e718f231dc2a782fd0ce2064464240e7822e20ac2bc80d9205a002c41780e683231924090d5110031039e08b8881053e0ea464f4035803a064401a8eb1170100d602b801d01ce1934005819116ea00d433785d507ea04840e44191a532015a073c0571056007434c4057803a20ac02b80d900da002c1e98c3507f20492036cc210af2153c194902d203a1dfc8114057803a2d3c02b94c907362d4202bc01d169e20ac5a68b5f07760c241cd8acb0bee2d4201ac117126a24dc4a092551126237492192452ce63dfc0d3816300da0e9cb49401d806a039c01a801d105605240bf82990abe54cc30682e90c1a10842af882b2a660eec07b899100ae374ca7787b70e62075c6bf417f8292157c630882b2a6618340bf82e918b905fe61b800b189e10041b9817b8e5a260c0748036829320ac356413ba53231ea00ec035003a) (q (ReplayFast.packedGroup 6 0xd4c06a40ab91ba040a017c5d1006e007401780e90c96046405594fd17bd00be0be8037006a103c213801d04fe00ba0bec035003a2d0400e803507362cea07ccdf10b6503a600780e88157153c05540d39d62013c00a8bc7169605f406940e9803a3ac40278015169605f4067c54f071902ae20b81ca806f00d401b80ab003a003c5e540ab806e02ac00794fd032102ae01b801d0355029e75880cf1899015e0539112806f015c00e80e9036200dc055864d1d622fdc2ef81af0cde24e4447859a81d300740078b3c806f10840558a0b080a19341108935126e2644074826124b2208c4108037102e1eec3dc87170f4a133202bc1b10d820074005818d003a003c0dc80f9167500be00a8019001e015c5a2802f167d06ee00780ab05fa2ee20dcc00f1d622fdc3608b4a836f0fe4364418d831a2cfa0d8c015003106ae0078b38832300745e44015803a00520c6c23516c9061e0a88b3e82fb19243258c1c82f700c400c4017aa9a0f840e38016807700ecaa741798b8222520bbc2c107b904b6201834904da0a0ca0d812c82e34cdca26823a82cf100413783ad06c104b61ae91ce824b037c0c8411d8e96121c0808d7e822f15ac1b6410da47e14f410e977c82130474a8b40fd8662157c24381010e961504139897c81f7037c0864035809e584c01a40f9880a045a027c03506662c54007801d05aa00d419981250c9a003c00e842326c20ee41ec944b13064b5c07b8bb6806b3ac400e800f006a302c00e800f024a0fbc5f44035803a003c0a8803517f203f40848124806b0074007804f02a2049400a833101f22ff41ff803506122f7207cc01d001e013c1708125002a03e450682f7064a2f9207cc04f025a049432683f9003a003c08980fb0662005407c8309006b03a4b3f83a7006903e6215951505921d2c080855f0b3a121c14583310eae15049f78be32b02087435d80f920124fb2096c399009f0074007804f17ee302c1cd8be8809f0074007812502a2013c07e8bf9021310145ef817b2dc1013e00e8015001e04b427d8125025a0074007815102122f74092804f025b00740078125002a02ac5f983f9022e2f6a027c405009e03a44698102824b04b413b8124825b0074b6d800f02a22f345e78bc9025a137a092d6db003a003c1c8412387fa087c091810b1122260cb3d924482470d341a792c2821f100c49b8ed31281042e20f82e482070fe418f94ba81fb00540df40bf8b2a059a04dc5d50ad9024e17a82d280df193423f4069815633ea02bc349021d003e0ef800e809f105c298402783a61b4200ec027009e00744158dfb0136015c326806901ee49544c8809301fa263492c89030ce219bc2a49613017e01ba07eca632801033e2a795432bf5024e0348027003a20ac0278dfb0136015c32683470ce224dc44992592bf650045bc879d0c1a0f0c41d844a80d3009c00e882b009e37ec04d80570c9a002c61a8b4f080a153c338893724b2205c3ce860d078620ec999844b1871015eb09800b18f2308464282fd16c1009e0278057004e00746fd83c300d223cc999869f0f3a1edc7038983131a264442c8dd3031a09ac22a4069804e0f8c04d801d0786013c02b80271bf64ccc34f879d0f6e381c4c189911ba609ac5af4057a532015c00e804f0016183441d8dfb18a20144b5e4057804e193400e804f078620ec306844b0f3a381c4c689030679009e00e804f00ae01a4005860b00a20f0c41d87150d3e09bc0138179230a467c381809305664afc197917c80d300740278dfb1056061a02bc0572c26007202bc01d290a002c027860d00a200746fd882b10760f0c04d8057062e0cbc0348c2916d232c464580c104de51b416088c1230901a600e804f0136183441d83c308961e74034898d1c0d01a600e804f1bf620ac42c890300d20cf202bcc25193e325c02b8b6480d3192c28740578aa2192caa2404f803a013c02b961319de01a42e88c3a80d3015c027800b19a2026c17e8b7a80af013c034809b003a174400e80cf00ae178c2eb80190916040cb5180fd1871040eb518c4080af015c067c64d003a002c5ba8c3504620b3c05584250aaa0cbc1ed80cf0cde19c4a6585590a92334cb09812300dd033e49a92a32992335a037cc410216040a034c04f003a20ec0db882b001631e4b518c20809f00742e880cf01360074415800b024a013c326830500d2584c6374069881228ec41d83c300d21544631806f2c69013e64c8c2b2a6a525c449879d2c2624dc999829b0ce215440274125a5322d62037c69f0f3a1edc03740e3865e2552067c01d107605dc071801d2666185441d800b07861c5438086dd0daa026c41581250032122c06c80cf018a5122067c40926661e7440b898d10b2260c4c883c30d3e1edc06781711ba659cc5af4171a8ba2d32092c5d7240248ec156919881fb52b42808982819f033c2eb82390391033e0678b5281c7007407e882b01c6178c2eb85d5003a0f0c04d800b1076006424584f7024a13840b889bd24aa26447548dd3034e1edc404880d0e221ed43cb93ce82e3002c1d88c50824b2e44b518b5681c7007407180fd88461202071c01d1076026c07180190c06452a071d4cb126e224c70994cb126e496404d882b00160c0401783e316a5033e2998b64815351348b5821a813723cc00e406f86b2205a02bc64d10a9) (ReplayFast.packedGroup 6 0x5b640028c9d01fa32441d481d119050016005802100de025c00283a707fa087c2be8f7f0122058416f80d511a6235405e80c90a261e743d0925504c2233444992591d8e05646e5892100c213441a980370b5e15ba002c0a70016087c0ef811300ae2c9c07e80051a29029e00580fd0752346418f90f680af183402b40978016087c0ef81131a622b7407e800500d101ce306801b0016540463a841b18e2193c62b83f90c1a0084b618c2f077603f42af8c4b07520c7c081949f23964724469850d00e5015e1d4864f00ad01ce4c888cd0b5a374a00bc00b00be00ac00c8603002e2dbc5cb8b7f0832544c5d986530cba4b5c4c189891322245423194bd175205243db8bad0f4e11a41dd81cd127e17340b18d6c80bf00ac00c822300e6190c02f950680e7002c039802b0032180c04b80ab002e329a04bc0730056006430180ab2a26002c3018cdf1a3e34f46a280c50e5a0fdc23e8d031306262c3a5925512023aa417992f7034e037c09d8d3680e701cc01580190c0602aa039c02b0032180c00b95130056006403985710d560422039c02b0032002cb6c860301ee029c039809711a6235492a925901d2038c1798329005e0eecb3f877f1535038e00580e280bf0ad402f40f780163d1c64140a780160ffc011843d0d92335466483a7014d01ce32e88d311aa49544c8925901d201cc6e994ef05e637bc2e28124812f544c32e83ff0e1a1c44195843f11a6235492a899124b203a40398dd329de0bcc6f785c50f6e1cc406f802f0aee025c37181070ede4b9a074c00b1a6252b46aa40e399aa52b467640d7801633546ef8cec8137051c04d80d705c612dc90c40d789865d72069c00b19be09bc68f40ad815a03460059600819f002c28340c78016337c1938ba0815b002c5d08b7f06362e32055c65509d500be00580e5157e113468c402b80560a9c017402b88ae00aa04ac7cb14ad01de30889e08057002c015802f172e002c04a94c901c632746988d1f0073002c56e82e109d100ae01780e3001600bc04a8039005602ac64183a900ed02aea648f4700160b8455184e919e9029e7a3800b19ea33b43d394ad014e260a015c00b005e0eec04a8b6f0ca253245d98b7f25ae260c4c894bd0f6e5b34202872d1c421cc42d5802b0f3a1e9c9818bad1752062c306844b10164d24386877912ee18ac086402b801600bca648bb3012a2dbc3288b7f25ae260c4c894bd0f721eec3db898b116a10143968e210e6208841dd842b05c200ac321818b0c1a545c163821b01724d64188831705b100ae00592d7131224544c1872d13ae2eb42b588cd0a061ce44ae896508ee242c13a846b02aa164436585d50bb2058c383880b04362ea42a9802b0aae0ea48f740a78bee4ca203bc3290e5a031409992d68073002c66f8ba10d46031439688b5098d00be22b800b005e00e40348b8d009f002c12d40398ba220ac005802f007210440c48afd0f3a013c12d800b16de2e841e48bb2809f10441dd833f0446082c06b94ea8073002c5cb8c9d1a3e0c8c58594d0806b1904140402f90565334005802f19222dbca7e8c82805f00d4027800b007200d40178b8d04d634640058abf086e58042264039806a00bc01c804f90724cbc1e7862b021100e6328840515de002ca8b8b7f0172069201ac405005e00d401c8015015a1064110832b087e234c46a826124b252b42268d128073002c0178035086e00e468887a71d623464b009328807300bc01a8651080a2bba01ac457001600bc5d68b8d295a02ac4c7402fa99a17440058ba11a06337c18e82c1005e545c69e87a72c5100be1dd800b0172340c66f82c117420c74653841d01ca0884202931b0e5a58a4a1c87a7069e0d4c69e818b20a900763d3801d121e233448a89830b22145423e401d8f4e1434285818508f900563288aee801f1834017400b801600d4007801507620074027400f803a00e4758800f1801005600e8014809f00e40078186802b00e400a800f177500e601a8039003a013c17e801d0072013c0078356809f003c325801502162cda01cc01d007100be1dd802e8073005400780d2806f183409690d8805f07140c780c6802b003c00e8151002a00dc325802f0a9e28145ee4015806e00bc2c1802f0a9e00dc3258671126e496400e801513725b8201bceb1003a00dc5ec8259002900de3268eb1003a033c017c035005e103c0ec8014805f00747588b4b1682106c0c38b3b0752125200ac00f005e00dc01c801510562fca01cc039005e013c03b801d037501de0278649014d013e027864900ee0344053803702320bf401c802f037600dc621854f0c1a5314931954f0f6e41a407b40a7807200bc05340d1806e00d403b8039005e04647588b8516a22cf45c7841b020a043c0684077807200bc01b811910562ee4b518bf08073003c01b801d006a19940178b3d00722fc412f8bed1e8e2f6a01cc037006a046401c80f900ed00e60178037006a007459e8eb117ee04645f696e90071013e01b8d65005e20ac59e402f801e013c01b80e902320bf400e802f009e03a4325810b888a2eda027c04f005e00dc6b2801d06ae2cda027c0e9006e0464027810b0be606da085c02f009e0074074803702320bf45de40f7838a4b6a027c02f01d200dc08c801d080a107c3258eb1009e2cdc5a080f70576087c091810b1466))) (q (ReplayFast.packedGroup 6 0x9d662c8c631afa31a2139c55b0d1a4d1a135c26b01f2107c074426b8836105c06442699afa00fa131c16d02c1096e06180c5024508e61d4817c814b34d462c8651014908be0f584a91ff907ce86b91b92d7e3ed20f5c19b034212fc2538fec8343130c26082fe833712b4b9b84c5095e48920adc59902b505e69ae83a0822b045433b88ad11e9045633b8115096e127c7f641159fc612ac90640fb8c4a42da06ec0bd030e049c50c821c80f3184c4074051876a0cfc46981f311a9007600e8051024601e406e85d50bf61814640811718fd0376997807918fa20e4091816b0692077ca4c8b6101b215e48089025033e1784a2b8c8080f34cbc41c834903be01e4302863f28b2515ca4c862b003206bc06e81390b464cc40d040dd81b2048c85690150bc2030cabc407982460d240ef819f00f220e4a59859519de194c210816b0bf633ac052c1af25dd01e60b5932f2ce6224444a9255111e165405290870bf601e46748ac519c9029641c85d52965014600e812302d604b402881252ce6225444780a5012e179c03c40a5ace6225448a825b022a02940e193ff017901460b580511b96224492a80a5017a544c0e1891721d638ac10a80fb024d02960b58dcb112249545628a19038608e40934051812e05ac6e58895111e014403cc3ad1b3101460b58dcb1122495404b85d50bc2070ca8980bd14323aa409381a727260ee4126939c803b00740bc807900a2025a03cc5e12aa6070a028c1230336049412d85d506921c5406e83b900a202945408451065e01e42f8419b83be176c2f381c30336025a0bcc01d0baa526432d84f1045e00740bc801906de4cbc1a481df033e048c0b580d903d6179c13b8cda845f196c00e85d5024605ac1a481df208e0d440d3819f01b24cbc051870b074e07ac2f38b7b010e22320f5cb79018640420bcc5db0bc24cbc671401d8246098c13582690bf6183c302827903d6359400c855b03be3cc4051822f003a05e45bd422f82f22de200ec56b02d6087c1178b810c9e022c00e8f8283d7196c139883904ea07ac5bb42798c0a05ac1d5907f089e1fec84687a704ef286467742758ace2dda139ccd9045e336a134c269024509ae131834903be048c0cf860504d309a40bc8d65026505e60b581791b9509a6091825b01bb049c1a481230826286406e80bc84c7048c0b5834903be421c0cf82630cb613c2131c1232296096e417883b017a2864093412384b652d4091425b8246096c09185fb049e098c61d830d1879098e302812284b7184c5db424f824620e4091824f1842196ca2c8c3528e6067412d425f907a2caa127c1231072048c12f8bb70c26093c61b841929022d3c2798c3b2b1e048c309879d0f4e30d41e0844b079630e212fc1df024620e45db826304be2d3a131c24f186e048c1318c3d21d6495446993450cae1894a63806f1865098e11f8122849f048c1c2824e84bf048c2ad8839265e30e42a6914084b7048c61e8c3b176e20e49978c3908d2096c1da85c884b70c3461a424f9876048c41f824f18422cac9978c3518723594a7f855b169e184c2a68089176e067c051816f1f05093e61d8263049e096c619424f84be2edc091883f265e4d1ca7f855b0cae18942fd8c3d035e09a478b824f169e037c19985430a7e167c0a64269913e244c08a95991869098ea6e812284bf584c620425b82460cbc1ea4045865e0112035c40729ae0b6a022c33304b6103c41d944104b6086c10a80c5081e0844042804f00d241bc13790191f1a41c4051804520da01d424e90cd00d6435212ed441076e0f64176425b84360854027806904de040c18b9535112e22d4ae941ed840e3e140f69076808b0114021923084ab064402796a30361094600583ff293d09364be80312579092e32881af08cd002e00593d88487002cb5240218016008201fc00b007d08d600582628467002c147423180165b62114c00b17ad08760058be68437002c5c6421580163322109c00b192108460058bf4841f002c5d0420980162c6a101c00b1aa107f60058bac83b3002c65a41d78016305a0e9c00b1a79072e0058d10838f002c6aa41c3801633c20e0c00b1a9506fe0058c70837b002c6a041bb8016355a0dcc00b195d06de0058c2e8363002c64e41ab8016329a0c8c00b16dd063e0058c08831b002c57b418b801634da0c3c00b19a906160058b9682fb002c5ff4161801634aa0acc00b1a5905560058d1e82a3002c69841498016307a0a3c00b178904ee0058c108267002c5bf412d8016320a093c00b19bd04960058cec8247002c61f41198016317a087c00b18e904360058c668217002c62b4109801631b2083c00b16b904160058b488207002c62540ff8016345207cc00b1a0503a60058d4481c7002c65e40d580162eca064c00b1a3102f60058cf48163002c6a740ab80162ea2053c00b1a49025e0058ce681231904933805e80e7049c371831080df0ffc18f83af2d1501861fe93c92c0d015e00580052db6329c1dd800b1a06337c160841d18be008468f80d30632023c13188c0800b3ac40059501000a1914010855f00ae0894332894901fe35bc10181bd038609cc06d83e7016218f4b92853e80af002ca8096d90016540401b805725325a8c6764057801631b41d48ddf064a30fa01bc00b18ae4a6466a4005aa021834039801b0016) (q (ReplayFast.packedGroup 6 0x136099801f041e06140838017020a0eac0e8821a805b26240b788c502cd007e2e88106801b041c01581c8800f007c003800d1a7216540c54029832a5812006c007003e062c0068605000e007c0c5805d001b001c00f818b296a175400f8007005234d4327800d021a34cc0168b9b0316013460189571b9a04ac2ad80d92045013600f80070c26062a014c01f000e00340868029194234ccb51819d1a3500a600f8007005234d4006810d000e007c0c585fb0caa00b45cd804d28c2188cb3895fa809b007c0038839031500a6210800d021a007c0038d330052092c6014029803e001c699800d021a00b45cd8055034e01344ca889f1e2e33f46e987b700521ada026c01f000e0034086802d009a2e6a02ac01f000e0034086802d17363aa444f804d912654d466c402d803e001cb6d8ca10842194c0c5800d021a159ca808839005a300c69a87d70bf6081c3f781a708ce34ca016c5ab001a0434003801f0316159ca80883918060294963824b02c6346c1208d32803f01540168097003e0034086883d014e0a6430295fb00aa025ca408b90805b02c404b883d014e224492a801f001a00b42d5813b009a015604b883d2b3100b6053802d0332015404b883d014e007c006804d992e0efc026814480ab025c2fd8897116a097cb3394e719162da41ef8c7c805b029c0cc80970bf620f41dc87d7101a0154a3b8a5b005a1bec19793aa80ab1f5c2458097107a029c44892551a4e3aa40d380550155066604b883d2b32348a09dcac5027505160cf9090827716540fc40b1803e00fa053c0a7003e00fc04b83b90692007c006819f009a0eb483f40ab8caa0ee42fd87d70b9a54f434b863704c5029e27980979076003404b814504e1025e41d801f0276003408680a70806387444b88b5012e5b4c0228021033202aa04fd6a92d55007ea6e800d021a23cc0558097107654d444b88b5018208cc2039483003e011202dc1af24a50036a6680070ba2062a003c00d0b2a001a011c3af00c1001e0068007055207e2003c007021a53340064007813e106c5248023000e330a011c023013e106c524825918f9008e04f841b0746008c0868a4900b5008e04f83a30046016e549844d0656027a011c09f086e003402d80910836008c4699255007e2b141548018813f016c5bc809f07de2da204fc05b16f2027c94c810c813f027c006405b80b608fc006405b801a52640068605107202c42b381b9038200fc327800d0ace0ebc006883908360ffcac6911b0e62200c3c48781062e016a0e0c41b001a32b46078d4707e20ebc12341b9848600fc058d501001b00340558f47012d003605881b9078200340869299012d06e601080a701620ea41dd90f7064a025a058c13b07fe0a740dc80b113aa0702058c2752a2602c214ec2751e6202c213ac41b04ea125404b4275875e04ea131c8090de22032123c9f1021901360b1945f0099090e1d783ff08422c3c24a8ce483f3091c08681f904863a7c69342438162091c08681f90c0a090c2c48cb08487090c6098d4d04c60f1469c41f98486304c6a68d4903f20c3469341f99a9a090c6098247021a35241318d3907fe15ac2ed80b108220cfc1da804b1962088432890eb113e244c92c88c903f2058c1bf879d103614442c541f98bb60ebc0fc4263848e0434a3a80b0848f4a6467442418c7e18141208db2848752dc05842418c464f4a103c6550d0507b62ad8f6c832f081c12081ec82e70ebc1d68154826304c40a3817d02e6075a098c24304c6042a01cc71f0c7100be01794c9009e04c40a8804f007104c6017811307560fe41958143003200c420c804f1e8e035a017c43701a209d41d583f9022610640cb814311a6006492a95130262032401782f28263044c1d583f90286006420c819711b221cc469925501ca3c5c12381a70fae1d1409880b084eb013c034804f1d620e8c0a8410d84ea316408682a318520a7c08682a318520a74a398bbe853b09d462c810d054630a414e8c65061a0efc63142a384ea3164086883d07720a8c5df827518b2566488d83ad18a10a8e086859518d209d462c83b9084653d41ec944b0612048a14fc25f18a10a76154810c84eb09d45ab8f47024509d614f829d177e10dc08682a3107209d41b18c50854713cc086429f8b2a043214ed50102190a6e20d8494853308ac0268dca84f3053482d810684230a64108800b086e0d2414d81cb053a086c00b810304f2187214ec0e71af2001214dc00b086e10141a494ad131e237413c843c8533084c00589fd078a040c07f835f0fae0be40e54271809e041e08392990265020e13887a30e56020a148c119036e0ebc20c849502450a3e1ff8409024d0a26144815507fa042a144c3f908060462063c32b018d0a0606c825b203909f62e8810a803b00740c3422f881209c439582d683d71044111833f085e082c3ee871b27fa0e7c37f827d27550736027886302a9031606281a182324a6409340c5818a083c02f802b037a06260c481cd0bd5031632181d3041e07ac07481a12aa606ac0278155295a260c4c581270a02240439680c525ee062a0d0c18f0c8606840e941eb831e190c0e9820f2a2606860de830d009e05520cdc19b03d606841178fea84ff4b5c0c3414f84f64cdc023814e814304e4050427d86064ff213cc069075203e213bd2c12ed5) (ReplayFast.packedGroup 6 0xccc01980010ab620fc9a3868b04e64fbc2fe82ca80b3028c01f80411ee501161998033000220fc2ad80450f0236449a3868b04e64fbc03d85fb0935011619980330002156c022833300660004a3a80770ebe03642ad806500f2000402c80839fea14647b84065866600cc0009475024603642ad84f3264201945bd803f016200340b68041010614647c188471fbd020e7b78f6928123d7a03bc75f066600cc000855b0e5a01dc04180658ebe1cc419980330002156c2798065025606240ce81331ffe3f947f785fb08e9020e396800100f3400c02cc04100b101de19980330002156c0224065866600cc0009321014600fc0208ff90ebe3fda019c0330a6a0cbc2e8833301b200cc032883b00ee01e401b827c80f3096c137808880ef007412e803e80cb00cc2e8833301b201dc2ad8079265e019203cc25b1eda4cbc0e040778ab60ccc823883f0d16081499780a28067025c2e8825b066603640418f610066025c996943b00ee1b7405f883f077601e205fc83f0666028c839856100ea0302019c097010600cc2e8825b066603647b180bf00ef20fc19783332bae01dcaec40bf8066174419980d9012e502c2ad90d6812f00cc2e8825b06660364197827101134064a22944722d655ea032c08700b1011699080a28067174412d833301b20114041809701120ccc19785d101b2096c022883f0106025c0328561006602fcaeb80e509ba1a2a072c561107e030607d9304817f195c7b882971eca03ec95e82168067158441f832f066600cc7b882971eca4af41394033abae150426e803280cb020c41f85d104b60ccc06c877d0ee202fc0328f6d1ee614547b484e70d1502fe05181c11ed9025ea6e80448113028c0e081ec810720fc042808900ee00fa022c5d1062e011402780cf083a03940418295012e048c0c388631122584c92a8f170179025e160826f05e2042cb9d88ba8127043c70980bc8107013c06785d1008a039412d8317025221bc92a8f172c26043cb0e80bc80b34c8401f4021803e2dac0108ca31e8e31fa010c0210e5a31fa010c1d9107a51d46158c7f1ce2262c45a801f16d6030426395991931007e63f81d91072539494c8c2a80170cc402c872d0106008400f809300160c5c52a401f866200fc04b8059010610dc0108349062e02fc135812f03020f1c00f412f875e1cb41284059810610dc04b8021062e0cc410a8417076a0ecc05e812f007e0ebc4f8812300b206040964059875e08541ff806f0286234c02c8483038504be1a484f503ca093a041c021012e0c5c1998331024e03e4147872d25ae0b044c18989131603b40418991122a22d413681a1082213d40c0803f0356088420e88c7031a0cfc1da80bf06fa0dec074879d02c653bc6e987330e6a547c3c9812e83d704b40e8821283d31bf439b41e5824e0a3c1d98093017a04b40289688834303e411a950c812f0ccc04b41098816102409140978212008418b80972aa606820e7d299017906860108e9f2a26068405e9299021d06860108e9f034204b494c81b68343008474f831708421ba446989230341025e04b951303a604940e381d7051e106c1d7834308750426010831706660cc40e796db03420ecc13583ff03ca10cc084843e83cb0ffc1d9826b087e234c92a81e903ca06ec07180c92daa05220f4c291028d079602896dd0259042608481c700a207620e7c021062e3a7c27a818103a6075c14783af03a607640a18202832705b40354181885a18640c0862104ae49740e7813503250786093816901f1001e265800683ab12ec00341cd897a001a0e4c4b9000d022604480068383153400341b9896e001a0cec4b5000d066e26080068333178400341958bb2001a0c8c4b1000d062e2558006831312a40034185894e001a0b3c4a5000d056e2518006828b1284003413b893e001a099c4c3000d04ae25f8006809b0cfc0264121ab220732063c113018d04762af811c822b08040ad40918226024202fc11300bd04361d1844c820f12cc0034105836e09540ec40d5842201a205bc325063e0852059c7b105dd02c62f38006815f013c00040ab8abe4fb2053c6050cf619d4a0c4087810e001a050c0170a761e22038c071014102960f080a503ca07bc7c440a5a13241e40f48f828137026c27f8006812f0cb45104037809e08ac01b408b883629240c3405d8e96259a02ad429049101361da82488083022c003403982e608e40c7402789fa066c003401f87fe043c127841b0e5a0c941d7949e802f13e408a8006801b11a40034001820e005c2088223076a0034000820b155236fc0f5807d003e4c8c11b8667016602bc05b401f802e041c74f81fd001a04141da801f000207ac0e487d104461044105820f067e52a4b1f879d0f5a00e4ad28eef130601340c84001802e041c00f820f067e1044111813300021e74ad2898f11ba009c10d842b0579009e00f823d041d000606a801f041e04cc006841b002e0ed419f8107082258f41be826d0002086c056851e8003005c1da810708220cfc1be8001020a3a7c0fe8041004e10ac48381c91602075414585db0ad6069c0c8845307e5003600b810703120032026c1af0ca2495448c96d524da4efc10d4017820e007c107804d01aa106c0998185002e125c082404d809a007c1078185020e005c082805503220f14090405584b2)))) (q (q (ReplayFast.packedGroup 6 0x224c45c88d500d226dc07c8127007605da034c8691126235444b88b504d6054407480c9017a10e41a58176801f003c012c02502260084025c033016900860108001015e012c00480be809701a402580210012074c00295530032046c08b40698096008403481d71d62071c50c8009000901a60258eb104d20d7c0a4404b811602bc000805f000a02c4025815500d249340c340b1800a074c0e5924d0249012e057800100be012a045d43f004302bc0008021020a0014758808b0412071c0e981611432075c04b810c81173ac4002804b02a2022c0aa404bad460012010c02103a60554000805f031e05bc06287a70096110c846823b06ea034c83d404b8042000402f815503a61e9c0c7820d010a3e7ca1380b68043000402f8021036200bc0be40219d62012c01082291afa038a025c001005e00fa01ac17d04de0872004c04b006a012c2e8805d00120002025c0b10172012c05840d1a66e02de0698f8c81631744b6d80b701625b6c068854905b90346068855b21f903462e8977281631744b6d97730ba25b6c00080b1007e05cc87b8f31085a554c00c866504b2095c13581a707160a3c041843911ae02144478f9101a245ac18a40b784b25b92047c0b70016023a075c3a904de035a070c26f03a201a2066c0bd04de0542041c12701f20c640aa80d3219e511c0b8943322d6511432181750f4e074a00ac015000901868eb91db028a4792014c0871f21007e33f84d48017002c32b855d074a002c4d6801f01d6002c1d7859500c1007e00f80290666317400f80290666337418b833102d23402030c33101c2020c014801f023e03ac18b80cd00c20a6c63940e1810600a400f811f01d633ac63583af1bc103366758061024500a60149499001502ee7ca819d1f3901ae842908902663e02032c06b00ca06e40ce8fd480d747bc7e981cd23f901967e7813323e500a62fd800a804743240dc90c4803f00a419880eb0106002c18b812109e620e408c801f00ca008c20a95230369019608c812318460ebc0e840298016526405d85d500d6019419880eb0666002c4d681af0ca200a420e96d5113e224c0ab8835104a1edcb0581408053310c6608d0519fe101c01488352b2502ee09080eb00ca06bc75488a1111e227c45984210baa01ac328822106620ccc00583170c1e042429c80cd0246310c62d82c1008208bc2b589c71192280445f81f70f761ee428180ba819b03ac03281af1d52227c449842100d60ccc125813c80d752c400540658106002c03294b1003d0196041833300ca32a43278c7b0662322416080eb062e176c2b58121184e087c203816d019a01ac070822c824326b400540e19122225446689150a221632032c083066631ec1988c890582002c2b3883501c2309c005865901060ccc63d80eb062e1a2431f801f0e5a019208cd0eb07fe49544699688821f3e8c8958167226d03ae01f95010015020e005865b010604d4bc240838106002c2b38d768107002c32d81372f09019e03381df107204c2033c119059a077c03380eb010e07047fd406783be067c95782cd08f20464041838f25821e0423d801328421b7c098833125ca010403381f30a32062408785fb08ea3daa041c119059a508495792c10082020a08cc1df0ab604c2087c10f03e2020c09580a51fa60e2c0f940838106400a087cff303523ffa085d12b228204ec89b407780ee474c8ee81b91f8d040e3eb83f2812302440819123027644c2081c19d0312447207fc0b701f20c6409340ed838602bc00580e5073603fa072c55f08560404243874b2aae0a2c9f7824480a3001475880b9039e08c41fe80e5025a02dc028843e81cb4a6400240d987fa087c21f94a711a6235436282611126581494c81c30e4a139492740b9adb602ba012d6db000100560b58036800b048c002810b015e157c00580150202052c13c804301b6002c0128164802b040c0228015021e046418d82c10016106c96b81d1034a03b44c180b91172157c0a580df05260bc200ac01505c200141d9810a800b03640028015a992040a002c045023200140a383ab03a10016022811901b20fec002800101ca06dc00a9513037d039679880d8800b0d2402281192a26001206cc04502320ea402281190536043a068c199010e07ea063d2e3100d011602280b4818309bc18c808e817f00dc0854091a25a447c0ad913a8113000412d80d900f61dfc816407b8502000202ec04f00bd00f60588113278a0c9c063805d06562f7c048812300f60224670803d2dca156c3a580bf112257ea05fc65524aa0bcc06f859d1bdd00f61938113018e01741958bdf00f65b9418b803c80bb0c9c19580bf19b6044c063808503be5b9418b855b0e96017408980a30382003413b8fde817f13cc06340b184b2044cb72409d86420c9c10a40978b7601e6068832b022602bc02f811900f206ac1dd8317299203a4b3f8891024101ee2dd807a805700ac00c408982260274b72407b8c26031a03cd4b7062e521412c80d080ef01dc0cd81071f8101de7e281d523a10196066819280b31fdc1524045866600cc000855b107e1a2c19980330002183c19980330002156ca3a80d9008a1dc40328077007e0104051805900f23f7c28c8fe480f3145c28d8ff680b300fc02080a300b23db428a8f6880ef01141998033000213cc96040658eca) (q (ReplayFast.packedGroup 6 0x3ec000403188b60002017d179000100b69a38000805719d400040298c0e0002013c605000100962fd80008043195c000401d8c7e000200dc83900010066345800080271a1c00040118d020002007c67d0001003633d80008013184c00040078c1e0002002c0010c1e018a001c55d0003011400280030002157c00580ff000e0ed4004800d001e4af4008836b003a0adc01385ff0312062c7e440118abe002c3869069276e0532007c3b5067e4e7418981030e2a0f5c348805900aa1c8403b400d8fae28841da833f00224e7400981031dae0f5ca1d804726b617fc0594009800e01140028eb1076a03fc00180010abe0024005800d285200440098ed70c52011c3c2878b0e62003c04c80290042006411483af03d5003e76b800f0e261f9c0bc4013a8520ed419f8715265a01dc02c87eb07ae0fca008d429257a004400b928500264aea008c2d128750036022800501fe000c000855f0016433c00682ad0556006c0088fc9003b4edc37f8d910f090046002801b00060004005855f002241a40a6401b808a001407f80030002002c867800d05260aac00383b506263ec4008c005000e0ed419f80090e2a1c3480b93b70022006c3fb87e1099200741eb804c803b011400280ff00060004005806080370e0470582b080230ed43f287f1220900360038045000a0ed407f80030002002c87b40079d62011400280ff000600042af8009001609ac14780111442015c0738083029e433c06a80cf019a03ac110865302b2061c0b0856b003a09fc070819513120ab415581a5001a23dc143800680230114147800501fe00240018001001600e4012801b01aa00ac86780cf006a2c3c008402b808a00e40128005000600042af800b04da0a0c13d916b0366511c04780a11002026a012c045000a000c000855f001603e4093815508da030414194e122d6511caaa809a8037011400280ff004900460e1846d02b1001600d80030002157c002802b0e221d2c080859d002202540d1402b8006000400580050155006e0018001000a157c005806d0239004600180010abe002c3c387f10f09001600280110006000407e8005800a5324391802b003600841ff96b30012260c4c788dd087a00b41d78228805b000c000800b2cfd00ae001800104ce5324074800903560014005817f024d0016017875b0ff21ffc401871500560e2c1da83bb074e000c00082670e46157c0168005049a169401f8df7014a27740cd81851fe100be1da83bb074e000c00082670e4600bc016c28f005a006caae402d831e049c0aa81d308fa1e9c016402f80060004017810100610016001800102c6060c31d8004806300ac146815300060004005842b0eba03cc3fa88010abe01cc36b85a50306036a017c0030002157c00593e88057000c24380008033006ca7789991336264445288dd0056001402881db003100ae00d803f21d623ac0768158805300240d580e9031e016c0de4025807e00840128029000a4a6400c40298006002426b802901aa00042af802f01ea00ac3eb848f0e8a17fc38a86d90d3500be26b87d709a6002406a802b80820ffc1d7843b11b222bc4698991001207ac06b92a929de0384129402987fe0ebc21d88d9115e235492c80030002157c08084870e960a14ac5827f008203ac15c402187fe009400480030002002c0718149075e0084080855f090e1d2c14280bd064a10e40a188d511b206ec44988af2b16024c02080e5019a0ae2010c00901c60524064806f11aa496496b80bc803b002c04c8615011a133a00cc01d0439000e0258029000600240d54003805e227c4498029000600fc0428113009e00e400a8eb101d2108432980c5004257ec00280310d5600640d781f502c600ac068823a8063044c05181c11f3100be001803f00523ac4074811300423c5c562817b01f1000e0148eb101d2044c027802100be0014afd84ef112203e492a803100523ac407481131d52069c17980df009e008430680150776086405480d3000500ae21086530146182401581630b5202040fa8075035e4e4c00c402ba68208ea014c113009e00a402f8289000a0eec010860d00f2006c21f803711aa02a40ff4029801200fc01780f68037009420c84172992006a012c0090461004607781ad005217f41dd89a5004a0042014c011005200ac510842b1b5d00ae015865d07d20d14088850901ea52ac09f853f298e4af458140298052108c1dd844907b236ba014c011001600a2015cd79004100a61dd89a50c06009624c94f9127d005600a8029004a5212014c55f004a156c0008015012e02bc02f807a804b157c2ad80010066009400ac55f0ab6000400a802900660cd2014c55f0ab6000400a809d0aae028c014803e802b157c2ad8001007e00ac00a80af000a155c04380a31f02027c0618f60805726e42ad855f000200fc2ab808700561dfc2cb8fa2805700f4ada40258abe000404b805d0111006e0048212801f003c08381c923bd003e8e8812b23a900267588045004a003c00d8259001202b407880052532014406e400984b209ac007803f003600941b48009000203c40028461039e036452a40098036003c01f825904d6013c004800508c202fa00dc00904b2049c07c800506320782007c0250c1a006c057836900560a2400280010776003c12d826b012e071421688691122) (ReplayFast.packedGroup 4 0x8486482a1217900860ce90ae803f004c853401d8026001c00e801f0022043a00fc009000e000a00ec013000e02443fe810a8027001c0128009004e5024009801d007e0b340cb401d827211ea009c01f00560074003842d04ae260400285290025007e00380270062001c01392c10012001c013801f0092014c014401f800e009c23d401d844e0f941f58225004a002400f81dd00fa00741ce401f87ca0fac1cf801d8fce39ea00bc0051b7a007a005c025004207a400593db002e200400e4017804e002ca1080270012002c00b93db005e00a601f976d00ce01aa010c01b004e002c23a8033004214f200bd411022a0dc4208804c801700a40058035002e170c39b80391002032a01cc00b1f4d00d6014800b040a4d6c0218035040a01c42e1809080534c2c00b85c303d21cdc00d8d910f01008e01c8023039a04cc861401d807a0074014818b200d00f691b922903223fea014c1890039004e006802b0c7a004c51e86a108f1007e006807f005200040ef801e8003008429380008053003401593570a4e000401f80290b7d000e00180a2803b48bc0998ff08027007401585930003000431e8005002500ee8889115033a443201ccf891f0e06747c5401f82be14bc29589928033006c00c4001803e000201bc0a7000100d618380008067))) (q (ReplayFast.packedGroup 2 0x6748a0401180ca079c05d8f988017006c0164005800e0074004801709b6002a000c0010007001c012801d12fa1fac1d04001803a002401f8013000e000c01181971c2e0014006802b0022001c01280270a4e000401b815d0f32031a001c0070012000c003801d004a007c4be8021217e06748604021800e) (q (ReplayFast.packedGroup 1 0x44ac1328fa28007005400088011006001c8a09153031244da000c013000e002401f801d000a0004005800d001e000c0088075276200ec0f1908122a6) (ReplayFast.packedGroup 0 0x150032005400088011006001c0128027000645048a9819d0266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38407 : (runProg 6 (evenMask 217) (s38407,get4 s38407 0) p38407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h86 h91 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3097 124),(R Z6868 u64 64),(R u1 Z3 1)⟩,⟨Z595,Z4082,(R Z7717 u64 64),Z595⟩,⟨(R u29 Z1505 29),Z4990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z6192,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z130 65),Z3424,(R (R Z7192 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z933 u84 84),Z4252,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1763 u102 102),(R Z5216 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2478,Z6354,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z336 103),Z3675,(R (R Z7428 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1186,Z4552,Z1186,Z1186⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3868,Z7516,Z491⟩,⟨Z1357,(R Z4812 u86 86),Z1357,Z1357⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R u120 Z2887 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3234 u61 61) u64 64),(R (R Z6936 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4130 u86 86),(R Z7767 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5058 u86 86),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2313 109),Z6246,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3463,(R (R Z7293 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z998 20),(R Z4347 u86 86),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1820,Z5258,Z1820,Z1820⟩,⟨(R u113 Z2508 113),Z6408,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3726,(R (R Z7446 u16 16) u80 80),Z365⟩,⟨(R u20 Z1207 20),Z4670,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5610,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2731,Z6574,Z2731,Z2731⟩⟩,⟨⟨Z509,Z3974,(R Z7560 u64 64),Z509⟩,⟨(R u91 Z1410 91),Z4854,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2184,(R Z6028 u64 64),Z2184,Z2184⟩,⟨(R u62 Z2953 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z6975,(R u1 Z44 1)⟩,⟨Z722,Z4164,Z722,Z722⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5101 u86 86),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z261,Z3555,Z7347,Z261⟩,⟨(R u29 Z1044 29),Z4403,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z5420 u86 86),Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z6452,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z395,Z3764,(R (R (R Z7467 u16 16) u64 64) u80 80),Z395⟩,⟨(R u93 Z1286 93),Z4740,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2026 103),Z5738,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2818 120),Z6644,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z542,Z4008,(R Z7622 u64 64),Z542⟩,⟨(R u124 Z1455 124),Z4914,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R (R Z3022 u27 27) u60 60),Z6819,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R (R Z7080 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z302,Z3632,(R (R Z7408 u16 16) u80 80),Z302⟩,⟨Z1148,Z4452,Z1148,Z1148⟩,⟨Z1855,(R Z5463 u86 86),Z1855,Z1855⟩,⟨Z2574,(R Z6492 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z455,Z3822,(R (R Z7486 u16 16) u80 80),Z455⟩,⟨Z1333,(R Z4769 u86 86),Z1333,Z1333⟩,⟨(R u120 Z2073 120),Z5962,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2871 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z567,Z4048,Z7667,Z567⟩,⟨(R u93 Z1489 93),(R Z4956 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2251,Z6142,Z2251,Z2251⟩,⟨(R u124 Z3080 124),Z6841,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3101 124),(R (R Z6886 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z605,Z4095,Z7733,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5007,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2282 124),Z6208,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u20 Z160 20),Z3430,(R (R Z7196 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R Z962 u27 27),(R Z4319 u86 86),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1787 u39 39),Z5224,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2485 u80 80),Z6362,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z343,Z3691,(R (R Z7432 u16 16) u80 80),Z343⟩,⟨Z1193,Z4567,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5545,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u20 Z2644 20),Z6548,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z497,Z3876,Z7524,Z497⟩,⟨(R u91 Z1391 91),Z4819,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2156,Z6002,Z2156,Z2156⟩,⟨(R u120 Z2891 120),Z6771,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3260,(R (R Z6941 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4138,(R Z7775 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z5063,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2317 109),Z6256,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,(R (R Z7298 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1002 20),(R Z4352 u86 86),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1824,Z5267,Z1824,Z1824⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3735,(R (R Z7451 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1215,Z4675,Z1215,Z1215⟩,⟨(R u103 Z2007 103),Z5632,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 (R u38 Z2751 38) 62),Z6584,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z513,Z3979,Z7571,Z513⟩,⟨(R u20 Z1424 20),Z4863,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2188,(R (R Z6044 u16 16) u80 80),Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,Z7011,(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4168,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1653 u80 80),Z5109,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2383 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u38 Z265 38),Z3591,Z7371,(R u38 Z265 38)⟩,⟨(R u93 Z1083 93),Z4427,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z5426 u86 86),Z1840,Z1840⟩,⟨(R u49 Z2532 49),Z6460,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z402,Z3771,(R (R Z7472 u16 16) u80 80),Z402⟩,⟨Z1307,Z4746,Z1307,Z1307⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨(R u120 Z2822 120),Z6656,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4022,Z7635,(R u91 Z546 91)⟩,⟨(R u29 Z1470 29),(R Z4922 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨(R u124 Z3028 124),Z6823,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,Z7084,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u38 Z1723 38),Z5156,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2435,(R (R Z6326 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z317,Z3641,(R (R Z7412 u16 16) u80 80),Z317⟩,⟨Z1155,Z4516,Z1155,Z1155⟩,⟨Z1859,(R Z5472 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2578 49),Z6502,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z470,Z3830,Z7490,Z470⟩,⟨Z1344,Z4774,Z1344,Z1344⟩,⟨Z2083,(R (R Z5969 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 Z2875 120),Z6721,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z574,(R Z4061 u86 86),(R Z7677 u64 64),Z574⟩,⟨(R u93 Z1493 93),(R Z4965 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z6152,Z2260,Z2260⟩,⟨(R u124 Z3085 124),Z6848,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),(R (R Z6902 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4103,Z7741,(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z5016,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2286,Z6224,Z2286,Z2286⟩⟩,⟨⟨Z174,Z3451,(R (R (R Z7201 u16 16) u64 64) u80 80),Z174⟩,⟨(R u20 Z990 20),(R Z4328 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1797 103),Z5230,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2496 49),Z6382,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z347,Z3707,(R (R Z7436 u16 16) u80 80),Z347⟩,⟨Z1198,Z4587,Z1198,Z1198⟩,⟨(R u38 Z1930 38),Z5567,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6556,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z501,Z3880,Z7532,Z501⟩,⟨(R u91 Z1400 91),Z4828,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2161 u46 46),Z6010,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u49 Z2907 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3296 124),Z6948,Z35⟩,⟨(R (R Z694 u16 16) u46 46),Z4147,(R Z7790 u64 64),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5072,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,(R (R Z7304 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1006 20),(R Z4368 u86 86),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1828,Z5276,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3741,(R (R Z7455 u16 16) u80 80),(R Z379 u16 16)⟩,⟨(R u120 Z1237 120),Z4706,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2011 103),Z5646,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2787,Z6610,Z2787,Z2787⟩⟩,⟨⟨Z525,Z3984,Z7582,Z525⟩,⟨(R u91 Z1440 91),Z4893,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨(R u124 Z2987 124),Z6806,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,(R Z7026 u64 64),(R u65 Z69 65)⟩,⟨Z767,Z4186,Z767,Z767⟩,⟨(R Z1657 u80 80),Z5117,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2395 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3613,(R (R Z7400 u16 16) u80 80),Z284⟩,⟨Z1111,Z4432,Z1111,Z1111⟩,⟨Z1847,(R Z5436 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6468,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z406,Z3793,(R (R Z7477 u16 16) u80 80),Z406⟩,⟨Z1316,Z4754,Z1316,Z1316⟩,⟨Z2048,Z5838,Z2048,Z2048⟩,⟨(R u103 Z2829 103),Z6668,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,Z4026,Z7644,Z551⟩,⟨(R u29 Z1475 29),Z4927,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,(R Z6098 u64 64),Z2240,Z2240⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6830,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,Z7110,(R u65 Z116 65)⟩,⟨(R u20 Z896 20),Z4228,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1752,Z5178,Z1752,Z1752⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6334 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z328,Z3647,(R (R Z7418 u16 16) u80 80),Z328⟩,⟨Z1169,Z4529,Z1169,Z1169⟩,⟨Z1863,(R Z5494 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z477,Z3850,Z7498,Z477⟩,⟨Z1349,Z4783,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5976,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2879 120),Z6725,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z581,Z4070,Z7690,Z581⟩,⟨(R u93 Z1497 93),Z4972,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2268 u60 60),Z6170,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3089 124),(R Z6855 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z6932 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4120,Z7748,(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),Z5041,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z185,Z3456,Z7265,Z185⟩,⟨(R u20 Z994 20),(R Z4341 u86 86),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u103 Z1809 103),Z5240,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2502 49),(R Z6398 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z357,Z3716,(R (R Z7442 u16 16) u80 80),Z357⟩,⟨(R u20 Z1202 20),Z4652,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u38 Z1940 38),Z5580,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2693 49),Z6564,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z505,Z3885,(R Z7551 u64 64),Z505⟩,⟨(R u91 Z1406 91),Z4837,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u120 Z3307 120) 124),Z6957,(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4152,Z7818,(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),(R Z5092 u86 86),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2325 109),Z6286,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3536,Z7314,Z247⟩,⟨(R u20 Z1010 20),Z4381,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1832,Z5298,Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,Z3760,(R (R Z7461 u16 16) u80 80),Z386⟩,⟨(R u29 Z1260 29),Z4734,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2021 103),Z5716,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6632,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z536 u27 27),Z3996,Z7606,(R Z536 u27 27)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z4907,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2210,Z6060,Z2210,Z2210⟩,⟨Z3011,Z6813,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R (R Z7070 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),(R Z4195 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3617,(R (R Z7404 u16 16) u80 80),(R (R Z297 u86 86) u102 102)⟩,⟨Z1118,Z4447,Z1118,Z1118⟩,⟨Z1851,(R Z5454 u86 86),Z1851,Z1851⟩,⟨(R u113 Z2555 113),Z6476,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,(R (R Z7481 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1323,Z4761,Z1323,Z1323⟩,⟨(R u103 Z2063 103),Z5954,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2833 103),Z6692,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u91 Z557 91),Z4031,Z7654,(R u91 Z557 91)⟩,⟨(R u93 Z1485 93),Z4936,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨(R u91 Z3038 91),Z6836,(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z7180,(R u65 Z126 65)⟩,⟨Z929,Z4232,Z929,Z929⟩,⟨(R Z1759 u102 102),(R Z5209 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2469,(R (R Z6344 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z332,Z3656,(R (R Z7424 u16 16) u80 80),Z332⟩,⟨Z1179,Z4534,Z1179,Z1179⟩,⟨Z1867,Z5515,Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R Z6532 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z3856,Z7506,Z483⟩,⟨Z1353,(R Z4803 u86 86),Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5984,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2883 120),Z6736,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4078,(R Z7704 u64 64),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z4980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2272,Z6180,Z2272,Z2272⟩,⟨(R u124 Z3093 124),Z6859,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3098 124),Z6869,(R u1 Z4 1)⟩,⟨Z599,Z4083,Z7718,Z599⟩,⟨(R u29 Z1506 29),Z5002,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2278 124),Z6194,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z141,Z3425,(R (R Z7193 u16 16) u80 80),Z141⟩,⟨(R Z934 u86 86),(R Z4314 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1765,(R Z5217 u86 86),Z1765,Z1765⟩,⟨Z2482,Z6356,Z2482,Z2482⟩⟩,⟨⟨Z340,Z3677,(R (R Z7429 u16 16) u80 80),Z340⟩,⟨Z1187,Z4562,Z1187,Z1187⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5537,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u113 Z2616 113),Z6542,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z3873,Z7517,Z492⟩,⟨Z1358,Z4813,Z1358,Z1358⟩,⟨Z2150,Z5996,Z2150,Z2150⟩,⟨(R u120 Z2888 120),Z6756,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3235 u61 61) u64 64),(R (R Z6938 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4132 u86 86),Z7769,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5059,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2314 109),Z6248,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3464,(R (R Z7295 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z999 20),(R Z4349 u86 86),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u113 Z2509 113),Z6410,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z366,Z3729,(R (R Z7447 u16 16) u80 80),Z366⟩,⟨Z1209,Z4671,Z1209,Z1209⟩,⟨(R (R u38 Z1949 38) u46 46),Z5611,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2734,Z6576,Z2734,Z2734⟩⟩,⟨⟨Z510,Z3975,(R Z7565 u64 64),Z510⟩,⟨(R u91 Z1411 91),Z4858,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨(R u62 Z2963 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R Z6991 u64 64),(R u65 Z62 65)⟩,⟨Z724,Z4165,Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),Z5104,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u38 Z262 38),Z3559,Z7354,(R u38 Z262 38)⟩,⟨(R u29 Z1050 29),Z4404,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,(R Z5421 u86 86),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6454,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z398,Z3765,(R (R Z7468 u16 16) u80 80),Z398⟩,⟨(R u93 Z1287 93),Z4741,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2027 103),Z5742,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6648,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z543,Z4010,(R Z7626 u64 64),Z543⟩,⟨(R u124 Z1458 124),Z4915,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R (R Z3023 u27 27) u60 60),Z6820,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4204,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5150,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z306,Z3633,(R (R Z7409 u16 16) u80 80),Z306⟩,⟨Z1151,Z4467,Z1151,Z1151⟩,⟨Z1856,(R Z5466 u86 86),Z1856,Z1856⟩,⟨Z2575,Z6494,Z2575,Z2575⟩⟩,⟨⟨Z459,Z3823,(R (R (R Z7487 u16 16) u64 64) u80 80),Z459⟩,⟨Z1335,Z4770,Z1335,Z1335⟩,⟨Z2074,Z5964,Z2074,Z2074⟩,⟨(R u120 Z2872 120),Z6717,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z568,Z4050,Z7668,Z568⟩,⟨(R u93 Z1490 93),(R Z4959 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z6144,Z2253,Z2253⟩,⟨(R u124 Z3082 124),Z6842,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3102 124),Z6889,(R u1 Z12 1)⟩,⟨Z606,Z4096,Z7734,Z606⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5011,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2283,Z6210,Z2283,Z2283⟩⟩,⟨⟨(R u20 Z161 20),Z3432,(R (R Z7197 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u91 Z979 91),(R Z4325 u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u39 39),Z5225,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2486 u80 80),Z6366,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3694,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u103 Z344 103)⟩,⟨Z1195,Z4568,Z1195,Z1195⟩,⟨(R u38 Z1925 38),Z5546,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6550,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z498,Z3877,Z7525,Z498⟩,⟨(R u91 Z1394 91),Z4820,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2157 u46 46),Z6004,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 Z2892 120),Z6773,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3261,(R (R Z6944 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z671,Z4139,Z7776,Z671⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5066,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2318 109),Z6266,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3501,(R (R Z7299 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z1003 20),(R Z4365 u86 86),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1825,Z5270,Z1825,Z1825⟩,⟨(R u113 Z2513 113),Z6420,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3737,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z375 u16 16)⟩,⟨(R u20 Z1218 20),Z4676,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2008 103),Z5633,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2752 62),(R Z6600 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z516,Z3980,Z7572,Z516⟩,⟨Z1425,Z4867,Z1425,Z1425⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6801,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R Z7015 u64 64),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4170,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1654,Z5110,Z1654,Z1654⟩,⟨(R u45 Z2385 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u38 Z266 38),Z3594,(R Z7382 u64 64),(R u38 Z266 38)⟩,⟨(R Z1091 u86 86),Z4428,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1844,(R Z5430 u86 86),Z1844,Z1844⟩,⟨Z2548,Z6462,Z2548,Z2548⟩⟩,⟨⟨(R Z403 u80 80),Z3773,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z403 u80 80)⟩,⟨Z1309,Z4750,Z1309,Z1309⟩,⟨(R u38 Z2041 38),Z5774,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6660,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z547,Z4023,Z7636,Z547⟩,⟨(R u29 Z1471 29),Z4923,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,Z6086,Z2237,Z2237⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6826,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,Z7085,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u38 Z1729 38),Z5172,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2440,(R (R Z6328 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R Z322 u39 39),Z3642,(R (R Z7415 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1158,Z4526,Z1158,Z1158⟩,⟨Z1860,(R Z5488 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z3842,Z7491,Z471⟩,⟨Z1345,Z4777,Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2876 120),Z6722,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z575,(R Z4062 u86 86),(R Z7681 u64 64),Z575⟩,⟨(R u93 Z1494 93),Z4966,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2263 u60 60),Z6154,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3086 124),Z6849,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z6909,(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4104,Z7742,(R Z613 u80 80)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5020,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u124 Z2287 124),Z6226,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z176,Z3452,(R Z7214 u64 64),Z176⟩,⟨(R u20 Z991 20),(R Z4329 u86 86),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1798 103),Z5234,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2497 49),Z6384,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z353,Z3708,(R (R Z7437 u16 16) u80 80),Z353⟩,⟨Z1199,Z4588,Z1199,Z1199⟩,⟨(R u38 Z1934 38),Z5571,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u124 Z2668 124),Z6558,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z502,Z3881,Z7533,Z502⟩,⟨(R u91 Z1401 91),Z4831,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2164,Z6012,Z2164,Z2164⟩,⟨(R u49 Z2908 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3297 124),Z6949,(R u1 Z36 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4148,Z7797,(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R Z5088 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,(R (R Z7305 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z1007 20),Z4372,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1829,Z5292,Z1829,Z1829⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,Z3756,(R (R Z7458 u16 16) u80 80),Z380⟩,⟨(R u120 Z1247 120),Z4707,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2012 103),Z5710,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2802,Z6614,Z2802,Z2802⟩⟩,⟨⟨Z530,(R Z3990 u86 86),(R Z7587 u64 64),Z530⟩,⟨(R u91 Z1442 91),Z4897,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u124 Z2988 124),Z6807,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,(R Z7030 u64 64),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4187,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1658 u80 80),Z5120,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2398 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z294 u86 86),Z3614,(R (R Z7401 u16 16) u80 80),(R Z294 u86 86)⟩,⟨Z1114,Z4442,Z1114,Z1114⟩,⟨Z1848,(R Z5437 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6470,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1317,Z4755,Z1317,Z1317⟩,⟨(R (R Z2055 u39 39) u56 56),Z5842,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u103 Z2830 103),(R Z6672 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u91 Z554 91),Z4027,Z7645,(R u91 Z554 91)⟩,⟨(R u29 Z1477 29),Z4930,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨(R u124 Z3033 124),Z6831,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z7122,(R u65 Z117 65)⟩,⟨(R u20 Z898 20),Z4229,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1753,Z5182,Z1753,Z1753⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z329,Z3649,(R (R Z7421 u16 16) u80 80),Z329⟩,⟨Z1172,Z4531,Z1172,Z1172⟩,⟨Z1864,(R Z5498 u86 86),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3852,(R Z7500 u64 64),Z478⟩,⟨Z1350,(R Z4799 u86 86),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5978,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2880 120),Z6726,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z585,Z4071,Z7691,Z585⟩,⟨(R u93 Z1498 93),Z4973,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2269,Z6172,Z2269,Z2269⟩,⟨(R u124 Z3090 124),Z6856,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6933 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),Z4122,(R Z7753 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1557 29),Z5042,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2303 45),Z6238,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3458,(R Z7271 u64 64),(R Z188 u84 84)⟩,⟨(R u20 Z995 20),(R Z4342 u86 86),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1815,Z5241,Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z6402,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3718,(R (R (R Z7443 u16 16) u64 64) u80 80),Z359⟩,⟨Z1203,Z4653,Z1203,Z1203⟩,⟨(R u38 Z1943 38),Z5598,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2708 113),(R Z6568 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z506,Z3886,Z7552,Z506⟩,⟨(R u91 Z1407 91),Z4849,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2179,Z6022,Z2179,Z2179⟩,⟨Z2942,(R (R Z6786 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R u120 Z3308 120) 124),(R Z6958 u64 64),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4161,(R Z7822 u64 64),(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5095 u86 86),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2326 109),Z6288,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u38 Z251 38),Z3538,(R Z7319 u64 64),(R u38 Z251 38)⟩,⟨(R u20 Z1011 20),Z4393,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨Z389,Z3761,(R (R Z7462 u16 16) u80 80),Z389⟩,⟨(R u29 Z1261 29),(R Z4736 u86 86),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z5732,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2815 120),Z6636,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z538 u27 27),Z3998,(R Z7611 u64 64),(R Z538 u27 27)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z4908,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2211,Z6062,Z2211,Z2211⟩,⟨Z3016,Z6815,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,(R (R Z7074 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z776,(R Z4196 u86 86),Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5141,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3618,(R (R Z7405 u16 16) u80 80),(R (R Z298 u86 86) u102 102)⟩,⟨Z1119,Z4448,Z1119,Z1119⟩,⟨Z1852,(R Z5457 u86 86),Z1852,Z1852⟩,⟨(R u113 Z2556 113),Z6484,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨Z1327,Z4762,Z1327,Z1327⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5956,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2867 120),(R Z6708 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4032,(R Z7659 u64 64),(R u91 Z558 91)⟩,⟨(R u93 Z1486 93),(R Z4952 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨(R u91 Z3043 91),(R Z6838 u64 64),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R (R Z7188 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z4235,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1760 u102 102),(R Z5211 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2472,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u103 Z333 103),Z3671,(R (R Z7425 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1180,Z4535,Z1180,Z1180⟩,⟨Z1868,Z5516,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z6534,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z3857,Z7509,Z486⟩,⟨Z1354,(R Z4806 u86 86),Z1354,Z1354⟩,⟨Z2133,Z5986,Z2133,Z2133⟩,⟨(R u120 Z2884 120),Z6737,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4079,Z7705,(R Z590 u16 16)⟩,⟨(R u29 Z1502 29),Z4981,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2274 124),Z6182,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),(R Z6862 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3099 124),Z6871,(R u1 Z6 1)⟩,⟨Z600,Z4084,(R Z7722 u64 64),Z600⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5005,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2280 124),Z6196,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u20 Z158 20),Z3427,(R (R Z7194 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z936,(R Z4316 u86 86),Z936,Z936⟩,⟨Z1785,(R Z5221 u86 86),Z1785,Z1785⟩,⟨(R Z2483 u80 80),Z6358,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z341 103),Z3679,(R (R Z7430 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1190,Z4563,Z1190,Z1190⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5541,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u113 Z2617 113),Z6544,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,Z3874,(R Z7521 u64 64),Z495⟩,⟨Z1359,Z4815,Z1359,Z1359⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨(R u120 Z2889 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3258,(R (R Z6939 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4134,Z7770,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5060,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2315 109),Z6252,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3465,(R (R Z7296 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u20 Z1000 20),(R Z4350 u86 86),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1822,Z5262,Z1822,Z1822⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z369,Z3730,(R (R Z7448 u16 16) u80 80),Z369⟩,⟨(R u20 Z1212 20),Z4672,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5612,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6578,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z511,Z3976,(R Z7566 u64 64),Z511⟩,⟨(R u91 Z1412 91),Z4861,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨(R u62 Z2964 62),Z6793,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R Z7000 u64 64),(R u65 Z63 65)⟩,⟨Z741,Z4166,Z741,Z741⟩,⟨Z1643,Z5105,Z1643,Z1643⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6300 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u38 Z263 38),Z3566,Z7356,(R u38 Z263 38)⟩,⟨(R u29 Z1051 29),Z4420,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,(R Z5424 u86 86),Z1838,Z1838⟩,⟨(R u49 Z2527 49),Z6456,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3767,(R (R Z7469 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4744,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u103 Z2028 103),Z5746,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2820 120),(R Z6652 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4011,(R Z7629 u64 64),(R u91 Z544 91)⟩,⟨(R u29 Z1468 29),Z4916,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R (R Z3024 u27 27) u60 60),Z6821,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z7082,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5151,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6324 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z308,Z3637,(R (R (R Z7410 u16 16) u64 64) u80 80),Z308⟩,⟨Z1152,Z4468,Z1152,Z1152⟩,⟨Z1857,(R Z5467 u86 86),Z1857,Z1857⟩,⟨(R u49 Z2576 49),Z6496,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z460,Z3824,(R (R (R Z7488 u16 16) u64 64) u80 80),Z460⟩,⟨Z1336,Z4771,Z1336,Z1336⟩,⟨(R u120 Z2075 120),Z5966,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2873 120),Z6718,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z569,Z4051,(R Z7672 u64 64),Z569⟩,⟨(R u93 Z1491 93),(R Z4960 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R u124 Z3083 124),Z6843,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3103 124),Z6893,(R u1 Z15 1)⟩,⟨Z607,Z4097,Z7735,Z607⟩,⟨(R u93 Z1527 93),Z5014,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2284 124),Z6212,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z163,Z3433,(R (R Z7199 u16 16) u80 80),Z163⟩,⟨(R u91 Z980 91),(R Z4326 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨(R Z2487 u80 80),Z6374,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u103 Z345 103),Z3699,(R (R Z7434 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1196,Z4571,Z1196,Z1196⟩,⟨(R u38 Z1927 38),Z5550,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6552,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z499,Z3878,Z7527,Z499⟩,⟨(R u91 Z1395 91),Z4821,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R Z2158 u46 46),Z6006,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4140,(R Z7781 u64 64),(R Z692 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5067,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2319 109),Z6268,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,(R (R Z7300 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1004 20),(R Z4366 u86 86),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u113 Z2514 113),Z6422,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3738,(R (R Z7453 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1235,Z4691,Z1235,Z1235⟩,⟨(R u103 Z2009 103),Z5638,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6604,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z517,Z3982,Z7575,Z517⟩,⟨(R u20 Z1427 20),Z4884,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2192,Z6048,Z2192,Z2192⟩,⟨(R u124 Z2976 124),Z6803,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,Z7016,(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4171,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1655 u80 80),Z5114,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2386 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u38 Z267 38),Z3595,(R (R Z7398 u16 16) u80 80),(R u38 Z267 38)⟩,⟨Z1107,Z4430,Z1107,Z1107⟩,⟨Z1845,(R Z5432 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2549 113),Z6464,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3774,(R (R Z7474 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1310,Z4751,Z1310,Z1310⟩,⟨(R u38 Z2043 38),Z5778,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u103 Z2827 103),Z6664,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u91 Z548 91),Z4024,Z7637,(R u91 Z548 91)⟩,⟨(R u29 Z1473 29),Z4924,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨(R u124 Z3030 124),(R Z6828 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z113,Z3390,Z7086,Z113⟩,⟨Z883,Z4226,Z883,Z883⟩,⟨(R u38 Z1730 38),Z5173,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z3644,(R (R Z7416 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1164,Z4527,Z1164,Z1164⟩,⟨Z1861,(R Z5489 u86 86),Z1861,Z1861⟩,⟨(R u49 Z2586 49),Z6508,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z472,Z3847,Z7495,Z472⟩,⟨Z1347,Z4778,Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2877 120),Z6723,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z579,(R Z4063 u86 86),Z7688,Z579⟩,⟨(R u93 Z1495 93),Z4968,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2266 u60 60),Z6156,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3087 124),Z6850,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R (R Z6917 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4117,Z7743,(R Z614 u80 80)⟩,⟨Z1553,Z5036,Z1553,Z1553⟩,⟨(R u124 Z2288 124),(R Z6232 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z178,Z3454,(R Z7237 u64 64),Z178⟩,⟨(R u20 Z992 20),(R Z4331 u86 86),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1800,Z5236,Z1800,Z1800⟩,⟨(R u49 Z2499 49),Z6392,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z354,Z3710,(R (R Z7438 u16 16) u80 80),Z354⟩,⟨Z1200,Z4649,Z1200,Z1200⟩,⟨(R u38 Z1936 38),Z5572,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6560,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z503,Z3882,(R Z7538 u64 64),Z503⟩,⟨(R u91 Z1402 91),Z4832,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2170,Z6016,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3298 120),Z6952,(R u1 Z37 1)⟩,⟨Z714,Z4150,(R Z7802 u64 64),Z714⟩,⟨(R u93 Z1595 93),(R Z5089 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2323 109),Z6282,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3531,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z1008 20),Z4378,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1830,Z5293,Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z382,Z3758,(R (R Z7459 u16 16) u80 80),Z382⟩,⟨(R (R Z1248 u84 84) u86 86),Z4708,(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,⟨(R u103 Z2013 103),Z5711,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2805,(R Z6625 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R Z533 u27 27),(R Z3991 u86 86),(R Z7596 u64 64),(R Z533 u27 27)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z4904,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2199,Z6056,Z2199,Z2199⟩,⟨(R Z2997 u126 126),Z6810,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,Z7042,(R u65 Z71 65)⟩,⟨(R Z772 u80 80),Z4188,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1659,Z5121,Z1659,Z1659⟩,⟨(R u109 Z2409 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3615,(R (R Z7402 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1116,Z4443,Z1116,Z1116⟩,⟨Z1849,(R Z5438 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6472,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R (R Z7479 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1321,Z4757,Z1321,Z1321⟩,⟨(R u103 Z2061 103),Z5846,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2831,Z6674,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z555 91),Z4028,Z7646,(R u91 Z555 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4931,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6833,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R Z7151 u64 64),(R u65 Z118 65)⟩,⟨Z901,Z4230,Z901,Z901⟩,⟨Z1754,Z5186,Z1754,Z1754⟩,⟨Z2466,(R (R Z6340 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u103 Z330 103),Z3651,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z330 103)⟩,⟨Z1175,Z4532,Z1175,Z1175⟩,⟨Z1865,(R Z5502 u86 86),Z1865,Z1865⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,Z3854,Z7501,Z480⟩,⟨Z1351,(R Z4800 u86 86),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z5980,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2881 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4072,(R Z7696 u64 64),(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),Z4974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2270,(R (R Z6173 u16 16) u80 80),Z2270,Z2270⟩,⟨(R u124 Z3091 124),Z6857,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R (R Z6934 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z618,Z4123,(R Z7758 u64 64),Z618⟩,⟨(R u29 Z1567 29),Z5046,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z189,Z3460,(R Z7277 u64 64),Z189⟩,⟨(R u20 Z996 20),(R Z4343 u86 86),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1818,Z5242,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6404,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3719,(R (R Z7444 u16 16) u80 80),Z360⟩,⟨Z1204,Z4655,Z1204,Z1204⟩,⟨(R (R u38 Z1945 38) u46 46),Z5602,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u113 Z2714 113),Z6569,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z507,Z3894,Z7553,Z507⟩,⟨(R u91 Z1408 91),Z4852,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3309 124),(R Z6970 u64 64),(R u1 Z42 1)⟩,⟨(R Z720 u80 80),Z4162,(R Z7836 u64 64),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5096 u86 86),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2328 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u38 Z256 38),Z3540,Z7324,(R u38 Z256 38)⟩,⟨(R u20 Z1014 20),Z4396,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1834,Z5306,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R Z6448 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z391,Z3762,(R (R Z7463 u16 16) u80 80),Z391⟩,⟨(R Z1278 u27 27),Z4737,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u103 Z2024 103),Z5733,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6640,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z539,Z4000,(R Z7617 u64 64),Z539⟩,⟨Z1451,Z4910,Z1451,Z1451⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R Z3020 u60 60),(R Z6817 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3340,(R (R Z7075 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5142,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3619,(R (R Z7406 u16 16) u80 80),(R (R Z299 u86 86) u102 102)⟩,⟨Z1120,Z4449,Z1120,Z1120⟩,⟨Z1853,(R Z5458 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6488,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R (R Z7484 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1328,Z4763,Z1328,Z1328⟩,⟨(R u103 Z2065 103),Z5958,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2868 120),Z6713,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z560,Z4046,Z7660,Z560⟩,⟨(R u93 Z1487 93),(R Z4953 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z6130,Z2247,Z2247⟩,⟨(R u91 Z3044 91),Z6839,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R (R Z7190 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z4236,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1761 u102 102),(R Z5212 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2473,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z334,Z3672,(R (R Z7426 u16 16) u80 80),Z334⟩,⟨Z1181,Z4536,Z1181,Z1181⟩,⟨Z1869,Z5532,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3861,(R Z7511 u64 64),Z488⟩,⟨Z1355,(R Z4807 u86 86),Z1355,Z1355⟩,⟨Z2136,Z5988,Z2136,Z2136⟩,⟨(R u120 Z2885 120),Z6740,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4080,Z7706,(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),Z4985,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2275,Z6184,Z2275,Z2275⟩,⟨(R u124 Z3095 124),Z6863,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3100 124),(R Z6873 u64 64),(R u1 Z7 1)⟩,⟨Z601,Z4094,(R Z7726 u64 64),Z601⟩,⟨(R u29 Z1508 29),Z5006,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2281,Z6206,Z2281,Z2281⟩⟩,⟨⟨Z159,Z3428,(R (R Z7195 u16 16) u80 80),Z159⟩,⟨Z955,(R Z4318 u86 86),Z955,Z955⟩,⟨(R Z1786 u39 39),Z5222,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2484 u80 80),Z6360,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3689,(R (R Z7431 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1192,Z4564,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5544,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z6546,Z2628,Z2628⟩⟩,⟨⟨Z496,Z3875,Z7522,Z496⟩,⟨(R u91 Z1388 91),Z4816,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2152,Z6000,Z2152,Z2152⟩,⟨(R u120 Z2890 120),Z6769,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3259,(R (R Z6940 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4135,Z7771,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5062,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2316 109),Z6254,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3467,(R (R Z7297 u16 16) u80 80),Z194⟩,⟨(R u20 Z1001 20),(R Z4351 u86 86),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1823,Z5263,Z1823,Z1823⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3733,(R (R Z7450 u16 16) u80 80),Z372⟩,⟨(R u20 Z1213 20),Z4673,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2004 103),Z5616,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2743 62),Z6580,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z512,Z3978,Z7567,Z512⟩,⟨Z1413,Z4862,Z1413,Z1413⟩,⟨Z2187,(R (R Z6042 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u62 Z2965 62),Z6795,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R Z7008 u64 64),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z4167,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1645,Z5108,Z1645,Z1645⟩,⟨Z2382,(R (R Z6302 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z264,Z3589,Z7370,Z264⟩,⟨(R u93 Z1082 93),Z4426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,(R Z5425 u86 86),Z1839,Z1839⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3769,(R (R Z7471 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4745,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u103 Z2029 103),Z5768,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6654,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z545,Z4012,Z7634,Z545⟩,⟨(R u29 Z1469 29),Z4920,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨(R u124 Z3026 124),Z6822,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3359,Z7083,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5152,Z1712,Z1712⟩,⟨(R u109 Z2424 109),(R (R Z6325 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z314,Z3639,(R (R Z7411 u16 16) u80 80),Z314⟩,⟨Z1154,Z4515,Z1154,Z1154⟩,⟨Z1858,(R Z5468 u86 86),Z1858,Z1858⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z463,Z3825,Z7489,Z463⟩,⟨Z1341,Z4773,Z1341,Z1341⟩,⟨(R u120 Z2076 120),Z5968,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2874 120),Z6719,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z573,Z4055,Z7675,Z573⟩,⟨(R u93 Z1492 93),(R Z4961 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2257,Z6148,Z2257,Z2257⟩,⟨(R u124 Z3084 124),(R Z6847 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3104 124),(R Z6900 u64 64),(R u1 Z16 1)⟩,⟨Z611,Z4099,(R Z7740 u64 64),Z611⟩,⟨(R u93 Z1529 93),Z5015,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2285 124),Z6222,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z172,Z3434,(R (R Z7200 u16 16) u80 80),Z172⟩,⟨(R Z985 u84 84),(R Z4327 u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),Z5229,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2493 49),Z6378,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3706,(R (R Z7435 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1197,Z4572,Z1197,Z1197⟩,⟨(R u38 Z1928 38),Z5566,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z2662 124),Z6554,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z500,Z3879,(R Z7530 u64 64),Z500⟩,⟨(R u91 Z1396 91),Z4825,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2159 u46 46),Z6008,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2902 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u120 Z3295 120) 124),Z6947,(R u65 Z34 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4146,(R Z7786 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5068,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u109 Z2320 109),Z6270,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,(R (R Z7301 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z1005 20),(R Z4367 u86 86),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1827,Z5272,Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z6424,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3739,(R (R Z7454 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u120 Z1236 120),Z4692,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2010 103),Z5642,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6606,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z519,Z3983,(R Z7577 u64 64),Z519⟩,⟨(R u20 Z1430 20),Z4888,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨(R u124 Z2986 124),(R Z6805 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R Z7021 u64 64),(R u65 Z68 65)⟩,⟨Z750,Z4172,Z750,Z750⟩,⟨(R Z1656 u80 80),Z5116,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2394 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z275,Z3596,(R (R Z7399 u16 16) u80 80),Z275⟩,⟨Z1108,Z4431,Z1108,Z1108⟩,⟨Z1846,(R Z5433 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z6466,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3778,(R (R Z7476 u16 16) u80 80),(R Z405 u80 80)⟩,⟨Z1311,(R Z4753 u86 86),Z1311,Z1311⟩,⟨(R u38 Z2045 38),Z5782,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2828,Z6666,Z2828,Z2828⟩⟩,⟨⟨(R u91 Z550 91),Z4025,Z7643,(R u91 Z550 91)⟩,⟨(R u29 Z1474 29),Z4926,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R u124 Z3031 124),Z6829,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,Z7089,(R u65 Z115 65)⟩,⟨(R u20 Z894 20),Z4227,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1736,Z5177,Z1736,Z1736⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6332 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z325 u39 39),Z3645,(R (R Z7417 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1167,Z4528,Z1167,Z1167⟩,⟨Z1862,(R Z5493 u86 86),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6510,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z475,Z3848,Z7496,Z475⟩,⟨Z1348,Z4779,Z1348,Z1348⟩,⟨Z2107,Z5974,Z2107,Z2107⟩,⟨(R u120 Z2878 120),Z6724,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z580,Z4065,Z7689,Z580⟩,⟨(R u93 Z1496 93),Z4969,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2267 u60 60),Z6158,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3088 124),Z6851,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6918,(R u65 Z21 65)⟩,⟨Z615,Z4119,(R Z7747 u64 64),Z615⟩,⟨(R u29 Z1555 29),Z5037,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2290,(R (R Z6234 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z182,Z3455,(R Z7256 u64 64),Z182⟩,⟨(R u20 Z993 20),(R Z4332 u86 86),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1808 103),Z5237,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2500 49),Z6394,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z356,Z3715,(R (R Z7441 u16 16) u80 80),Z356⟩,⟨Z1201,Z4651,Z1201,Z1201⟩,⟨(R u38 Z1937 38),Z5576,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,Z3883,Z7546,Z504⟩,⟨(R u91 Z1404 91),Z4833,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2176,Z6018,Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3299 120),Z6953,(R u1 Z38 1)⟩,⟨Z716,Z4151,(R Z7807 u64 64),Z716⟩,⟨Z1606,(R Z5091 u86 86),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6284,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3533,Z7310,Z244⟩,⟨(R u20 Z1009 20),Z4380,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1831,Z5297,Z1831,Z1831⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z3759,(R (R (R Z7460 u16 16) u64 64) u80 80),Z385⟩,⟨Z1254,Z4733,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5712,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6630,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z534,(R Z3992 u86 86),(R Z7604 u64 64),Z534⟩,⟨(R u91 Z1445 91),(R Z4906 u86 86),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2209,Z6058,Z2209,Z2209⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R (R Z7068 u16 16) u80 80),Z88⟩,⟨(R Z773 u80 80),(R Z4194 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5122,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3616,(R (R Z7403 u16 16) u80 80),(R (R Z296 u86 86) u102 102)⟩,⟨Z1117,Z4444,Z1117,Z1117⟩,⟨Z1850,(R Z5442 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6474,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3797,(R (R Z7480 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1322,Z4758,Z1322,Z1322⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5856,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u103 Z2832 103),Z6680,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z556,Z4029,(R Z7651 u64 64),Z556⟩,⟨(R u93 Z1484 93),Z4932,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R (R Z6110 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6834,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R (R Z7173 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z908,Z4231,Z908,Z908⟩,⟨Z1758,(R Z5208 u86 86),Z1758,Z1758⟩,⟨Z2467,(R (R Z6342 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z331,Z3654,(R (R Z7423 u16 16) u80 80),Z331⟩,⟨Z1177,Z4533,Z1177,Z1177⟩,⟨Z1866,Z5510,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z481,Z3855,Z7503,Z481⟩,⟨Z1352,(R Z4802 u86 86),Z1352,Z1352⟩,⟨(R u109 Z2121 109),Z5982,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2882 120),Z6734,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4077,Z7699,(R Z587 u16 16)⟩,⟨Z1500,Z4978,Z1500,Z1500⟩,⟨(R u124 Z2271 124),Z6178,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3092 124),Z6858,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3232 u61 61) u64 64),(R (R Z6935 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4124,(R Z7762 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5050,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6244,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z3462,(R Z7291 u64 64),(R Z190 u84 84)⟩,⟨(R u20 Z997 20),(R Z4345 u86 86),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1819,Z5246,Z1819,Z1819⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z363,Z3725,(R (R Z7445 u16 16) u80 80),Z363⟩,⟨(R u20 Z1206 20),Z4656,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5603,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2720 113),Z6572,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z508,Z3950,(R Z7556 u64 64),Z508⟩,⟨(R u91 Z1409 91),Z4853,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2183,(R Z6026 u64 64),Z2183,Z2183⟩,⟨(R u62 Z2952 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3310 120),Z6974,(R u1 Z43 1)⟩,⟨(R Z721 u80 80),Z4163,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5097 u86 86),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u38 Z260 38),Z3553,Z7345,(R u38 Z260 38)⟩,⟨(R u20 Z1015 20),Z4401,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1835,(R Z5418 u86 86),Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z392,Z3763,(R (R Z7466 u16 16) u80 80),Z392⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4738,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u103 Z2025 103),Z5737,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2817 120),Z6642,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4006,Z7618,(R u91 Z541 91)⟩,⟨(R u124 Z1452 124),Z4911,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R (R Z3021 u27 27) u60 60),Z6818,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R (R Z7077 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4200,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3620,(R (R Z7407 u16 16) u80 80),Z300⟩,⟨Z1121,Z4451,Z1121,Z1121⟩,⟨Z1854,(R Z5459 u86 86),Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R Z6490 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1330,Z4767,Z1330,Z1330⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5960,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2870 120),Z6714,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z565,Z4047,Z7661,Z565⟩,⟨(R u93 Z1488 93),(R Z4955 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,Z6132,Z2249,Z2249⟩,⟨(R u124 Z3079 124),Z6840,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3422,(R (R Z7191 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4251,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1762,(R Z5215 u86 86),Z1762,Z1762⟩,⟨Z2475,Z6350,Z2475,Z2475⟩⟩,⟨⟨(R u103 Z335 103),Z3674,(R (R Z7427 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1182,Z4551,Z1182,Z1182⟩,⟨Z1870,Z5535,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z3866,Z7513,Z489⟩,⟨Z1356,(R Z4808 u86 86),Z1356,Z1356⟩,⟨Z2139,Z5990,Z2139,Z2139⟩,⟨(R u120 Z2886 120),Z6742,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z593,Z4081,(R Z7711 u64 64),Z593⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4986,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2276 124),Z6186,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3096 124),Z6864,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38407 ok38407)
