import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 8781541981979301953572) (lf 57349)) (node (lf 11611234443) (lf 7895981166252251250712) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7896161336625625464904) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 140753327317100) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122313) (lf 3342709) (lf 1153030368606601272) (lf 1122313)) (node (lf 64325255864341) (lf 954858784151683100) (lf 64325255864341) (lf 64325255864341)) (node (lf 5033746447) (lf 1130534357749841932) (lf 5033746447) (lf 5033746447)) (node (lf 202317522337872) (lf 8781532959386884407304) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 83418980840616371656237060) (lf 112163272884252) (lf 140751447720016) (lf 83418980840616371656237060)) (node (lf 101717107974297) (lf 8264952087519248678956) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104419557713788998) (lf 828752501791981604) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248886969) (lf 738668410120208398) (lf 17248886969) (lf 17248886969))) (node (node (lf 1946329101) (lf 963877535526600768) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 107762542116932) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3359055) (lf 8707908128071660404772) (lf 1597575)) (node (lf 15906218155) (lf 9297969744653746339864) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 9298122900026426048596) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 6051198663690790535176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 3359103) (lf 8781713129760258621496) (lf 13624270987)) (node (lf 134702322458773) (lf 918834384642424860) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1044920335231418382) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781667380) (lf 1098953083654438920) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838675991) (lf 864785697394393132) (lf 8781713156148537688168) (lf 5838675991)) (node (lf 1564861) (lf 7822320301741961707564) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 1130537657895387172) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675216444) (lf 9076689875064563744782) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 954875276826345539) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1044943975603830854) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 7674737329858134196246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 1153022670817132582) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 7896107267041817853976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 828747552714588168) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 7305649318299359805448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 385039) (lf 878307490654584856) (lf 1153035866970128452) (lf 385039)) (node (lf 93696104730989123407855654) (lf 1008916274136809500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 882790749048438804) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 7674584201973245181964) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870385950048390) (lf 1135002771931029550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 141304358887615) (lf 1153052356020912142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 7896107283534492270646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130534362313244752) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1153049058022850582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 8781713119864653971494) (lf 1543626759)) (node (lf 12886327468) (lf 783720896249823260) (lf 12886327468) (lf 12886327468)) (node (lf 130305886871749) (lf 1130534357481406472) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 9002758780282980319240) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570224147) (lf 94562496643100) (lf 9076734941847163109446) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 1144037459110920220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 747682760361295894) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 1062926485121859596) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410057) (lf 963870386754863158) (lf 3825410057) (lf 3825410057)) (node (lf 1135012671898681516) (lf 9298023799943902789678) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321749) (lf 101165472350264) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 828743701202665492) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825524745) (lf 783709901133414424) (lf 3825524745) (lf 3825524745)) (node (lf 963880284776317062) (lf 7896125303430559924288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 17181925464) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 828752497295687716) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 936838888352776228) (lf 548871)) (node (lf 15771984011) (lf 7084333434206809341976) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1108016360619688046) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004103) (lf 3309943) (lf 8781587028970692018232) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 1144009971319816220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050588686) (lf 698139315632504846) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852679251) (lf 8560181037701221892104) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190661) (lf 117653515821084) (lf 9003074071839315427408) (lf 99516071190661)) (node (lf 12416639129) (lf 7527091331768779194412) (lf 12416639129) (lf 12416639129)) (node (lf 12618104419007622332438) (lf 891802896575283236) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306679992) (lf 9076536752677232869390) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 157234323701774) (lf 1008913531800387648) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575929) (lf 8264961099116549947444) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1153011674626949142) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3490127) (lf 9003074047650059616292) (lf 1335443)) (node (lf 12684992653) (lf 7896026202248525037592) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 9372081019704308629600) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 666607517547266056) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 3473791) (lf 1153055657374416952) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 1135007169977434140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 1071941932995690510) (lf 15101206729) (lf 15101206729)) (node (lf 16443662549) (lf 8781695088973470040072) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546404981246148614) (lf 963864884028997667) (lf 1153052362060709992) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 7822338316140471222316) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 828753601303609382) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224653501) (lf 8781587005880947834894) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368227) (lf 1135019267223158860) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1071965573368102982) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9076689879462610255894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 9076689888258703278118) (lf 13221568645)) (node (lf 16040452267) (lf 7822338305145354944536) (lf 16040452267) (lf 16040452267)) (node (lf 59928551710733) (lf 891797947497889800) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 8707601867903835865096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722761) (lf 954852741401444376) (lf 1098986069003272260) (lf 9597722761)) (node (lf 105015777091751) (lf 963882476215304220) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 137998642118676) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975162423) (lf 7674593209172499939340) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48929945346069) (lf 819754092724666420) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389140541) (lf 9297969756748374245422) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 6125057704176870785044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6912598055) (lf 1144031961552699427) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 9298113876334496874550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 140754334384208) (lf 7047258181) (lf 7047258181)) (node (lf 3440941) (lf 6789149506826970382372) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1153055656166457382) (lf 4764917767)) (node (lf 12148170899) (lf 900814488306286620) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130538755527983112) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 7674674271766769500168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 98966985670684) (lf 140750776631366) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7379481350381815316524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 85222218203158) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323415) (lf 9076861010750892507148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122774184073) (lf 1144014371850010678) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 9298059828740921819182) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 1062950677531951160) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 882786896731209748) (lf 3195139) (lf 3195139))) (node (node (lf 7046897701) (lf 900803493189877784) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 9002839860469435924516) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 9002947946860493013028) (lf 1106053)) (node (lf 59926403915789) (lf 9297942723055982067736) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 9371954905720602493000) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 3219847) (lf 1062950674377670712) (lf 110511187370117)) (node (lf 99517816152213) (lf 918833285130780700) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 828747553117241358) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 936823495189987336) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 123151745310748) (lf 1153055658985029712) (lf 810731505810817156)) (node (lf 12953526425) (lf 7379562415175108132908) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951430) (lf 90170356072484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040507) (lf 8781478919489890746382) (lf 1040507) (lf 1040507))) (node (node (lf 532505) (lf 1144019866924613667) (lf 532505) (lf 532505)) (node (lf 12953559225) (lf 7896071253637961613364) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 1130534361507938372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 8707610882799672016918) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1153052357497307172) (lf 872488965)) (node (lf 130303739076749) (lf 7527136356769936703512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 698139315229851656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 9002677715489687502856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 139651063988259) (lf 8707755023276515573828) (lf 11610988683)) (node (lf 31339772698647) (lf 954868679756480540) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 140747891392526) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 9003074032256896827400) (lf 16980549845) (lf 16980549845))) (node (node (lf 118207768879239) (lf 1008913530458210348) (lf 1153055660864077932) (lf 118207768879239)) (node (lf 2056383) (lf 9371864818334892130348) (lf 2056383) (lf 2056383)) (node (lf 12691792317210438565960) (lf 891803996086911014) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345000124) (lf 1107963581578280974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3557138469) (lf 1144026468625399884) (lf 3557138469) (lf 3557138469)) (node (lf 97926090784102505085681668) (lf 9371954894725486215220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 140750777180230) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 9076734915458884042774) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 1153035864956862502) (lf 11074183301)) (node (lf 12819226767) (lf 9371864807339775852568) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 85221278679048) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 6789149491433807593480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1712271) (lf 1008889885857701912) (lf 8781695121958818873412) (lf 1712271)) (node (lf 135802102669479) (lf 963886874261880860) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1130533258775068692) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386258998) (lf 8707691942095406694412) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31337759301641) (lf 954862087988478004) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 140748629696550) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 738671708655091732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 819750800901554310) (lf 1135030259721961539) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839069255) (lf 9371954895824997842998) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 138004547862616) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 16308920467) (lf 1008900880973791260) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 738675560435449868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 8781478916191355863048) (lf 7449976937) (lf 7449976937))) (node (node (lf 1220629) (lf 105564055535644) (lf 9076861042636729712710) (lf 1220629)) (node (lf 31339772813337) (lf 8264925065921484406828) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 1130533258909286422) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 7305586271203111387150) (lf 16577896681) (lf 16577896681))) (node (node (lf 828746454143238280) (lf 900825483422752832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 9371864819434403758126) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1130537659237564472) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1044916484390453268) (lf 3293443) (lf 3293443))) (node (node (lf 1333122668064702472) (lf 1008889885857382424) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 882795692824231972) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1062939679261392932) (lf 1597573)) (node (lf 11068532865973856059404) (lf 7379508360984463310872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 9371900864724097204300) (lf 128106595147973) (lf 128106595147973)) (node (lf 860261) (lf 8707493781512778776584) (lf 860261) (lf 860261))) (node (node (lf 9597722763) (lf 3441021) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 134702591025317) (lf 1135006070465789980) (lf 134702591025317) (lf 134702591025317)) (node (lf 663625) (lf 936833944174329870) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 1153035862943596552) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 138551552344092) (lf 1108015258624950360) (lf 954862087049461892)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 1108007568553853078) (lf 1062939682415673380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 1153029266276384782) (lf 2056427) (lf 2056427))) (node (node (lf 6509797401) (lf 963880284506996808) (lf 6509797401) (lf 6509797401)) (node (lf 1597507) (lf 7822320306140008218676) (lf 1597507) (lf 1597507)) (node (lf 140752589668572) (lf 1130517868967493702) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 1153022669743390742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 828753596807315494) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 9298023787849274884120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 738675560167014408) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 8781325793804024987656) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758472325) (lf 810737553325326360) (lf 936856480538820676) (lf 13758472325)) (node (lf 65424633258023) (lf 1144019866924613660) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 1130493676355878932) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1153055654153191432) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 864786796906020910) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1400987) (lf 9371900847131911159852) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 91269867700262) (lf 761931) (lf 761931)) (node (lf 1720444884832141422) (lf 8781713106670514438158) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 810742502000967812) (lf 1008922877850550356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 7896071254737473241142) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1130531063778312272) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 140747555405846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 8707908129171172032550) (lf 1006706695)) (node (lf 12953444525) (lf 9298122867041077215256) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939109294114947084) (lf 1130531058946473992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909419) (lf 747672310840082440) (lf 909419) (lf 909419))) (node (node (lf 1712265) (lf 1135014318682636312) (lf 1153052359644790852) (lf 1712265)) (node (lf 105015642742935) (lf 1008923970718318620) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 936825694213242892) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410069) (lf 1135006070465912884) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 7527136368864564609070) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 891813891691561016) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 6789149498030877360148) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8486322024707295297670) (lf 1144037463741677664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 8265042170506912530496) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 138005084799064) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 1153012775078117412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 64325255864371) (lf 819750793317302300) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436432455) (lf 1044920335097200652) (lf 5436432455) (lf 5436432455)) (node (lf 1657385143260479568) (lf 7674728314962298044424) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801155093) (lf 109955995164700) (lf 1062963868517204048) (lf 46732801155093)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 140747891458070) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798329) (lf 6789140487533087719438) (lf 16577798329) (lf 16577798329))) (node (node (lf 101165338640520) (lf 954868685058244672) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575607) (lf 9298122879135705120814) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 9076861015148939018260) (lf 3416479) (lf 3416479))) (node (node (lf 7181017131) (lf 7084324427007554584600) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 9371954901322555981888) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1099008061853302892) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 7674737337554715590692) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 9002902910864219226148) (lf 155653)) (node (lf 15772000427) (lf 8264916047727113371672) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899151881) (lf 3211639) (lf 936849883469054008) (lf 4899151881)) (node (lf 64324987297813) (lf 963865983540641820) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 1098963530625744908) (lf 7449665551) (lf 7449665551)) (node (lf 202317388120144) (lf 1153029265873731592) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 99516071190675) (lf 116559171977244) (lf 8707908152260916215888) (lf 99516071190675)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 12617969311018801217558) (lf 1130504672546062372) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140753999134952) (lf 8560027918612425900046) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10478164998020038557708) (lf 1008911876090232867) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325167) (lf 7084369478396991160372) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 107760394633284) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 738672808166719510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3408207) (lf 8781695104366632828964) (lf 1204363)) (node (lf 12684992677) (lf 7084369463003828371480) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 9371909876321398472788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 6124985639985762959368) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9076861034940148318264) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 954863182198259740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1130531059349127182) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1107960283043397640) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691175955) (lf 918828892922937388) (lf 9076861061328427384936) (lf 3691175955)) (node (lf 1548467) (lf 7896107278036934131756) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 1107975678689460260) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050138345532) (lf 936826793724870670) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 891795195497594902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 8265042148516679974936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7674584199774221926408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 900809545872900120) (lf 1044942872669519940) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1135017065582231580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 891797948303196180) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 8707601870102859120652) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1144009973803499566) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 7084360467899201519662) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 6051207677487115059220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1130537660848177232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 9076861016248450646038) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 9076861025044543668262) (lf 2617368583)) (node (lf 1466419) (lf 810742494416699420) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1098963530357309448) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 1153012773199069192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 107213926793244) (lf 1044943972181147718) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1144052852273938460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 882790749182656534) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 8707908114877520871436) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893705) (lf 963877534855512118) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 9371810776238875213870) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 138001058037816) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124213952) (lf 8560117993903508357140) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7046897703) (lf 810731499300290584) (lf 7046897703) (lf 7046897703)) (node (lf 1035937878814244998) (lf 8265060184905422045248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 8560118002699601379364) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8560226089090658467876) (lf 155659)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3342711) (lf 9076734934150581715000) (lf 110511187370119)) (node (lf 93091568025198314593222676) (lf 819754091852234780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050555918) (lf 698140415144149006) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986896979) (lf 8707754990291166740488) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108257235077) (lf 117658683621404) (lf 9076861048134287851600) (lf 117108257235077)) (node (lf 106115288703129) (lf 7822239236948668891180) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 1130512369127571492) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999036600) (lf 1153011674090078222) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 237593) (lf 1135012670153392192) (lf 237593) (lf 237593)) (node (lf 1441187619047702584) (lf 7379562419573154644020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321753) (lf 1062957274601717828) (lf 6510321753) (lf 6510321753)) (node (lf 3195149) (lf 6789149499130388987926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3539279) (lf 9076861023945032040484) (lf 1597587)) (node (lf 15906349229) (lf 8264961083723387158552) (lf 15906349229) (lf 15906349229)) (node (lf 1044949476249747652) (lf 698134917183275016) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 8559955857719852957704) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 7674737355146901635140) (lf 9887797112474035109892)) (node (lf 9002857884217955877012) (lf 1144014369366392860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130534357884059662) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 9003056017858387312648) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 1008900880973791267) (lf 9076870070726705397868) (lf 100615582834835)) (node (lf 1564851) (lf 7896125292435443646508) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 1130504672680280102) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527069) (lf 1153035863346249742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 936831191771381782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 1153030367398641702) (lf 10000375941)) (node (lf 12819226791) (lf 7896125281440327368728) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8781388844198808289288) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171597) (lf 963859940656201752) (lf 1107993268392230980) (lf 1171597)) (node (lf 105015777091735) (lf 1008918473160097820) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158293) (lf 1044920335634071572) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 8560036924712169029644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910025) (lf 864790088797028387) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 6789140490831622602772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120685952352403462) (lf 1144031961552699459) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 8265105215404137693238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 127553751547992) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 7305658340891777351716) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 16308936883) (lf 918828887084204060) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 140747891343368) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 828737104132898824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 100066497314844) (lf 8707908146763358076998) (lf 14161207443)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1044920335768289302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 1153051256375050252) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462613) (lf 1144014369366499382) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 7896125293534955274286) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1130533261190987832) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 8781532965983954173972) (lf 3219847) (lf 3219847))) (node (node (lf 7046733833) (lf 918817891967795224) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1099005862830047336) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1153022670682914852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 9076734923155465437220) (lf 1138821)) (node (lf 11068316684945203691532) (lf 9371729699350954491928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 9372081006510169096264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490135177) (lf 3375485) (lf 1071957873766629432) (lf 13490135177)) (node (lf 134702322573461) (lf 954862082686615580) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 882790748645785614) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 8560226073697495678984) (lf 16577880275) (lf 16577880275))) (node (node (lf 954846693886673028) (lf 123158389325852) (lf 1062977062656868440) (lf 954846693886673028)) (node (lf 864792845495992472) (lf 7527136367765052981292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 137999715860516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072827) (lf 9076626824669780443150) (lf 2072827) (lf 2072827))) (node (node (lf 794649) (lf 1144019869408149568) (lf 794649) (lf 794649)) (node (lf 17248559293) (lf 8265006135112823734324) (lf 17248559293) (lf 17248559293)) (node (lf 141302345474257) (lf 1098986071620747332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 7305739397988488773654) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1153055656032239652) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 7822284261949826400280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 1130484879457419272) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 89620398440472) (lf 8781541999571487998020) (lf 13758472331)) (node (lf 65424767508519) (lf 963875879145439260) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 140754333843470) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 9076861008551869251592) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 1153056760375722092) (lf 118209782161559)) (node (lf 1466539) (lf 7896161321232462676012) (lf 1466539) (lf 1466539)) (node (lf 12691760790363645214744) (lf 1130512369261789222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513899808129212) (lf 140747018534926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044026257412) (lf 963886874261880867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 140754334302278) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1044917583902081046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 1044926379995103270) (lf 13221666949)) (node (lf 16040452239) (lf 7896161310237346398232) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 74775045799944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 7231871349203642138632) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155209) (lf 1008913529116033048) (lf 9076843027138708570180) (lf 1155209)) (node (lf 135802102669463) (lf 1008922871206674460) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 1071941933398343700) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 1153022669072302092) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346057) (lf 963869287243235380) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 140754334040102) (lf 1728715) (lf 1728715)) (node (lf 141304359002305) (lf 8781388850795878055956) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1035927981531652258) (lf 1135030264486920288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6912811079) (lf 7527172407557188288576) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 130852286480472) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 8707610890496253411364) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 1135001672419213340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 747682759690207244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 9076626821371245559816) (lf 7449976913) (lf 7449976913))) (node (node (lf 15944596496403) (lf 105557613084700) (lf 1153051260267364422) (lf 15944596496403)) (node (lf 4362543159) (lf 9297942734051098345516) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587207) (lf 1071941933532561430) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896633) (lf 675618015336906766) (lf 16577896633) (lf 16577896633))) (node (node (lf 84122707067016) (lf 918839888039215168) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 9298113871936450363438) (lf 516143) (lf 516143)) (node (lf 8389369885) (lf 1130538758749208632) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1062930883168370708) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 1134990677302804504) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 9298122889031309770816) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 140754334580840) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 8707745998485074772004) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1071946878650351652) (lf 1138823)) (node (lf 11068532865973856010252) (lf 7527082313574408159256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 860233) (lf 1152998479547695112) (lf 860233) (lf 860233))) (node (node (lf 11476770955) (lf 3473789) (lf 8781695115361749106744) (lf 11476770955)) (node (lf 134702591025301) (lf 1144013269854748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 794705) (lf 1130517865209397262) (lf 794705) (lf 794705)) (node (lf 68727329415253) (lf 1044909887320686600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087250813060) (lf 139648916504604) (lf 140753326932056) (lf 954862087250813060)) (node (lf 417835) (lf 9298023798844391161900) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1130533259848810532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7674737325460087685134) (lf 2072701) (lf 2072701))) (node (node (lf 6510092317) (lf 1008916280780783688) (lf 6510092317) (lf 6510092317)) (node (lf 565315) (lf 8265042163909842763828) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 108862053744710) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 8560118003799113007142) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 9371810764144247308312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 1130493675550572552) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 6125057697579801018376) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 819738699561877528) (lf 8560226106682844512324) (lf 13758734477)) (node (lf 65424633258007) (lf 918844280247222300) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309182611) (lf 747682760227078164) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 6051171644292049518604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386017198226) (lf 1008901984982138926) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 137999850078246) (lf 680011) (lf 680011)) (node (lf 1720444884832141374) (lf 9076861011850404134926) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1026919682631049378) (lf 1135023662652096579) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 8265006136212335362102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1062963871671484496) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8707908120375079010326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 8781695105466144456742) (lf 1543577607)) (node (lf 1433773) (lf 9298167903037351002136) (lf 1433773) (lf 1433773)) (node (lf 100344827939107644646129676) (lf 1062934733338279944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040495) (lf 8560036922513145774088) (lf 1040495) (lf 1040495))) (node (node (lf 114358739894408) (lf 1144003925751349272) (lf 936857580050448454) (lf 114358739894408)) (node (lf 135802505322647) (lf 1135024762163740700) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632852) (lf 1107970730417373204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972893717) (lf 1144013272338382900) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131)) (node (lf 17249050849) (lf 747678907909849108) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825524773) (lf 1144052852273938499) (lf 3825524773) (lf 3825524773)) (node (lf 127007083520135) (lf 9298059838636526469184) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 138005219033176) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 7231952429390097743908) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 8707755016679445807160) (lf 11208417415)) (node (lf 64324987412517) (lf 864786790262095900) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747527) (lf 1130531059214909452) (lf 7449747527) (lf 7449747527)) (node (lf 202317522370664) (lf 882780299661443080) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801187861) (lf 109964249595932) (lf 1071971067906162768) (lf 46732801187861)) (node (lf 3825639449) (lf 7527082324569524437036) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 140754333909014) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985321) (lf 7231862345302922264590) (lf 17248985321) (lf 17248985321))) (node (node (lf 101165338624136) (lf 954868679756505152) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575599) (lf 9371909855430677545006) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 891820488761327684) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1153051256911921172) (lf 3449251) (lf 3449251))) (node (node (lf 3154468875) (lf 7379472332187444281368) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 9372081002112122585152) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 891802892078989348) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 9076689887159191650340) (lf 548869)) (node (lf 11745452171) (lf 9297933715856727310360) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 9298113886230101524552) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1099009161364930670) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143286557491204) (lf 3252619) (lf 8560226100085774745656) (lf 9740205143286557491204)) (node (lf 93089501971846011145191444) (lf 1008901980485435420) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1504262754050588742) (lf 1107970729880502284) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 116553870237724) (lf 8781695128555888640080) (lf 117108257235091)) (node (lf 106115288719513) (lf 9371756731943835041836) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104419557713788950) (lf 882795697320525860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153056760913526968) (lf 8781388847497343172622) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 188431) (lf 1008911880586788928) (lf 188431) (lf 188431)) (node (lf 1144019871287656622) (lf 7822239241346715402292) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587351) (lf 138001863344196) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 8781388851895389683734) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3440975) (lf 9003056033251550101540) (lf 1335435)) (node (lf 11611185293) (lf 7379517368183718068248) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 9298167936022699835476) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 6789068426640514777096) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3408255) (lf 1153051259327840312) (lf 1155085)) (node (lf 9002857885867424759972) (lf 963870381587218460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1062934733740933134) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101521842143284) (lf 140746615881736) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3691175943) (lf 918841537910636588) (lf 1153051262549065832) (lf 3691175943)) (node (lf 1548459) (lf 8265042159511796252716) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 140748495478820) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 8560226076996030562318) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 963882483530252364) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 7896161325630509187124) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1062958374113345606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 8560181045397803286550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3293529) (lf 1153029267886997542) (lf 10000343173)) (node (lf 11745452199) (lf 9298059816646293913624) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 882790748243132424) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590605) (lf 738665111585325064) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 900827138058944536) (lf 1062957271447437380) (lf 11745222791)) (node (lf 101717107957927) (lf 1144024264971190300) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 1130517865612050452) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975260727) (lf 8781388846397831544844) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1677910037) (lf 1144009971319988270) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 675621313871790100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3691372583) (lf 1135024762163740739) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 9298059833138968330294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1130538760359821392) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 1153051257046138902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 1153051258119880742) (lf 4764852231)) (node (lf 3691421747) (lf 819749693805658140) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130537656016338952) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 7231952413996934955016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 95668450738204) (lf 1062958370959065158) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 6715398563727063498796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 891797948437413910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 8781713105571002810380) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155865) (lf 1008913531129298998) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 7527172397661583638574) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1044936279022436408) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 8781478922788425629716) (lf 3162371) (lf 3162371))) (node (node (lf 7046750217) (lf 819738698689249304) (lf 7046750217) (lf 7046750217)) (node (lf 8486466154191170060422) (lf 9298077853035035983936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813)) (node (lf 3522869) (lf 8707691955289546227748) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 8707800041680603316260) (lf 548875)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 9371909869724328706120) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 140754334629998) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3449251) (lf 1153035866164822072) (lf 10268778629)) (node (lf 101716973740197) (lf 864790088797028380) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262753647902734) (lf 738675560569667598) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577896691) (lf 9076689871766028861448) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 117653516083228) (lf 1153051260938453072) (lf 117110136316053)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 936838892849070116) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753864818872) (lf 1153012773601722382) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 532509) (lf 1135012667535679552) (lf 532509) (lf 532509)) (node (lf 12953575609) (lf 7527136372163099492404) (lf 12953575609) (lf 12953575609)) (node (lf 6510288977) (lf 1130533261996294212) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1153051257985663012) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 9297978751853001097240) (lf 15906218125) (lf 15906218125)) (node (lf 936859236700815496) (lf 1130480481410842632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 891820484265033796) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 900825483422728220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1098963530759962638) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1153049057083326472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879251) (lf 1008900885470511148) (lf 1153052362329145452) (lf 118207768879251)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 48933972287513) (lf 882796796832153638) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513900345131228) (lf 1044913185855569934) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 9298122882434240004148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130537660177088582) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 8560226081394077073430) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 8560226090190170095654) (lf 11074117765)) (node (lf 11745419407) (lf 8265060162915189489688) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 9002749773083725561864) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171593) (lf 963877532842246168) (lf 140750642413636) (lf 1171593)) (node (lf 135802505339063) (lf 1135019264605519900) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327672078421) (lf 1130531059751780372) (lf 64327672078421) (lf 64327672078421)) (node (lf 13798732086116386390102) (lf 7231952416195958210572) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825410071) (lf 864790095440904244) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1107976778201088038) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 7305649324896429572116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059360903) (lf 1144031966183538774) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 9371909859828724056118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 138004279394392) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 7674593222366639472676) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 7674728341350577111096) (lf 9597689991)) (node (lf 12282388627) (lf 954857684640038940) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 140754333794312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663150) (lf 8560117987306438590472) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161436819) (lf 100060054863900) (lf 8781695123058330501190) (lf 14161436819)) (node (lf 35737953558581) (lf 7822203208151649861676) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130531059885998102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 6051198666989325418510) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462601) (lf 900825483422728227) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1071957876786708536) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 8707754996888236507156) (lf 3260675) (lf 3260675))) (node (node (lf 7046897673) (lf 954846689523630104) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 9298113881832055013440) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1130537662458789992) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 7305793448880598712356) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1153035864822644772) (lf 1204357)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 630578720528236552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3391869) (lf 1107986671322464312) (lf 900803497552822404)) (node (lf 103916265447589) (lf 963869282075574300) (lf 103916265447589) (lf 103916265447589)) (node (lf 663629) (lf 1130511268139532302) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 8707800026287440527368) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087250813074) (lf 138549404860444) (lf 1071984262045827160) (lf 954862087250813074)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 1108007568553951382) (lf 1044925283906158628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 1153022669206519822) (lf 2089211) (lf 2089211))) (node (node (lf 794689) (lf 1144019866924638272) (lf 794689) (lf 794689)) (node (lf 17248559289) (lf 9298023803242437673012) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 1107993270875504708) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 828744800714293270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7305739406784581795878) (lf 2483101701)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 698140414741495816) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501035) (lf 675614716802023432) (lf 8389501035) (lf 8389501035))) (node (node (lf 112711552835723) (lf 83567380234264) (lf 9076689904751377694788) (lf 112711552835723)) (node (lf 65424767508503) (lf 1008911876090232860) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 698140415546802196) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 1153051256106614792) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145171) (lf 1135014320024813612) (lf 1153055660998295662) (lf 118209782145171)) (node (lf 1466523) (lf 8265096202707324796972) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 936839992360697894) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9335178535360133824700) (lf 8781695092272004923406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 963886881576763476) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 138002668650576) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1062931982679998486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1107976775717814310) (lf 13221798021)) (node (lf 131403384938639) (lf 9298113859841822457880) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 137997836812296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 7305658325498614562824) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026907785) (lf 1134996726496591896) (lf 9076861041537218084932) (lf 14026907785)) (node (lf 100617327796375) (lf 1135023662652096540) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1130534358286712852) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 882782498684698636) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 48932092846103) (lf 1008905283517022260) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 882806692436803640) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 9002749779680795328532) (lf 17249067233) (lf 17249067233))) (node (node (lf 1035923583015338118) (lf 1144037461594194016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 7822320312737077985344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 138004682096728) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 8781397866791225835556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3539313) (lf 1153029269094957112) (lf 10134610055)) (node (lf 1482805) (lf 1144008871808172060) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 882790748511567884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1153022668803866632) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004497941) (lf 107215269134364) (lf 1153055658313941062) (lf 29139004497941)) (node (lf 3825655833) (lf 9371729710346070769708) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 1098963531296833558) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249001705) (lf 9076473702282449567758) (lf 17249001705) (lf 17249001705))) (node (node (lf 101165338640532) (lf 918839882200670272) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341871) (lf 9371900848231422787630) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 140749837656120) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1071938082557329428) (lf 3326211) (lf 3326211))) (node (node (lf 3154485291) (lf 1143997876691763224) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 9371909865326282195008) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 1071986464089030764) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 8781532974780047196196) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1107975676206186532) (lf 1204359)) (node (lf 11611234469) (lf 7896017195049270280216) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 9371954907919625748556) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1152999579059339272) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3506557) (lf 9076843020541638803512) (lf 13624254603)) (node (lf 103915996881045) (lf 864791188308672540) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 85221681332238) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1062924286098604040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 139646432993308) (lf 140753461166168) (lf 1237015)) (node (lf 1007659) (lf 9371810775139363586092) (lf 1007659) (lf 1007659)) (node (lf 53332287348821) (lf 1071946881670430756) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 891790797451083790) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092313) (lf 1135017065582231619) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 9298059832039456702516) (lf 581699) (lf 581699)) (node (lf 140752589668560) (lf 108859906261062) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326231) (lf 8707745990788493377558) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 8707691956389057855526) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 7527172385566955733016) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 6789140484234552836104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 864780748853870616) (lf 8707800059272789360708) (lf 918828891447050372)) (node (lf 65424633159703) (lf 954873077803057180) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 828747553519894548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 8707502790911056789516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026202252887867526) (lf 1008901980485607470) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 9298167914032467279916) (lf 2056347) (lf 2056347)) (node (lf 1007691) (lf 1044926383417786406) (lf 1007691) (lf 1007691)) (node (lf 1720444884832075838) (lf 1153051256509267982) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1026915284114751620) (lf 1135023667417153620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 9298023804341949300790) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1062963869524000848) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 8781695096670051434518) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 9003056034351061729318) (lf 2617319431)) (node (lf 1581231) (lf 9371954879332323426328) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114897932) (lf 1130533257969762312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 8707610875103090622472) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1143997876692082712) (lf 8560226107782356140102) (lf 1204243)) (node (lf 135801968320663) (lf 1144031961552699420) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 140754333892628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 8707800028486463782924) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 7896071250339426730030) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 936849887965347896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050817) (lf 8560036929110215540756) (lf 17249050817) (lf 17249050817))) (node (node (lf 2617548809) (lf 1144052856904466556) (lf 2617548809) (lf 2617548809)) (node (lf 127008023044231) (lf 9371846814931498893376) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 17181139032) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 7305739405685070168100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 8781541992974418231352) (lf 13355901063)) (node (lf 31339638464533) (lf 900815587817930780) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 1657385143260479568) (lf 8560172030501967134728) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 83418980732527781374738436) (lf 112161125400604) (lf 1098992666073038928) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 7822230229749414133804) (lf 4362543129) (lf 4362543129)) (node (lf 65426781003847) (lf 747687708499165220) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985273) (lf 7305649321597894688782) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269907) (lf 963875884313002048) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 9298167915131978907694) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1130512371275055172) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023))) (node (node (lf 7181033515) (lf 7527046284777389129752) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 7822338331533634011208) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1108015261108060268) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 1153030367264423972) (lf 155655)) (node (lf 15772016811) (lf 9371720692151699734552) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 9371900862525073948744) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1130537662861443182) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778631) (lf 3277175) (lf 8707800052675719594040) (lf 10268778631)) (node (lf 93091568025198314593337380) (lf 1135002771930857500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1504246260973486094) (lf 140754333827084) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 891787498916200456) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 116561319460892) (lf 8781713142954398154832) (lf 117110136283283)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419557713690646) (lf 1130511269615927332) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140753999134904) (lf 9002749776382260445198) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 4228046863) (lf 1008911876090257472) (lf 4228046863) (lf 4228046863)) (node (lf 1581121) (lf 7896026217641687826484) (lf 1581121) (lf 1581121)) (node (lf 139653010940118) (lf 1044942876092203076) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 9076536757075279380502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1153049058962374692) (lf 1597579)) (node (lf 15906218149) (lf 7822239225953552613400) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957888517) (lf 3441023) (lf 1153052358839484472) (lf 24740957888517)) (node (lf 9002857885867424759956) (lf 1008906378532012060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 1130533258372415502) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 8707908112678497615880) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 954857689941966892) (lf 9076870068527682142312) (lf 5838921751)) (node (lf 1548443) (lf 9298059827641410191404) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 140754334023716) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719085) (lf 8707800029585975410702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8265096207105371308084) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1130533262130511942) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8781541974282720559126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 891803991590617126) (lf 11074084997)) (node (lf 11745452175) (lf 9371846792941266337816) (lf 11745452175) (lf 11745452175)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 8560027915313891016712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 918841536568459288) (lf 1071964470836396100) (lf 95667109314694)) (node (lf 135802102669491) (lf 954875276826345500) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 85222083985428) (lf 64327135158341) (lf 64327135158341)) (node (lf 65428660084791) (lf 1153011673955860492) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 8707538824106122330132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154436103) (lf 1135024766928781398) (lf 3154436103) (lf 3154436103)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 140751448268880) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 9076870023447705403414) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 1153052357631524902) (lf 2617434119)) (node (lf 12282405043) (lf 864785690750451740) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1107970729612066824) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 7305739390291907379208) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161191059) (lf 95662008287260) (lf 1071965570348023878) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 7084333445201925619756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1130517865746268182) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 9003074034455920082956) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 1135007169977540662) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 8265042160611307880494) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 1130531062167699512) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1153022669609173012) (lf 3187075) (lf 3187075))) (node (node (lf 3825508361) (lf 864774695634042904) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575395639430) (lf 9371864829330008408128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1071984265065775208) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 8781478931584518651940) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 8264925054926368129048) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 9298167929425630068808) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3187075) (lf 1044936275599753272) (lf 13490004101)) (node (lf 101716973740181) (lf 900818886352863260) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 747682759824424974) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1153030365385375752) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 123156241842204) (lf 1153052360450097232) (lf 117110136283269)) (node (lf 12416622745) (lf 8264961094718503436332) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1130517866685792292) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 828740402667782158) (lf 1024123) (lf 1024123))) (node (node (lf 794653) (lf 1135014321366990912) (lf 794653) (lf 794653)) (node (lf 17248559295) (lf 7822284277342989189172) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 1071964473856475204) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260685) (lf 747680007421476886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3391829) (lf 9076870031144286797860) (lf 1089541)) (node (lf 103915460010125) (lf 7379562404179991855128) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 698136016694919176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 8781316786604770230280) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121271134789636) (lf 117660831105059) (lf 8560181070686570725444) (lf 9887797121271134789636)) (node (lf 1499191) (lf 918839882200645660) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 8781713103371979554824) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615582834823) (lf 1008900880973979692) (lf 9076897092324469669996) (lf 100615582834823)) (node (lf 1564827) (lf 9298077842039919706156) (lf 1564827) (lf 1564827)) (node (lf 53332287234073) (lf 1130511269750145062) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513900345131196) (lf 1071934784022446094) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 1144026463994478659) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 9298167918430513791028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1107994370387132486) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 8707800033984021921814) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 8781587019075087368230) (lf 13221601413)) (node (lf 16040452263) (lf 9298077831044803428376) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 1130517864806744072) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1153011673687425032) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026924169) (lf 1008895936929988632) (lf 8707908145663846449220) (lf 14026924169)) (node (lf 101717107859607) (lf 1144026463994478620) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 1062934734143586324) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390070) (lf 7674674273965792755724) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5972893719) (lf 900818892459933748) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 7674584206371291693076) (lf 17249067261) (lf 17249067261))) (node (node (lf 127005875364007) (lf 1135030262339436640) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 129752774836312) (lf 7852564549) (lf 7852564549)) (node (lf 3522861) (lf 747687704002871332) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 882806687940509752) (lf 10134560903)) (node (lf 16308953267) (lf 963864884028997660) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 698139315498287116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630382) (lf 8707691939896383438856) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7748434236364146507923) (lf 105557411520540) (lf 9076843028238220197958) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 7895990184446622285868) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653250196) (lf 1062934734277804054) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001717) (lf 6051207674188580175886) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094446217) (lf 900825489529700416) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 9298077843139431333934) (lf 516151) (lf 516151)) (node (lf 8389369933) (lf 1130534360702631992) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 8707800032884510294036) (lf 3285391) (lf 3285391))) (node (node (lf 1333122668064718884) (lf 963853888912588824) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1108013062084804712) (lf 7986815079) (lf 7986815079)) (node (lf 3440955) (lf 7674728330355460833316) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1044925280483475492) (lf 1335429)) (node (lf 11068532857727317475340) (lf 7084360455804573614104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3416479) (lf 140749837107256) (lf 1006739467)) (node (lf 101716973625493) (lf 1008905279020367900) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 891797947900542990) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 8781587002582412951560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 138546787147804) (lf 1108013059601662040) (lf 7822230218758660702340)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 1108003719927611542) (lf 1130531060825522212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 8781532962685419290638) (lf 2056435) (lf 2056435))) (node (node (lf 4362313753) (lf 963880282359513160) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 9371810779537410097204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095056) (lf 140754334285892) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326229) (lf 8781478923887937257494) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 7674674288259443916838) (lf 4630585349)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 8707538817509052563464) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988677) (lf 107212584484888) (lf 1153030369411907652) (lf 11610988677)) (node (lf 30239992635415) (lf 1135012667535654940) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 1153052355618258952) (lf 16443547829) (lf 16443547829))) (node (node (lf 819738705199775878) (lf 810743601377476654) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056371) (lf 9298113870836938735660) (lf 2056371) (lf 2056371)) (node (lf 12691792317210304249880) (lf 1130517866820010022) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 1008922871206674499) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 7822284278442500816950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1044949473161969744) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1071939182068957206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3375457) (lf 140748629147686) (lf 1105927)) (node (lf 8781505959233624260750) (lf 8265105198911463276568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 1044920334828765192) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 1712269) (lf 1134990677303123992) (lf 1153051260133146692) (lf 1712269)) (node (lf 135801968418983) (lf 1144030862041055260) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1098963531162615828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8707745985290935238668) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 1008913530995081268) (lf 1677893641) (lf 1677893641)) (node (lf 12953559221) (lf 7379562416274619760686) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1130511270958104632) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 1153011674492731412) (lf 17249067201) (lf 17249067201))) (node (node (lf 1035927981061849222) (lf 1144037459110920259) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 134150821412952) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 9002758795676143108132) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 891813887195267128) (lf 11208351879)) (node (lf 31339638579237) (lf 810743593928343580) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 7305793433487435923464) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 109962102112284) (lf 1044949469739286608) (lf 46731190542357)) (node (lf 4362543157) (lf 6715425585324827770924) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 1107970730551590934) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001657) (lf 6125057700878335901710) (lf 17249001657) (lf 17249001657))) (node (node (lf 828746454143238280) (lf 918841539252813888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1040447) (lf 8265105211006091182126) (lf 1040447) (lf 1040447)) (node (lf 15101305037) (lf 140749837393976) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8781695095570539806740) (lf 3350935) (lf 3350935))) (node (node (lf 3020251147) (lf 6420241640352802766872) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 9298167925027583557696) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 1153029267752779812) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 140748494929956) (lf 1335431)) (node (lf 11611234445) (lf 8264952076524132401176) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614601) (lf 9372081008709192351820) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 5534689829625983565832) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 3539325) (lf 1153049060304551992) (lf 11476787339)) (node (lf 134702859460757) (lf 900819985864507420) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 137998239465486) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 1071931485487562760) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 139651063988252) (lf 140753863868504) (lf 3691192343)) (node (lf 11585104751533025017898) (lf 7527172396562072010796) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 48934106603593) (lf 1071946879522947108) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050675347516) (lf 8560181040999756775438) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 1144024264971190339) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 140752589652176) (lf 138001997561926) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375389) (lf 8781532967083465801750) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 8781478932684030279718) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 7822320290746845429784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 1130494775062216712) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 7231862342004387381256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 864774695835664408) (lf 8781587035567761784900) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 963880277192015900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1130504671472320532) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 7305649320498383061004) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870386017198214) (lf 1008913530592428078) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 9371954890327439704108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1558312547454173258) (lf 1130531060959739942) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 14093884496544902529086) (lf 9003083042754686468110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1026919682161262724) (lf 1144030862041055299) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 9371810780636921724982) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1130533262801600592) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9076843001849941131286) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1153049059096592422) (lf 4764803079)) (node (lf 1581229) (lf 9372080980121890029592) (lf 1581229) (lf 1581229)) (node (lf 130306155323595) (lf 1071941932593037320) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 8781397851398063046664) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 94568939094044) (lf 8707800060372300988486) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135030259721961500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 738675561106538518) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 1153035863212032012) (lf 17114783959) (lf 17114783959))) (node (node (lf 48932092846101) (lf 864791188510081078) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 8265006131814288850990) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1130517868027969592) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 9002758786880050085908) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7046750245) (lf 774702701744455704) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575462789314) (lf 7822338327135587500096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 17180876888) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 9076689898154307928120) (lf 13356032135)) (node (lf 64325255864357) (lf 918829986595848220) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 202317522370640) (lf 8707745983091911983112) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 83418980840614172431630340) (lf 112155286855708) (lf 1107999865461997648) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 7896017206044386557996) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130494776941264932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 7674584203072756809742) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269899) (lf 963875879145463872) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9371954891426951331886) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1130517868833275972) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 7305649325995941199894) (lf 3514795) (lf 3514795))) (node (node (lf 11745468587) (lf 7822194189957278826520) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 9298077857433082495048) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 1130538762238869612) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8707755005684329529380) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p32407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212943cff9250e181c944cfcd03c249da943d277250b07847e69273835249cc0ea528380be0e7427c83d51016203c44788690f061e6c940c085000604a293fd0110df6405293ec6290ca149ee16881d6a4f318a433551cd82d6473293bcfdf19b31c0480a46d59fde10641f146d199b220022d1c6d50b461b4293ac037241949ce934824d24e3403c2418efea4df181c8ec526ba4d6404a936c39d0bf613dc1ea526b8dea4052934c24f23a5499e12781d4a4cb3e04931c1851dfd08a6114821f067d498614d8116a4bf01b477f806f030a3e0292ec54d08d9496e241900ea4b30b4c8095257834217cc2d2520d8736173c26783b48a330e9420d920c8a2f145c2a58518a4ab01fc8d6525389621452928c4d1076919be1d1866ea49f054c27c8a40a49b17ec27f83d485cf183c03983e485cb0b9419582e6a49700540088136a493004409c43df874a0f7a923c8690f350ab603c83e285530ab419182a8a48b15d4921c5810b2d463e03f918e8d9b169436688631122220a920d241172a0d4c57c524186920d0c1a28b02827f151c2a083810e9104ee09f801d0275475637091d4a47f069c02681b8a47b0bec17782f7144548ee07181108cab15d42cb46538caa16a4329523991361f2e43887ca8f9f1ff43e7523783ea08fa91ac5e7038148ce26f855c912b08fc44a88970fa50b3637e859c858f0b34163833ea4630dfc16f522f81c604e2916c5a70b5219a2915c5df08d61952914c819112e208a912c23f229f1c448a747c7a44a1f1a913c5df2301482e18f920b1125489644b88a4a4471d842ce459f874615d42bb83cc8b3b167c2a0859c8fe722b418f87fd0fe54886161921f914e1fa644687e890f320344488878851f0a3c088521d83560804016521b803e170a90cc60d0cd5485e1ce806b07a91ee63dc887d90d221f290ac267067d484e0298112a42306a430685c299b322443c2427d9ae209f466c520f913220c64468830a2831c3c8a0520d80920f2a349c5c30e2e1a4c2ae520b91461faa8c4c19f231206ca904c3670715481e1a4871ea40b0e6c1d95203911e202a900c19313c147fe2a4855b08dd47f6556819113d11c7e387871e8e3b1c3c38e51fb8e1e0d3c38f468f8e2e1a3a8fcc39b0b9210041d9468f8d1e15728fbc0e3022547d62bd83b908dd47b638a85850dd61d22399c3530c7a1c8a08dc71506fa160c3ac87490c120d642bc87330c52046a22ec58323d9115e22b853908b947ce2b085290b1d47c6389857d0d621cd28f7c56f0c6e45028f6c7150eb247ae1be874a8f5f1dec3d751e98afe1cca887c49b0cb6443a08dc7130e621ccc34685dd0b85045608a80150235002e0058003089a02aa8f3c1a7008e179414c81be8ed7014c1e34769801e1dac3b451e380fa478a8f2c7150dae1d242a58696a37344e442b4001801200048dc51e3874a143c30783e6a3c30e0c3a651df8bb20f128eec5db0c41476e8db8786a3b306a416781d6a3af0c2438551d587021d1a8e9c1a90c0e07528e8c57b08e5473e35c87089087099c170476f8ede210c29951cd81c604f23a6c7150e99472e1d181a700aa00b28e4c4bf0a6521fe20c91be8f27177c23483cc800f001c00087928ee71dcc43f4ca9995632a42ae51c78bce01541e451c590aa201a3c9c0ff0f2614ca8e1c4f10a65470620e91bf8c0a46d23dec4d1147d1e5e072833e8eef1ddc3de40fd908e03f43bb8796a37b05fc05151bb8496091419f51b98a6646141da51b790d2210a1f0c3a507c146d61d283e2a35b0e948d651b38ae6159c59e51b1804605028d7c487229b1df43d8473d8e22196c245873d104f453441351ad8c260f8a8d5c61103ad46a60748136a34f038c09b51a58946165a8d1c105021600b28d0c3a507cd467e1d2861307cd07660d4861303b146762bb84a308dd466e3aa87570e9e2fda8ccc63304292216401878d910a1e328cbc5c90b9a1a0a410c8a310414656402879590d21e528c1c57915991f962bb846e8f27460c3c947818f021f928c9c7130e6546464488800a31f184c0eb4835914620d23bec77d104d463644b87c6a31744f442c483d90be20f23bdc77b1071462640388550f75461e29991859002460e44888408f4f16943d387fe8e8f1c543a351818c52193a450c8a10cfd45fe3ef888d113145f62d385a90ccd45ee3bf889ca2f321ac3404779912a18e43bc886d0d0545de32d87390d02228645088a310d545d68af8639113619fc437c77d10dd457e1a8915ea2e744e444947398e22196c39c517185d20ccc12b516f835606b419f47bf8f7e223c3ff516d8e260d7c3258734a2ab1c3c8aa515786ca455a3d0c8970f4145ae8ac838a8fbb225c3ee5169874e0ea42ae5167895e141289fd13f0d0545961d2860b22c701f41f151618c7208628afc5730c721c8a8adc26722b545761a483471585456e0ff835b067d456689e87f8a2af099416151558ae61c828a9c10d02f519be2f183ca8cdb19b42d8866ea2a322b41c587fb8f021fea3ecc7810fb12186388873c8ecf1d9c43085a4a29f451c39e514d90e222a28a5c12f02f1452611f914791521f5643887d48fa3228c3e8514581c600b28a1c4b109d1450633f8723227f21b489ec89711291eae45187aaa27722ac3d9c85f0f6544e645188a0a26f14e424447a7911e21823bfc77f0f4d) (ReplayFast.packedGroup 6 0x11403783b31ff240241fc927f0ed2050c2f8839d03c63f7c92c83d51016223c41f91f7097e064c2985299a012053c3b4515b86fe456a93fcfcd0ed24a6c7a792bd000601c40a1929924fe3e0295ec769252f4a5c7ef52bb8c1a199a94dd29b0ed14a96038879ca2c719b4807476980061da48b1816925494a8e0668efea2c7458c948cf812546000a8b1d16307663fe480483f900061da402285f1073a01bc071925907aa202c447883f0a6612fc08b8303234d49ee2a18510a2c7458c0018fcd00e21da493d92a524ff0b3c8d3527b80061da4952800300e201141d98617012a0b74215870909c647da931c2c5067d493e0c080aa8ed33fe480487691e9e493c80986f72029493e1d983f909ee49b4405888f107e14cc269927aa35716148f051638766390e0f18fde8ed33fe48048fdf07661da43cdc1e31f991da61d983f91e9e17c41ce8003035201c43b490130c22390c7c084f907aa203c434879b25224ae2721cf4f0ed2404c001807105b91da61d983f9000613dc936880d10162244447878b107e14cc25f84d309a240447f785e3074601241e684430006034c0668ec11dfe00e40c0809701550b760d482dd235504a63b4880c80070ecc72181ed1fbe000c02f91631ff1000e1d98e4303ca3f340d481ed1fbe000c805807f0c263e0495d81d480070ecc7fc8e4303ca3f340d481ed1fbe000c93f8f808007390c0a583b31c8607947e6926307663fe42f8839d1c860ff492784f107aa203c434879b03ca3f340d492bd000604a295ece4307663fe42f8839d07fa493c27883d524e3202c44787830109493e1d98e431ff207947e681a903da3f7c93f83b31c8607947e68f81249e498e03b9262a4cb06a4168861103a5493e7c083b31c863fe41fe81e51f9a06a40f68fdf0c2e4024219924f06120744126926483af06a40eb81d5058a46ea094c129055e49c23cec1a90f3920be44b882ea4a30e6c2e49250a5770934931525b873a496a347c68f0aba03ac25e523380fe467a270c4e124654ace26a92af87360ed293fc2cf00f649c60e8824d049e49c2805c1a9201549ee80886fd2029496e27c83d4a2c701748b181a91f9920e629f8839111a21328b1c05d00b63f347c0900b859e463a445c07923411e76308927a8767496c1d983e9201618141d2916324fe402c37f90110df2404c34392b30bfa402492d83b307d2019c27d82bd0da6222c3fa879d25723d3c9578e4300e63362957d00b2012496c30283b307d2101c95752b981be05240944cd982de33628b1d1631f01143e1d2807d0a1e0f92959d00b24b618141d283b307d24acc7e652b78af613a295ac60507c70e941f1527fa4b6402c30283b307d20e9493f83e380e60f8a93fd2b524fe3f3295ad00b24b618141d283b307d24ace03f83e2a563180431052afa55a3fba92dcff907660fa4805900907f60fb47218fef0bb2033477f86210c02496a956c5d90c414a862e784d50d454a0601180c699b3011404a47eb91461fac18f43b3a0160ecc02b8cd900fe01f40398fcd1f02390c95086f90dfe4024809901102a60af42fe84fb0d0e1b4c443888b10d21fd43c3879d25014a8603f8fcd00e649fe72181e11fbd497e06f814909a200fc07f4cd9a0160ecc66c925ea4d705742698532845308a406d525fa4be3f7c72192a11fbe01ec7c08ff92012390c93f926aa557175493e52a183c23f32941c5b90cd549fe15a928289df0e6c0af884487670ecc721900b09de49ce1d2860508420f8a51fc1a9231d266637382e4902305a404a44ef8766390c8058cd91ff2204430e92731f9a402493f8fde89d713ac2a184ee908b134401f8533108221144488855100222241da85a10da520467fc92a513323f7c8048a3f1f9a02540228f4f02be4a843788811202528fe8048ff90352181c0eb809505ba012402290131fde3d3c27b84d102be28fc52084b109ce150428852a98daa1a8a4cccfdf201226647e6927fa4d620462ff806b09ee0acc408926c933340241ce81a90c0e075c0ea82af05ba04ac09990130bf613dc40883d500ca3bfc0498999011a030c01648119022215444486d30d0e49fa953c0df09a204a4299879d0fea211a952cf812547033493152a19e9e3f7c80882a90502286294fc6e70a2d4a760ad8f4ea537056c8045299829e402292cc4f109ee496409e43cb87460f2a94bc16520114a562d4866aa50f20042688891108214da3d3c6250f4d4a1640392870b4549de12691d290ff16d42db802c8767402c1d9887f24ee403243fc5cb20221bfc8048fdf03c23f34303887f250a3fe2949c13302f14a4615781d68daf1b5c2e1528f80be49b21d9c3b320154a3620c862087670ecc93bd28d24ed4a0e0a985fb25054a362ea81e11f9a06a430381d5049a188477f80592012059c9428ff908324a3c7f7528989e20f9a431c89110c61692943c85511111dce0d481d687670ecc94446d58ee6201a1d9d287251a404c30283a5201a06a40eb82af201221fc7ef91d91f0213ec1d986d490ff18140d481d502ce093477f8059251e21fc7f7528f806e02143c288911002483493f528d8c0a0e9437c8fdf03c23f340d481d70f331b9c1f343b382a6016c1cd8037010a1e143c18891111e20043cc920d07660ed4094901108a212fc26880dd1d823d3c025829b02314a2e90686d18da2)) (q (ReplayFast.packedGroup 6 0x182c7ea4ff588fe468430590229fbf11fc8d0860b1fe93f3601e8fde981311f40004a418b9e4aba446d161111a3bbc7e68c09202a3bf48f78a411ddd47be0a78f009483290427c8f00a3db01248f5c5d9079147a623e8fca9ffb17cc2ff8ffca2d3099c1524c09a02a458477e888d1dde3c0427c91691f9a00042c68c090b3a22447a75169a02a3f340a1888d000245847778f0322d23c0280ec4ff20393e1e7c184f71f0d477e1ea91d9901e46dc29a51c784da03ba8c7c6ff09d1460e2a68596a2eb01c44f8517188fa3fea8b6c4f909f640128b4cefd00d213e42f883d5101e46dc2c68534a2c70c241725161a02a2234000847d22bf06147bf51579d7e06047a651558b1a3fea800c47f08fa4002337c4e30cdd405603983e0a02701cc4385011887a46f2807cd091a161572806c37f22e140268c883b09ff317543104fef80de04e2446c88d002a01bc09c808d111b01bc1f0888d000202540b68ef908fa3f727efc44d23f1300e2ef83c8912f0dfc17048918c0218843aa917c911b01bc1f0809502d2223400080d31122300c2ce86fb0eaa225c7a78ec1a2fa4ac244bc2eb05523d3475f88972005300e7608f4f08fa4ac47808eed0bb2175c2c68efb09d613446014ec19ff63d3475f858d03022b02448c3e1000222444f88ec091230004448847d1dee078c78148919f96078c7fe488d8002223444885d925623b027e6c49900013e063aa859c9d833b047a7c47d08f63c1277fc88d00013b0677e847f200122364468ffb07ea405a721c54b09d127c612788a38c1a075244bc18105022a3a448c8911ff60fac7f8489187fe0fcc7f6400f8f2a003a447ca37031a27c2446c40b07e63ff2443c61307c921c630283e48d1f45a4347486982924a9a433c70f23dd219638791748e7b126c39e485f86a645821d9c3a3076521761ce924c851f039414747338e1e1cca08dc11b08b91c9638787248367067c0d943af87360eba1d8c39b07610ede1cd83b690ab0bb48ab41cb8342072a1eac39d07a91cfe388873e8e771c4439d48538e1e457a390c70f0e411c8e38787228ffb10147c047b58ffa1ed23d4c7fd0f511fc642f87f09053217c42e481d90be20a23fac85f10391dd63fa87748f131fd43c4477190aa1dc240dc87110351f0e43887c28fbf22343ef47ef912e1fba3b6c8970ed9206644b88189093228c42447e791461f9a428c869110d1e2e448878a8ecb223c3b245a590ce1692427c8650b4914fe429853e909b213429f484b909e14fa424c8490a7d1fc6428853e8fdf212c29f431f8fde0c7a3f6c7f1063d1db63f6831e801f1db400747658eca003a3b8c771001d1dd63ba800e9a1f182c1ef42e7874a0b9a686c3fb251d0ab61d282ac9113069c91a48458e2647a23b5c3a30ed5201e38a91ea8f270e8c3c948018746477a3cdc07b23b11da62bb918281df05f407746978e2e1a5a105c1ab04151d1638a87448e931c543a4474b8e2a1d2a0eac1a903a9074e0d481d288830e9c22041c1834e07020dfc1a7037d06ee0d381ba837b069c0de41d1835207421e3c3a3078d0f361d183cc8c631c6431847318e261cc2397c7130e5d1cb6389872c87cb0e941f24273835a09ca25ec3a9097906e60d381b88e6b1c4c39a472986aa45521e4c3a307910f161d183c485bb01ec16e450f8c1e143a363c07b24dd1a3603b927688cf0e048f641d980fe07621f3c3a3238d0ed62bf916c80cb01940358ef68767119c1e440a386660cb4170400180023fe43b4806524ad000e01685b503a9000600092910006402c94b400380064a8c9488fcd0006028c20d8fef20120fa4000814300de018c0ad8f4f076a0abc8d340a38002000c948806f201205947ef8cd9253900060008003252201bc8d6800120120ecc0518fde87671e6c1d940a380064a440b6806f0766025466c804900863d3c7f78ec1080a06044f44001800600047e686130d1a4a4403783a5008a06a4071802d23c60f9c28688011a1a343c363918f03aa403c16a820523c2034c12e91bb014615142cb83b30ce2405480687290ec5200694480028d8f06a4001929100de499a346c003201200047e686130766106c7f783e9074a4a440378f4f09a23e044008891108249422d1c68d0dd900061d986c70006106c7f785c920120fa49489299108a011407183b5253613c400084bf099e045c808829b1c850ed6001929123c6404c94c83b30be606840f18fdf019a034c77f8ec1007a4a6c27883b5100e21543e088890396168c11a82370e6e458a1dad29101c6000c02283b30b920e6c1da529b80064a44037922e908b0ecc2f981a10d8e000c20d8fef20120fa47a78f81100e21543e088450396018c92b4845874a000c948806f0d8e402420d8fef07d20e6c8f19013076617cc7a7884509e20f9c305900f046e495e94d8efe8d8f0abc3638a3f1f990a4e149833e8d8f4a643638f4f055e000c948806f234d1b1e94891e320260fa4001900908363fbc1d985c907360e9403784d11f02201c400885511222194420853309e21b1c1f392570c161964807529b819a000a94cc3b32522000c0b68e42a51301c40d4824d03a9498690691850a6d0ed61da920d097e4984808527f80e6468292cc60f23691e661d28798a4a34a242994f81807e4942405c60b23691da63b49009253a4a647c080e30006) (ReplayFast.packedGroup 6 0x14486a8f79052a418c0558eb300ba44640ae80850f0a464490686ff225d0ab620e82ac852b1a3479d84831e0243c20ebc02f002202ac75981eb2056015402890d51ef2075c8aa90f083af17240558eb3081207ac81581ed214607948318dff1bfa456c80586131e763f0c0eb8059028e088c14a808503761e142f29191256644ba117d12b01563acc6ff8dfd045e3ba43c7901b2056457c89181e503da0ff483190a3230a43c28afd01b2056176c88c83e901563acc1fd90f122171814310501b81563acc1f481eb03ba448c831901b21e201fc8df501b81563acc1fd91188f1f02ac759910b2036448c3c7902b03ba079c83190a30d8e052c7e1478f81563acc6ff8dfd0bb606fc8af8fc30f1e418c0f0917121451e3e03d878ea2e302ac75982971ef2057488c515f81563acc0a8814721460a5c7bc501b81563acc6ff8dfd03ca07b40f59063214640ac80d917103ae169c0df81bd051a08748dd833f05920742885c0ab1d6600c46ff8dfd22aa43c48af8f3b00b202143c2878b2216448c0f281ed03d6418c851902b230b01fc30981d722e3088c14a81b8a21702ac7598097221640ac0ee906300fe3c0623f8f00a21718140558eb30062176c0de820d015a110c8b690d5089a442c20e8620a2db10641e4515f81563acc8ad91230d1a418c0f090a322671c04899515b80f202ac75981e520c609348abc61303a9455623d910b0906034479d502f837e06f414a8885843a0cfa117c0ab1d6608bc81581dd20c607ac891868d1e76079c85186c7110940761f48620845f02ac759902f214608bc83181e5203940be0558eb303da407689182251f0d08be6ff8dfd045d406e03f807721e2120c79d422f845e08940de923f0b4e16a414681d72376006c0e9820b05920cfa117c295045d40160388094a00717940df500184ce0dfc1714ffd8a8214527fac5a723693f7e05d84709fbb04348a14fd5825a03ba7e5c06f02da02527c3c5db03793d3e2a585969e0347048854efd89a24aba77cc6b909d508be11781b88f1f181c2ed877303aa06fc8ad81bc8a6b179c0df44778fe61cfa14dc5e7037902ae06c80cd1e76442c77c80cd1e7622140668f3b1e02036488580d31dd2446477e8f7902b606042c6847d21e201bc23b80ab0f1e46dc4f4816d2146078c29a912309e221c2055cefd1ef2034c7748039019a3cec04b818101b2442c14d80ab21aa110c1f391ed2056077c8914f4d844a06f2784c83f09f21dbe3b7880e8253037c04b8039073a04a441f4f07808e06e2780cf0101b2442a781c03f0736037c007925e9e030fa488c840b07e6448c95a90f09dfb033479d80451dfa3f0c0b48f0121e2036423e910a9e0301bc06c809508ef442c0668f3b07d2106c210912308ee3be277ec0cd030a3cea77dc07324e53be6831917508fe44aa080c8050f2a06040804477a216435423b9118910b06147e1447783be078c81590a3008e40bc7bc829701a603340dc8ee91e76083401e8097089a3f3444280ac88e311c42a28476914700fc781425584aa228a428cf8709f2407241fc06924b51b4e35385c287631a1c90686d310a22012005c83f07623bf4005800122ea3d3a77bc26705453bb630881d49d8b1ae435b83cc9d7f138c1e64ebb8b62193204dc62f0136082a604c6f50b3922368b68f7e907f0004005807113e240041d8c00b00e2467a07ec6b909c90196300927880172234005842101fa3bdc77e80650bfe22342108efd1e020fa400083b11dde13e475f8ef907a90ec6000888d1e0216342138efb08423bf41f4806f107e034c75d803d089a3f5403783b109a23b121d8c537230a0ec241fc14302d23bb401f84d10a6e210441f9191240648349368f070de23c2207ec88d0016108407e8c091f9503f660480fc9e0713441d84ebf8b1a053c29a429b807e025c226924e81fb018c0d0888d0016109c21083e900023fec7f6808f0126022406991551d7e025c01e844d01fa48bc7bf814f1e9a0a6c9068f030dfe400a7a6c03d07361ffc4028765236e14dc06e84bf02253c0e7ee8f7f200a0b948b0429ba41a1bc480140fd9d7e00f47a6915709a202ac44283b0801703f478080fd001645c400040fd80160a6c77b8f031dfa3ff4032888d07d200042c680fd1dde053c27c91de9df346dc40740fd80de00042c6888d07d2078c77c816d01a63aec07e8fd582b63b169178eec81fb03f47848869a4da13dc8ec40fd85a6473409e86f31dda037478380390302134c07e429b801600048f4800b1ffa0a6a3e0c5790e590a6e14d800108fa457c03780d3245e11f475f809722ae3d340ad8039116a018c0d080c1027204ec06e82af0ee21f040e5429b81262232005c00100e6002c7ea8ef6801701cc000800b1e0619d48fc8f04801701cc00091ef001611fc8d0860b2035002e446807307d200047ef8869001611fc8d0860b030a3e12005c073245e002a079c29b09c9002e03980d30736018c0d0847f1fea46843058f531d8a00fc3fe80970ffe200c3b2878d001603cc24d9234a05f16340ad923490d3223403983e9000205b40b7806308fe4684307860b1ea63e1481782bd09f621a207ec0fd0a6d3f7e446841b00e63f7c0005235a50e1ff28fcc60b234147be039800108fe3fd48d0860b03c63f9a8b0c155056a13ec51450238aee11b27eac47f2342))) (q (q (ReplayFast.packedGroup 6 0x2b0c8ae825b10ce197c53e52d38d721acc561915d22d64b4a979c0b100590e260c6838906b64c2c55e88f711f64c549798109020615142bb857915864b4c44987ab261a021c016921d016203348de530d91ee23ec1b48179023a062405f930d005a487405891bca61b04bc1798a9ea5e70d6c9858abd262a0424081931511ee23ec1b492f305e61c3c2b58a9f0e42224c44c87ab10624c340bc811d025e04cc0c4802d243a2afc05f80b1095e46f421b8848a61b03c447b88fb010e05a4016921d01624c3442484ad095e2afc2c086e70a294c3621b853b087246f426e8abb019e4c3298ac8f711f60da40bd8175010e023408e92f305e61c3c2b58a9f0e4204ac0998893005a487455f87ab016212bc0c48849017e10dc8de530b821a0bcc54f86b904ce0a9a974c18d04be4b2498582f7157a0da497493138d624bda988c4a70176192c96d530f8a9a11ca974cabd0aea0d0c56192e91576129c05d859d0b2e1d542a68ac508e6196c319886122e61c7a974c3430ade4ba2986c3ab08dd4c2e1a1818d04be4b241b482f725e615ac974530988de4c1e2ef83ca90671fc444e47818f0220ca982c11d05c94c061a492e9a2d61c82144c25f05124b225c5c26525fd0a2612f91fd17160634974828904ca0c3c5474289861e0a2297dc38b22b21c8a144cb8b031a4ba41b7828925e72b0c1af875b0af216748c98599091e18cc2c18ac50587196c450428986de0bac1a482c305121bf42ce838b094e1fe455d913d259f18dc38f428986922a3c1c587f90fba44f4144871f0e4203c431986370abe15ac55d8abd094e02ec274855308e50b0e1a4836f151e1a7455e838b0fee44e43f382c31d671d549758ac4858715d41b7926f25062afc2c18127158a1b2c1614b8ba5d20bac12f92cf145e0c3c5c592c91d661a6497b8bdb25e62ab297bc35f0eb615e439852f3869a1a64132869d0ae62f542ba92c709ca0eac979848f094e2f4c31b84390e46495e92b8452a5e715d41b78597248a160c5eb8bdd024e1cee36582c3243e1cea963c70f0a964bcc2cb8893094e4b1c3914eb385d60c3c5c5826525923acc1a0835f17b62ab4387857322fe03c407d8bd50aea1c84449889b10364bcc97d4eb385d60c3c5c5826525924c045ed875b0af21674398926f0b32129c3588bd70b062f4c5ea84af17ba2ab42b8843925ee1c441a688491d654c06175830f17160994964870f069e4c045ea8575155a15cc390917f113603c440d92fb25e6224a97dc57509d2139c37e83ab25f61672981c43908a54c0613292f70ad645fa97fc69d22fd4bf608684e88ea3160c3a88598a5f7123c2538bd308724be631b8452a5ef03ec556517f869e45fc39052f58c1a074a979c4ad0a9621242cb843925db129c5e952e984be47f497692e8a5e3160c2cb52ef896a03ba145c8330f020a2a976c18d06122a7a975c65b10c14b269648aad032a2b02974c30917654b9e15f818504714b961be8583072e1bcc3a4471da27e1c72971c4b10a254b86607818f15852f0e5e1818f153d0b060e282c0a5bf15e493752dd8872122296dd18308e54b6608682a6a5af0afc0c28240a5ab197445052d38e3e1c8431b856b17f94b4644e88290b1d4b3e0a1825f23f94b360608188a59701f48d348a1914221828a6d14d091147f68fe818d031628ba964c18f031a2f62963c63717a54b1631c8853258748e410a52c184ca07143f687d5047511de38886cb04ca11da95fc379060e0e5a95ec60f07bd4ad64138484a56710e495352af8cc221828d7c12707a246bc0c45281a50212228bfd17f05114a9e430882709114a8e25884e4a53b02940c1529b8d661cc222bc0a908ad4a663588730a52f1b2c39d52918ec24a0a947c54b09c949be2c0859888af0eb4946926f08ad4a361a5856901524a1e07d8182a50715d42cc441587a21052940d14d031149de30381d2a4e71f64415526f90361e92933c83d1155496e30783e2a4af1fd444e4f2d9e5a06147d952519136206c22c524f89ca0eac229524d89d2139491ac05318053da60c08f68a3df01440dc4ec39c323b0c0f38ed0a3d3176c0dd51df837606e42d3801103a9476603e83e0a39b0c4406c8178a30f0de41828396a30b05a4917517182be134401f9187255d45b62ed915f808e06f2809c4212025451603a9144a2b7039c016515580ea4a040a05123869609941b681f521471db43e9823ea0c7160c3a44a4189aa290212ac07704a93ace3ed828883af16cc94140ab83ae418c0558eb32246078485151338066101c77e512f8bca06ea895c5d92519448e899912b224543c62f390f0a257075c83180ab03ca3aca79dc0511e7540be02885e5054206fa815c8370a0137fe02783c68a1b14348d042c58bce01541e641d783ae093c306929503ae093c30681d50022074c0558eb31bfe37f4895912303da07ac851902b05920b14817512b81563acc0eb8dff1bfa44cc85181e7205606f40df8223043a099c19f83810cd912f607384bca2330a640df50f180aa0f2a86ac4170765406e2ec8423076519be029866e8767013c1d94fc388b2206c4254f798bb245b279dc5db1e030a5c0df4ee980fa46fa156c60505591e3e2118620852b10ec318422f84ce0b8a0ebd12b045e075c891915f03ae448c017801101563acc14a906303ba078481590a300aa) (ReplayFast.packedGroup 6 0x60c21c88490992116a5eec18d16222f742b880a9087218ec24a84592702205a5eec18d17a6129c5ee937517b54e0e05280da97bb06342538b1110a6224c89c85970b06493c5ee4a7d82360a2453e5381a272493c99a8bdca6ff12bc424537d90661c8a9bdc02d0b7a11025cdc6eb17354dce2608848a6e304c40bc53178c763ace24a932694fb2ab4534836914fa15e43ad93350b3a2b1424784a726e129f65568a69068a0da4561863914fa1c7c39186990abe4c5c99a8a8f05ee4dca53ec893113644e44378eb3091e19fc32b92eb0cbe2b1453e93798b061d549bbc3830e954dd63ad859ca6e706345348a8f158a0d2c986c36926194dc655d865b0c7622829b7c661047d4db61be875926b94d462bc9350a29319848a4873ea6d718440e9536986224d9e3ae8396a5cb1d641ac857925ca1cc29b2c3590ebe461a9b1c35923254d860d88284a44b0ddc912534b86ee1b2c9a5535d86ae0c2c1cb532380ee074210cc1f50c7602a410c52e183ea071411d514f83ea030411f4c11a64622625e1c65d15d12e6e09982e295d30ddc43049e9894e1672403c37d0ea60e5a18fc585100d046e18f8289023627a43ae875718224d74574924f114a44f497086390e46214c2b28ac095d30d4c1a88ac293d30c4412e914f06fa0e5c191834106b20d5c9ae8ae906e607d49b08c0f17361c3c31c81b1264a085413287c517861f4437082e1038627a29b0c18f15862a3c2b2863903624b0c391514f84ba453c57452818c6e127c45051cd8c7647328a7c37318224d740fa9281230e453c5e1535f8bc206f29acc57326b14a061a0835906ae4a029aecb25031e29a2608cac5031e3042940c1f506e61974940818f158615949acc639267e1c8a940cac11736303c0d892c4a39b127c96a4ae996ce063c53e411b863e0a2408d48c583620bbc7f3411b918a1d7c2ce88c50af20d643af91930e6217748c384a70ca216e42dd85bd0b62046c310831124de1bb438548c586221d849ac825d0b3a123c8e684a701a2036408e865302f603c44628b1f15d22d961b9865f0872030494048c5918a2d9453e927386e607d432f843901823af611f927309112d9631d80a916ca3af40608b6896cb0d442b986391da238640c187a50f96079c10d48c596ca0dcc0fa88c4a6b70d44946869d0f52227c99c53598ec24d5e06b859ca6a31d7c8c9534d8ade1c8a9a5c1270e7e44ee89d8188a64b1fac3e28214a5cf0d4c2b28a478c72290e1bb9324918b030432f88c494170c341cb49e9818208e247dc07b03a123169a5823e863f0a2418f47ed8bc206ea18fc9e90ec209749a892bf148e4d34175830d0fda0994462818b14d223ec47b8a7d069607d40e2831f25ce1c4408d8ac4918b27a43b08a47061a1fb49a892bf269a0dbc12e89fb11862314505834b02364b9a4f4d35713d2063c52153578316064c5604a47a6a2097495f8397269a0d8c1be8a0b031629a453e93571589282e4fd8a0b148e4d5e0fa914f838a19748a7823aa6a309741a0835906ae1fb49a889fb141627a45229355836207d496253538dc21d229a8c7ed031629a45618a7d269f06c41b981f50c7208543e287d10182197c11f52e785de4b9a9a6ca2503162a7a973c265269a062c4fd8a0b25ce29129a6ca69158629f4973c70f03ea071418f47ed9432062c547431f86de0c7c3f687e90faa4b9a9a5c18926931ecc3eb517ba67245ec0c153478aea49ba9a2c1b1042a0c6c143534390a6224c89c934186e24baa99fc1f51126226c3e887cb10de08ec10a81df0cf54cf60dd85e50bc21cd299dc1f504314ce631e856f0e494cde31c9326a66b160c3aa8598a66715bc399533189560002997c829265b126c2c7532b88721162994c5810b354a6e3ad929aa64f0dac16153258e464c2c44953239062136a990c1cd24614c561a7869d0e410e2632e88668513097c1448388a58f224c8aed139249d2f5e21c884887132ab4964838922ba2f6c38783550ae61c8444988212272493c98a8bdd0eaa4b1c2c1928317ad4b1e256924f17ba160496386df079e144298ad139249e21245ee84390b062f4c97bc4a725e715dc2cb52ed816e4bca963d2c7091e12542cb857717a54b1e29d84870182096c5ab515d8af24c443a88bd317ba15c421c8711249e22943f7857925ee1d6c358926f17af2f542578bd6871345745ed83550ae60e24319863725d22f4a1c4c70f0e46224c44d91391036493c5ee8583071215dc2ba8bd317aa125421c8849098e114a1c4c7231136206c449870f258e165c1c492eca49f0ddc97543898d32125421c884908a60eac1c4515d8d320d7c2bc93110ea21cd45e98bdd0c6612541bb82c28713131c2728bd485130a2412f818d23fa4b241c4869922ba2a3c92792f71585493e1a186990d3a2af498a93210aea1c3c24784a7157615bc21c87231126226c424881b095a493a990c3691d664c7e456931d8ff64c6e1a1931985ee0e2a8aec18d25921a641b492f71586457498a93170e46224c44d913910de3acc24786830cfe185c32d870d0eaa2b12759ceb30b394c5e2af856b0ade2af455d810d094e3d3c27453158c6618dc55d92e9894e4b4e2bb80bb25b50e260c692e9151e097c96491fd06d20a241c492d30b3a1d6c3aa915d158a4c361c587f7261744e497552d3891e129c55d92d325ee)) (q (ReplayFast.packedGroup 6 0xbc8e083e902ba021467791c1008e0f3c09484311b16014466784d118b6057402f802f07d21e148c88a411bfa37e2677cd69205e47041f48cef1bc601746dd8dcf083a36942148c5b00be35a4667815d0252362c2688dfd8de21dbc0554d6980ba36ec8e08cef1bc610a462d841d1b4a04a46c58dcf0bb60fa419383351bf249d43ff92031a1a37f46b481bf0df20a9a6b4d1c100ba36ec6e7841d1b4a10a462d83e90252362c6fc92750ffe480c6868dfd100a46dc26785570a92139479d93a51ad2050c0f085331a8213e4a084cef834e04a46c591c100ba36ec0be85510a92155c0bf911918b6107c6e78da5282637e427284cf28324e940458169005a33bc8fe93e8a83301746dd91c12232316c6e794130252362c20f8da50be217240d383e902fa0c9c19a817f199e00fc77e87ff240620fc677806f005a16b40df82a702da0c0c09b5413a38201746dd911918b6107c6d28dcf0252362c2e483e923ce35a48178ccf22e2078c27b84f91a8237f4a08c2dd19dd446630b91191b4a0e9442e9410a23304a4040861723820f3c2184c7d8bca4462094c05d1b7604a406b8c7c825301746dd91c1082e36942128c5b00be108c6f185f11b9e0fa40be85510a92155c0bf94131a32472c02a85e72832333ca0881ed00ee01ec6b48ca519de144c88c84f9025237e427484d313655066a098d190bce015402e8dbb2382109462d84231bc607b40df82971ad1504e02e8dbb2382109462d8423283147068e0811b283a329403c806d2825507608d91c1030a33bc037807d28273694a098c5aa38347046f1805d1b76036462d811b0822373aa0dc4090235470602e8dbb2382369408d805d1b76504ca0bc0d918b5504e1fd8dcea7af0fc408d4df59bf21bc46fe485d82fa05fc0d4807f0059017602e8df5194902be68c81dd03d6079c6a08de3273a35a202ec05d019631f202ecdf5194a504c02e940d1a8101769eb8c5b00ba070ca0b80311bea32940f094111ad23cec66780af00f201d46d28cef028e02143c1920310ba1be46fe40afa82e3cec66785db27ae316c018817d02fe472c6c5844d0302055c042878523221e2c52080af1bf208349c35417a7ae316c68c9417283307ac6f1540d849a5032a0bcdf5194a505c3468d40a82f34649eb81dd18b5504e9eb941318b54f5e6fa80cd194938060be817f27ad37d60be817f1c02316ca0b8d4108fe11f46fa8da5074a182c03991b50842378c047802d034e077c68c539d8d8e181c2a8855700fe4e72700ce01282f505c12793ff08fa3692a0bc47f1be9505688c81bf052e13a2a09c40d1b9d38066a081e1282235a43808e00a82335040f28de2a81f0044063540d82fe502e03b80c6a81315cc1aa8722a80f4e6403993e6a80b32841fa8c96a80732842008c92a80305f40bf811b011e024c0168289851223c4459819d121d0a26144818b11790a260cb8288a7ff01fc8ab53fd88fe11f46d453fb8aa2155c9fcc07f0c26402c9ce53f78f3a14529facd1d03d6379a9f9c55b0aa215242ab8c99195211ec64b40ff803e008430093c2801f003c07f53f18e62194a9f7c18518694f1e314860d065e0cd42ea93c724221b6c17153ed82364f9e9f693e707de10146cd53ed9af6361c1fc8d80a7cf4f9c6d053eb8b5a16bc01653998bbe01242129398a7d313e44da53e787da372a9f2c47d1b414f8e3038ff891eb0c2409986e705c5230647a93e1032e23029f0c8f5031e262247ac913032a23d29c2c0f927094f7e0be817f0746012401653dd8e9e1cc29edc47d1919234e469818b12254f66049818b118d4f5e0d3804700594f561f7811aa7a7199c3808748a7a3363c9e78d6d14824e1c70253cf9a3a35b479d8cd2a79b1b1c67953cb8d4e1cc29e4c6a70d2d4f1e0d493c2a78b1be428a53c38baa0cd42ab86290b861bfc37c8696a257181489553c19a8a34c42418c8ea77f13443b753bd9632063c53353bb948249d46635389864e0cd48f4938900a20a9a9dcc327066a181c8f493890ee61acc0288303054d4ede01a803118e10a8602882a0a76b129408d53b38032170a9d8c43102354ebe3008666a75b1bd463553aba7560fc42038d9aa75735ec1fd8d80a75310442048d80a4fb177c93e53a780a648ea93ec46524f94e960be805102254e8e3149210918322dc0c688c0a7430b3c0a0900b0a2103ce0be85490aae044c0798110a73f177c9cc539d8f3a14548d0539b8b6219429ccc46507914e5e27b89b4a72b06344c2487f82fa05fc43f539382ba02129c8c4290c414e3e04b80aca71b4e3402a804918714e3662280471a094e2e167924a800706a4001538982fa05fc0de81a70b5a00b23b7c4f70ede49b29c3c299037547f61d483a50a253be62ef85dd09c9043e0878ef8962312c427342a185422c4235dc3a3074e11b2356c6ad0d76170a41dc435085a18148d0421b8efa20ea10bc21b062e085a144c195119d046e08d828923f94df6387937ca70b15ac34e8725241e4ce29c0d15d102d4ce6257852109b549462b79251267144ee1bb913a8513046c14492c897bb0d1499d4bd59c9240840f28fd2962317940e04a7d87061cce36f85850e9113262c286df0a29116e2b192d10e650a2608d828914fa06345888bdd0abe15dc5e9857917b615d45ea863d0e1e02a41a888531126226c44e881b0efe) (q (ReplayFast.packedGroup 6 0x46a4b1c2270c9d146e28d8962999f333c0f381e119f9333e69481dd1a0132666b281eb1a0110860f68420991f323c69e81dd1a29323e0f281eb19f9258e6b281e51a5123062418c5e90ff30f40ef8c388a3707b40f08d3c885307a40f68c388843315c0f38d14808710a408d804327c606a403893df235a4f9a057c13302e9010e214811b08420b9c02180af0a3604a443f8d311a720fcc1f68d35273234b243fc55105ce108402180af0a3610a4094811b0ab615242ab81db201e258c1f983ed00024e64682442988420b9c02185510a9221fc057851b0852109c2cb855b0a92034c049808908de230243fc07107d221fc2a8854901b2323a210c043193245d46b68421199e046c6708d5901b211ec6ae4ce1874a023c42e4ccf9aca01c40d493df1aaa10146b0487f80e20974047887f03a910868ba85d50c0e1a343108c91085210849fe8d5c9933010c64c80cd1921326602182e7015e359406c8d5d19c232646674ce181b2357412d8065199f11fc6b64c9981a603642ea92b12556109c8ff42318bc208c40de4c8f8b2e5004638d3e1169f06340ca891292c70b9c688496182fa05fc4b089630059146e68a81db1a7902be05781e903c633f2057cd0103be34a2021c5510aae010c0b680af0a3606a43ce93df0a2a2d3c049888727d92d3e30383090ee5146e021816d0aa2155c28d8b4f278a404a5a7c0af0a360e94700804318e2323c5a7809301b2046c1ff84051b6d323e057804302da05bc2a885490aae177c024841b0a3221fc27483e50de61452638cdbb1a212d3e6678d2c8a37033405780430a36024c046887f1ff1146e021816d0a36024462d8b4f19be06146464b4f991e2d3c0c28ce0969f077c0c28cea8a37010c0b685510aae144c057817d02fe146c08d93e72732472c0058cef1b760fcc6d240af8086022c08d804302da022c036807100e602bc008816f0a92155ca0393e71b8e4c1c8f384e88a3734f46988d3907af0fe408d40af8aa2155c2898339065e0cd407f86f904ae0ba405793c107ae325c6d78da91b3608dc15e84fb169d0f5e19785510e9a156c2a4855707ae061465443d78906327465784f9057a2d3c3308bcc815f322c28d8ce48087010c0be82e707ae337c0378139026e0b4c06984f1055e348c63880af1a2a03640008c990c5233e43058d110816046c20d86671a0a1cdc9428fcc99f315442ab85109933347468a867500010f5e1eb804300da01c4039806f1916338467281df19d603fc28dc48319e50f5e02185510aae02bc64c851b19f20b4c1eb851091830fa40478ddd1bea194412f88c128010f5e02180af1932146c67c82cf05a6034c1738dbb07ae353404a811b01b201246d283ff199d35360ef8c791b76156c2a88549083e106c23785971b4a333c226858d1596062c52643d7855e13c46398d3d1a9a00ec2f78dcf07d20f5c20d8d8b1a5a35141d886290cce352437e84669b9f046c06c840b1a69362e20f86751a6933e62a8855719d6077c9fb8ce08a3705f42a88557026e33ac0ef8ce10f3a28fc28d4c9982fa04e467581df19c2467c0d493df19c645d46798ce507de046c67c9289193133e6047887e9933120c64540af82fa1be405781390e0233e2173c04718b502be2a88557015e04a428840af8aa2155c21085108087362c02185b10c520364008808f019a46d49f993fd1931010e6c580af008601242ad8549011e046c06c80cd08de373c1738c989b9f17543284c99830a3262173c185280504a62ea910a815f362c0218045008e01242ad854901b2023c12f825b08de02bc2d3864d05ce047419783350dfe1bcc359812906250b9e08e8327065e152419a82ab0e620c4c37b870102530ba430993ec815f362c02280470092004408e8327065e0cd40ea8ff91b9e1774155831305d21b9c17380af0251373e00b8019064e152419a85570b86193435387310dee1a5a6c5c0d918b603346c5809501a621fc6ee8dcf02fe05f42a48df9005a15446f14df98aa215242cb88c09beb05f40bf93ea9bc7165c1444dcf823a15442ab825d04be0e540ea8dcf1bc647fc20d8513001649e46d293fd191d378e19385490ca619442ee87309bbb05f40bf85bb0b7a00b26e7c55b064e1524213846f0dfe4fc26e3cdc71b4a323c23e8cef1a61323e65081df191d371e2a8855b0a92155c00093db201d362e0398071019a316c06c855b0aa215242ab80891b16371c000900f1a2a0fd408d4dc79b4a046ca0293e503be0fd46984dbb9b96077c69c4da59a6a077c6db4d8b864e15442a485d50c421bfc38085b10b2e1cc4327825f1bba371c0a7858d111d35a62a4855709d20b126a0c6090cd534662749306994b0fb408d40af8aae15242738551023a144c6528ccf19de02bc68881df1b9533be6d081df1a11333e68281df1b0d329666581df196d316e113935e8253155c2a484e70aa204742898d391a6234b465d80af89f213440a48a5280bb01746dd94170252362c8e083e918b61e148c88783240602bc6d280811b9e32942184c5b815e369402f81291b16316c68c804123820fa404281631b9d329693a8d0d1be902be0578c5b8252362c8e083e900ba36ec6778011005e011c0288c5b199e35a46d2841d1b9e378c0ae87fd10121e240f280851a8201648ab824d194935a66e78cef008e316c02f8051199e) (ReplayFast.packedGroup 6 0x4edc68e80ff03ce054c9e68d6c8203181c4f8824f004201ec9e381d281ff0164704927124d903ce2ea860727c60fa4a06855b0aa215242ab8c5b044e014409b8011037649a43b983031952374c6d48e0919a6363c6b6805902ce4efa01ac0350baa181c9f183e9281a01840be8551065e0cd42ab80f318b6089c028804d026e004401781bb0ee63414181844323fe4e2420e86f10a220b8c09c814301fe32446578c9d192e324c64485f509ee13ba07fc059090602146cd8cc31af61e14268900881e7181ca06806101e61be407f807f0f3228fa07fc55b0aa215242ab810081e74f8ca06855b0aa215242ab80f3191a03fc646841d08fe0002079c5510c0e4f8ca0680610aae079c07983a500fe28fc20e91a110ba1454099938b192211fc6ae40f380c2079ca0680f30e0236c4030940d03ce03cc3808483196105260bf822d01ae10b4027846b017900d6303940d00c20abc51f877303a600441278c5b006a015c0a48caf090636ba0a4c0610c0e0abc0e9824f0ee6004462d803500ae15442ab8a3f281a156c2a486f9020303cc0f38c8d01ff120c80740f39922120c6ac40579a3a38240f386f91ad900d6a0682af147e181c0e9824f0ee6004462d807b00ae4f8c1f4806101e6374c68e8cf31b52054c686803524e103ce30382af0ee601ec51f80f3056a03fc2418c910e0232c207fcd590e0236c2079cc8b09063392030c043030e01849f18043281a30bc2a8855701e630d403d82dd24d2317c07f8511083a11fc62640ff985e181c8d0926918be120c62440f380c2181c021940d185e03cc51f81d311823122079c043023a0cbc19a93ad05c501860218c51065e152419a8557187a03cc61a80611862052407f8c41199e0b7c0bb81db0562316c09b938d09ce134451340ff986a30c46288149187a154419783350aae1be428a82e918ce0af427d81731451018602180f3186a30f46288551065e0cd42ab81a5199e1be428a82e918ce17f415e84fb00c2258407f8c5f0e9a196c5e6406180861be46338c51005e014c6228061085103ce0218c3d020203cc66781a580a2316a079c04318a205f437c8f3b02d6319c61c85fd034a0abc2108c4501e601840208011027213c4214c6ff0762318a210c17d00a60c0c08841a58aa2155c8d3813b00fa1442080c043020204dc66781878e0231aa09bc05518b504060218c3118a2311403081010dfe333c62d80110de2310461e817d065e0cd41708c6702820acc2fe84f109dd0406030804318a230c4268803f073630f40d085d518c6173c90687ff100a21f406f86f918ce17f434392a10d3e1d9c141871b0c46258c61c40df80860c9c19a8ccf054e089c8f44061808631441f483ed02523122019c05d008605f42108033035e178462d822700a201349c38011005e01540dd827500c2037c9c68c5718a230c463185c9080a3bf426888050f2a46dc43e925f254230d43438c6705a604dc0a081432385037e06f8187199631e46f58d8702ba13442e781012265061e0f293a918e632ec6a48d2d24ea057464740df9b96079469c406180ba00cc2f08227037609d4210938718b6015402884eb005e004402681af008615441978557085250343ce89f10e9a145403081a501be328464e8c89195a324c9d4818724e906966758ce3196a33a467b8cf50b9244cc26886872551037e02c80df1b9636046638dd72752051c36893ba81bf037c27d8def1b2a336c2e49133030f465492f40df81be068c0d28929121227241a881870e224c9206fc5ef19b6037c64245ef80b21d946658cd7198231bc9d485ef24ea0ec41cd80971012048c3ba476581be31e46418c75275249d428dc6870da9037e0a98059012e3c0c6c38d93275249ac8ed808480c315442ab8515005e4e346288c31185630d46178c670736497c26880df012e018427d879113661d92019c421008621fc019940d185e10a49f740338842010c43f842919de00cc28d807f1b4201dc67c451b8842010c43f842919de00cc68a80351b96054c02d85510aae1e746f785150a361e0c04283e907f6221c6d0451ba40634348cf8da0885305f42a8855700f60b749d0403383d6010c43f8421006600444f893f508524fec684442988f6120c00080d1191900ce02d81eb1a22010c43f84210852146c65b815d00660e8c208855b0aa215242ab885d201e17c4938883e8a37177c1d18d11082206a42ad817d0aa215242ab817f00a62174016900f00f617c466f815309f220fc40791b723924c1c1e68465086510a60f58d11082221fc2a8855727f24ec2210c0430a3610a42108c98885331042148c568a37010c0d785e118b6089c028804d005e01540dd82750a360344451938d188230c46158c5718a2057c3fe8c8f89a20402451cd2300b232f46e58d651b0e332c2038167010a1e2440488a30886323c3294cbd80b24ea40f68cbd1aaa35840ae86d10ff9323e19383350d660a9a28dc51b002227c4a068c8e8a37146c62b8c3d03c63102647cc8f1a5234946ae81ed1b6d34a66b681ed1bcd349623f8d23994207b46484d05844e4ee43294ccf999e30e461e81db188134066a281dd1a3933f669281dd1aa1323e6268c2f08fe317a43fcc8f10fe315a36ac6d5254133e667c93f5090632840f58c8c99f31834127927899df33ac0f58cde9183093c4604ce18c36))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4a8edc3711af5403e07a900ea39744bc3f6872ea39319740fa92c0a3870d647e651c18fee44e46e551af86921c8a349c60f0d2546b607c9338a35707d41a5876ca34f0d3c392519fa27a1c7c13dd18d0eda09ec10a5195991a306c31d8b3c991b18dc64644ef86be13ba8c2c35f279545fe2f0864ca2cf1b7c92951578dd6494a143c265050d12ee25d86968b471c2c2d1870ca267139c27486b5079144662db85bd0ccd442e34e856b01f245fa807c0f915a540261a78c349f9b15f494c4f4d8cb6197c5bf4f0384da0b8a75fc57f1d7d3bf635887069de718cc9b14ebf8c8a1abc39646d38afe2114398863f0c8a1b4a72dc6050b85394632f84889c770c8c1714e098d621cb2702d139178538061c086e10eae1d22259c4e9096a12cc139447786da197423b423b838608ea39dc3710e7537f62ed81be9bf3091405142418cba429a11ec241063208f26fac6e7026626649ff85169bdf1ad43548c569bd715cc07d92fe8e9b4dac97a874c9bcf07ac84f453580aa14d23d1c7a30fbe0a126f1cde317120bdc5dd4de385de0bcc5c94ddd8d6a170a6ebc2ef2081374e2a6846e9b9f0ea41d184e48d4b1acc2bf8db68d430d7418693668b431a942d086a09b970dac9754dc7868a085262bc66318ad36ee00881129b6f0d7469e87349b630a9c02882a49a8b34f43974ceb9a8a011c15142f599d62eec17a8a369b5f078c7314da982ce3ad26d2c47d1e2936862ea8d651ff136562ed85d70551364e2ee864e9b1f21bc33d4d8b8b0a1d326a2c2a31a8a06f26c3c5e10c9d35ee365873e9adb12c42bd83b909c935962d8864e9abb44e45744c6f8e2e31ba6acc04b009a0aa26aac57f1aa30d7435993dc9a9b1f544548bc29a930e049a94d45854617941534d3d854a1784648421383ea084a69cc37526dd34d62bd846c8f4b1e943e5885e9a63394471d81e91cb534966928eed05c534b62aa854709cd34a60979320896f12dc36c86ab1925349613382de9a4744e44944cef99de398a68ecd791be607a46934d158c2201dc0ea4d1185220cfa684c0f102ed34168208e6303ce3f62680c2670dc20b8267ec63717c533e697a936b0e8d33de0388eec99eb01c43b94cf3899e41d20ecc7f722724aba0e8d36b03b2074403d851699df393c0ef8eac847308e418d82be99d70bf41798a2a99d309a407182a29997332c5e74ce586921c82671c347068a29c266fc6b9021a0aa2615c35b18560a8a66dd2ab0e19335e33291e099a71d3c370813f0e61332e0e28b7c998f04c41ec8516990706b46414cc388a241b2660c541261d06de1ad81b70d6e0a9265ec63903ea085265dc1b70d6e0aa265bc61f196b1adc3844caf80f6075262fc57b18bd32b62d392949943049c52b4c9d86660c941524c99820600b264bc43308ca10c25e5ca2b02422f2a649c26b0d2d1b5636a88a299230a941538c8f80a206f2646c6391659322e13586ab23c932262b785731595321636f91aa990709a401643bb8c9206dc30f86b7077530e62bd83b91872139263cc20504ad31d60268f8698e70d9c1b28b5098df09ac19f488598560aaa146c35b051a2212635c04f0799319e21a927f0855318e03881d098bf0ee42364c5b869230d262bc6650b853136101829498631a646184c41823a05d261ec04d1e9930e62a9846c986b18dc9a645e9821a13aa1ddc3bb0bd130c61dc84ea985f170c37281cf05c130ae1998232979b0a4411946e58db61b942e14b9b86de46ba520c37525a9289e1aa92c481e7101c07949c9874e4dea4d9c5792621258e1c08b9a92c30d3c9c2493b86b24da23c7c5d90f1d00fe01f8efc92530dc494b45f586ba17d2484c56b2629201e1ac88069183101c93a48a3807e2902286c60b0a19222603791848ea315e43a84887a2d647ea210c5e308410a6e02a829a90bb0d649a847fd884e47b23dec07f110d1e7602a88888f33126c16147958b060e043a447918d7213a201cc6e105c5003e04b8039001d1d9628e91668daf0dac96a46d1887215a429f469f8a82152c2fec6b925f917d6359872e8bdf13dc779451b8dbe1c1a277c64b108911a636e86d688c31184234855c885317749d1442180a63afa09ec06f01c605a409e43358c520ba63058666856b0ee421a423180ea031a0d2c18d17c5061e49d818f11c90526010921a8203108c9cf40ff831e279a079c15d0f79037e21a811a80c3105c9cf4057882e010e23283e6806b0c0c187813a80670134118402f80ba00cc0308035005e010c667870119f900be1978057005e195c01a85d506720c9c2a48c5b044e01440268137037603cc06f830d0e02098439882570ca603448ff40f38baa089c0dd80f30b621acc32740f38baa089c0dd8c5b026e01347fc86b30ca612948ff4057806a010c37c8ccf0de2316c02880de805f00d40218551065e00bc314860100ae4f4c66740578c0218a42ea8327066a069c62d822700a200640dd864f27861ab4153402f806a01842ea8d451a02374c70481dd03c2316c11381371ada4f3c01781bb1b1e4e1c13a84071c0a146c9e8403580c2156c2a493e3006a040402b80f3074a01fc20c841d10ba4e746b681e71a3a01342378d0480af040401a80610d861be4378805718b6089c008938881e700d40808da900864f8c0a48dd30ab650342a485510aae32a41f4806101e6) (ReplayFast.packedGroup 6 0x420e0008e9103ce420a720c25f279a03642ce93df01a611c495184a1000243e485c908321fa3b6413f845104222bea646cc8d01b2167412f93cd27be034c23892a3094200048868e4116122c0a951cb3d175e306c0d8849d0001323612e8c8c9c8318ec0d88ba327b614bc5d78529175138fe71f83ed1c8146262878178947b28f47414fed880e0fec83581e71fd944d689a8e4f03b639d289acd051d061ef41f68e8ea263154c2a284e4a21315d427285958a961652834d0f92212133c85e504ba7c244c24fdc17905ba14962928e491cde076c72e45258a4a079c0f08fd28a4b3f940ee903c84831bd437c85db0baa09049f88eb527d24fca120c6f50df2176c2ea86030de2171430f85d927da09042d485250c7227ea79fc04103b63cfc83487bb099e47141db4f3f8366076c13f906896474f3c82581db210127fe30f811a93f7110c12f93db27ba097429789fb166a2c04578869d0cd6197c89a49fb84ba046c2508c8d01b24442297c57b09ca154c69a80d708e9149631c825f27b614bc59289fb0a4a14ac59192a3164114be2978a030a4614a450092a313fd3bb62bd84e48a5f14bc2968527166a4a8c59d4e638082133c13f8f3e991b398c2038a3d9fee079c83a4241a7da17642ea85db0c3e16a437c86f10c061bd451e86370c7209047768c8c9cc73a0c7278e7507da076c74793ff1cc53bb69e8825f16522c7c29689fc991b18e431b8c8d04be2c7c29789fc991b097c64642418c7218dc9e68eed0481444600090c122222c2402084cf1e7f46241db4b098002444413f908c848318e431b93dd04be09748ca8b1f15f62bac2918b2b0dce1b7c584824116613bb691193d127ba097c12e80d10cd62ca457d8aeb0cbe1a740608f3e947b1bd437c85db0c3e17542ec93ed147a1bd437c85db0baa4fc475a808704ba3bb49f9d0a5205a076c8324a3da7e23ad406c80d3221a3bac85290d7089a0ffc0b28a3ca7e340b40f390a4a4c3133c93053efa12e4fae9f5901ea7db1bd42ed86f9212e407c0ed905727d24fae0f38ea4a7d301c412e8eeca7cf407c0f390969b7700746dd53e58a52046a9f0d11b099e435a9efc357273e0e5a9eed39f26b94f462ba93d0a7b7129c9e9c57724ba16529e8c4e50a961662951c57b25454f3e80383ed1fed4f361ac872e910f0d0c31c8886a7971d7c39853c78aea450a9e2c0130022024495053a18d664e829e1c2ed0715470e3ae91c2a7830e0c3a353bf836200029ddc60507bd4df631f82948fe71c440fa87f317853046484869d182101de03b91d2a6730ddc0c44d018606340297fc347267149a61af926899130dbc97f44bb8aca3222138c2710975143603e850ca5830db4960534586924df28adc34b268901d603a922e916f0dc45a6410f831e064c45b40fd8d72373c08780fd22b613aa9a6c6b9077e4d34274436786d60d9c1b28b54a7732f6c2978a38a76f39ec2008e9aa73b0a9433782a2a53f04cc94f533986a24e72610c1952671302e6108c0b0a3a3012610c5230a52308266fc30f19bd006e00d801101794ece291852913693f560818fd4a763178c1e653ad8c26170a635c46b18d54ea616e8510a74b07ac0ee904c841308243184885910a0f1a9d1c723227a0dac3fc838aa70b4dec73d93851d350f962d383e4a7430d7439a539f86560c84152536f80ee4dba9cec35516354e3625a8140a717102485c5389a1e20894238537ba6f6430c1f890e2a70f4dec73d938587de3a1a9bdc3fd081242b27eac4b91fa94dbe9918eed045d4da61f383c50ed6178c15453678bae176c1525363a6c628cc2928be8a6c714ac28e8a34a317462c390488580aa2212356c35d0d5a1cd29afc30f02f54d6605c802ca6a7099c1c082dea6a317848af4fd584d23f529a6c10700594ce60c788f0a64b040c0a050538aca159c2b08ad49987330c843503ba1b643dc1fe8e909fc706540c78aae81ff06540c980fe9f93177c1e24c6b8bbe31aa64cc04519320252723c347068a0d245394ce999d203ba698ce471fa23f240ef81eb1a613f4672381ed03c634c27e4ce3d03ca3f22723ce471fa2076c0f38d309fa340ec0ee8e6c9c8f3f8c7e881e11c8d405e80b905303be07ac72c50539c8a07947e75017a02e3a6c0ee9052910b0d6c027805311094c86199832505554c561758178a6232c9c2978a0495cf2b9c1a98b60a4a318f41a99250a61f00740088118a5ff049c0c44ddd8d5237723e3c7c7178538262be8e089b1f363c45451c986e20d2c38891c8a5c3197497052fd8fa21f9c96b52d9830a0afa962c65d06a24d62957c29b0fda48fc23852a98016036a950d1a302f53bce2a48ef3005d4a660c58a02a52f18ec0548216a52b2f0c8b98c34a50f29740c58ae0a50b45cc391527f83622e4a93cc12f039a0b9216bc2d7237532862ea85dd0e092f2e6508bcaa4eb17548c052718f3a07042f0846c99fb33f45fb4ca1823e32824b0c63712c13d8e34e80fb1c613d6630092949e973d647b181df1e9531f663e85e5276549ae139833ea4d3191c357872ea43f44bc3f6872c9af70e1419f42c186e21b2c6bd921f0581497e1a6856d250d494e2be84e4a437229425787ee83b307641c551ff85e62a9a8a8d151125147f68a3823ca3f71ae496c424185de071412092f5208111de0fa84768e77049c39d51ed83be)) (q (ReplayFast.packedGroup 6 0x18b443184730d3615fc66542b18dea1be402f8041212e0ac4423878902c606cc769901b05b7423423e80cb1e290ac602086f50df2425c301878f211a11f478a81630a6e1634068908c8523089414d41b3806202120cdc15309f214ca020c6f50df241d484b86f12152010473a88c110121e2401b819b03663e640a9805b010909061128c74836706cc0208067046e478c21642378c0618820d9c0670c06188437a86f920ea425c37890a9008239d44608805236e1ffc901819b191a019c20e90810366072c299904102a60b747cc41b39cea017c46088090f12201443e85cf1aea35e430184f109f23e6416e904103ba3fac11b8051037e06f413a829d05220874351833f0d0a0b6c37683830e86429c8aa81b2846f39d401b93931ecd01060cd86f50de21be484b8c8d20ea42a4033860300824e448464041808213c4809908108fa033478a40418082163429840418b9e21048c883af241a112c2268041214a3b4c0198fea839717fc90b41b389063c520cdc6f90dea41d484b860307d22ffa033c9ff0bb2176c30f86f90c061bd41208067147a4fbc20383ed226a393c37381db1a0a3a3c03f877280cf1bd437885d50bb2066c03390cd073609042ed85c50c06407c88f911b033e076c020827f0c6e18d431c9057036645d467a87b70f76447437391c520260edc874869b0bee1d9a033c2410bb2176c30186f500ce3fdc0ed90450d1a45d467a8f1921b21b9c8098483216d019e0cd85a10c7218dc12089ff0bb2176c30f85c50df21bc430186f507fe0fb48888a450dce33d45918f3f1fb2143c03980d5055a202c7298ec71e163e240339031007a0ac411b85f9076e1efc0e54a4587da17148098c0b1cc643d22d0c9ff0bb217542ed86f90c061bd486b93f307da01c43b990f30dce404a120c9ff0bb21be437a909720ea101c73a89ff0dea1be484b85d920ea0fb430f86031789066e0cd89ff048217642ed861f0df21bd42d08b37148a2c9c2878e75010605e451c4a45966e16840cd89ff048217642ed861f0df21bc437a8a4527d52c261e88e86948b291451c93b90a5a2c22522cb9d14892cde2ec85d5166e03640698470966f066c2d0824117ca03644ff849d0336168459b82410bb217542ed861f0c061bd4880800103b62f2412d80d30b3a2fdc9dc910d010e0754764845120852f2658d863b22192cde4ff82410bb2175437c80d901a62cdc2388be4966f1274843906d08a2034c7674b0997da4f445fb45a19c2a066c4ff85d90baa176c30f85c50df21bc437a8b09166e39042d08bc91c36127471f8fdf183538fe9e991091c7e305a70dd08320da101c7344bc985ee0bcc75c91091c7e2ea471e8bc88b43386c2d04e41966e1bd437886f90c3e176c2ea85d913fe066c70a8b090b8a3f7c0698e650b3a390417b82f31caa3ae65d78e3d179d395625091011dbe430422891109c83390460d849d20da11447674e418942423259bc6f50de21be42ed85d9166e036471fce3f1ca6079c7204b378dea1bc437c85db0bb227fc70a85c501b21682593cb37164e41bc1f88e6a964f3fb45934b37a0ee41ac2038e668f7301040d945a1947a4fbc2038e4f1cea3ae402082f70b421ee40d94b099612036472a8b370a5e4f442554e559caa2cf429493e71c8139569ed8b2f075a28f2584cb09166e386c2ce8b3c9c37128429491009613442459e84a122022c249888cdf160538560cd89ff0bb217542ed86f90de21bd470a8e551fe218ec1088fe91fb612847f981e71c3603640698ede9c373a6406b8e1a9fe7423406b8ed29fe3399485281e71d693fa69ed93d1182d3f6e612852f1835399606c80d30b3a11c49f0910c9cab407c7fb83ff080e000406c8e4e9c2b17642ed86f10dea3854729cff72066133c80f4e15833627fc2ec85d50bb61be437886f51c7e079c8258e41041a0364069859d08e238548ca4e41947a3ae42678ea4833727fc12085d90baa176c30f86f90de21bd42fa8e0924d23afc39685791ca6066c72a8e151cca0bdc7204e65952e2e84054849d075a18ec76b80d72179385625085292096440480f93e70422035c06c8e149cab39545498b9f0152127431d8eeb01ae443272ac2f703623faa0cdce5514da066c59a4e559caa2cb457d852905ee425a72ac3ad1caa0bdc5808529219939561d6849d095641b2729ce5315f22c5458c8b130a520eb4864906f04fe3fc2729ce53171e2f7c0d8863b2059394e729863b171a2f8c0d884a12661394e72983ad171a2f8c0d885292031394e8628ff30a5249fa720c1b11fd23f6c2678fe09c7f323484b4e3d84ce06da679c5772669323667990a897ff0fb42038bfe982715ec23a4c0b8bb2176c80f8ff7279e101c8098e4e97ff39d45e2c3e321012e768c48fec93f715d427242418dea180c37886f90b52187c2ed85d50bb209044fd4a4582f2143c16e8e3f03b629125b4c1db1cad2c9e73283ed1ccd291672a83ed1ca527ee9e6825f191a2c9c9518e4104ba2da49ef8b9d036238f452289fb0c762ffc9ed852f181e302c37386df178a47246094e3d85f6058c71e4e41a79a3902951d3cd2546390606c859d181e03649e6825f164e034c23893df17fe2e7424f93be991b323472053e18942127460d4e419c824a8e12f93cd27be0974335901f2546197c84981e71d3d4a8e57981b11691) (ReplayFast.packedGroup 6 0x31922fbc00d0ab2151c38984cf180a18e431b8b210ece2ff2270c5f90d0a19c42fc8e0d0dee13822f8cc430b8a07942998d2b0ce217e46b740fd8be202b402383cf01b210c400685590a8e07b40f18c47187e17dc2e280fd0bca40bc61e8d2d186611d461684d108a22ff207ecc4705d6319426780d5186e0b74384400782be13dc003876e81ab05547844047808e035407e8d631bb607b40f18c551a7618448ba92891baa120c64f47838c221b560f08d3e81ab011c6ed86f71bc1011e02380d481fb02b46e6404781fa02b41e7800d0e2a37346c28dd50862011c3c191e71bb21a1c8be85a1037e332413a86d48f071c6438a8d6303c64aec69d4767844a11d22fcc7190e2a4aea2fbc5c518b916860288f008a6735ac0f68c5c875f07946a540fd815a373433885c51ba102b638c87170a8e069c2ed80ad01aa1294007861d0b86052401380191bfa03f429987150e32199c6ea81a70e2e0ebc2e14533834e1c5c38c85db0b86009c0a48547003237f407e87150cce14cc2d085f7075f196c1d745f78e2636446fb84cf134618dc4de45a18b421bd43788e108b43383c37d8e128a670f3c2a787150aaa1b0c27b851109c2196c4e644e1801a36446ea8df71c1600dc2e68d0d101a4644906803f1c0e40bc66a43fd8cb60ece3408d5d10d50ebe3898715136227744e086371b1a374426884cf19a240bc6fd40d5801a046a056c5c501b2317462385cd015a1e0c6328c470bb60f3c00687190e2e153c2a38555034e1b0c2728c550a22133c27b8c01136a18742e140ad988e00348178c3318aa1bfc3788c4318d213dc8b8400f8e321c4c326400d815a0ebc1db86030c0e14d41f490f1001e00342a78331066e155406a8f3b021a0b8428883b307fa31a41fd8dda87fb0ff462a8c43187e13dc0b282b314510ff61fd8d6303c234ea1d9cc4b1a6607846ad43af801e003428540dd8ab2151c237803308d903562a385550f2102b6056800f001a31646d183fb0a1d02b6006800f015a17e462540ad87fa14ca031c05707cd00c66cf8dcd07ea0eba007c00d07d215642a382e701b2034c23983e7001e00c46cf83eb1b6900c61ff83ed1b31003e6be8d7f07e63612006c3e90ab2151c007800d00c600c417380d901a611cc1f384e080631edc6c483e701b2015a006c00f0f6e0fa40d380d51b12179c29a83e70f1e34fc09b80571bca00342e580311bd9015e2ac8547026e0a44239400d81aa1edc0078d89076e182c6f4854f074a069c2a387190ab20cf42f386931be21e3c69f85eb053608341f490f107ce14d402b83b31bca31ec3128031001a37b2018c29903c2359a006c031034212fc22182750d0e1a8c43b887b0ece1e3400680ac81ab003c20880d5076e182c6ea8671026e374206ac623019f364433885c51b19018e0078c47076e182c63087b70bee3162007c00f081210142008c5501b236d2007c7b707d2168462c80731fea1edc2d08c5907d201cc02383a5034e1e3c0df8d3f001e36e41ff8dcc801f068413a809502860e6c19d8559019e03546518c7b237a018c0168c9901ba333400784d11b991ede0d385db0e851e3e38c8717074a4eb23c5c7150ccd1e1e5fa866116b91e1637b8df28f0731a437a8c6c8e871c6438b83a51cb51a6e129866c8d0b17dc63046358ce235ba316c4512409171638c87130b89188e38c85ff8e2a0ba22fcc3f918a917de38c87130ce231742e2c2271b0d16862038dcc8a6710446cf453187fa046a287cdcd07fa3152285c50b18aa367c1f88d848a17142c62383fb1af9142e1f68407189513862708d85080236d2270c405081635fa266c0ff111e11e60c8818b1569118e371851088c311841f783f91b0911866cf84051af9107e69b806b1b31107620f811a876f1c6438b81a70746179c2e143af9ba24e646da42db86b24f2a158c4cf0b9e1a8a04bc35d0af24a6a037c06f008a204202dc05b012e3a3a156c3e9046f019c11b41b39a0a07840ed8e4e812f42dc20390e880b7016c75283f12199016e1f683fb1d0501060338603203a1bd437c804100b639d40338427046d016e37a86f9212e06cc7cc815300b60ab47698031010a1bd437c909703663e6404b908109f2054c02086f12152019c3c18787240646dc0e5883f0a6641042fb82b1214e108c84682551b490ab637a86f9012e4204020901b211a369437a86f900820ab43469040855b07741488fea812f1bd437c80410de202040d990971f32054c20c82db1ef2110c02d80670c060ebc84690d500c20ab476990a51e2a00c404b80850f0a1e2c056821123ba3faa1d7c6f50c061bc437c8067008206cc20c8081212e3e640a982db1ef2123c1d783cb1aea35e41db8463083a13821dbc04100ce106437a86f10df202040d990971f32054c16d83cb0c063de41d784df0af635d46bc83b708c2107628583de876f019c3018473257a46fc21d86d902910ebe04090971f32054c16d83cb0af6450c1ef42dba152014c02a82a902ee3d9c7f5828314310ac625f84d30796014c7b341b380821be437a81b32102106428741b380821be437886f52152425c033861705ba410415884bf09a63d9c02983cd0796108c16d908d1da6425c26684c30bfe068402f839d1aee16740b1858d036611ec3c290a708fa11e478a884910d619ec12986330b9619b46a086e10c46))) (q (q (ReplayFast.packedGroup 6 0xedc30886d518b102b60078043084603ca021c00f0a6a0edc02180d9019e02b407e91cf01b207b400783b70c121a1207ec0d9015a35ac8e786090c69033e007804301b212fc1db85eb001a1edc30086030c0e033c6218d5b1ad6358c6b78d731a560e743128d0d034220346b885cb0d0e218a067c3370662180c30382e1019e153c2aa8511187e31a46258c55056613dc5e040cf8c0e180c0ae81e100be34ec6a781670edd02b66b38c590f06473a031c00f00c60edc304860f015a04dc0678da680c703f40bb80630c2e03cc0074255883640520cdc303239d05de247800f00af015c16241358b2e1d8a06ec68724da21e4351406381ba02b40078063084e04d2031c48f00c6003a09ac1371bc9037606e80fd891e0156007805700aa0b1206ec0dd015a003c09b8da718ba35ac3db81ed1bc90376056848f001e0edc1e78063026e033c3008432815b02b4247800f076e018c06e84270f6e1804625847b18c10376007848f00ae0b1414880630a6a0e8c19d85590a8e15540d380dd0866033404491bd269903ce8e7853481bb003c2478057058a14d42f383a30e32156419e854f0a8e069c34980dc815b0204247800f076e018c02b82c500aa19cc07984330c1602b2079c6010c0e35bc0f08d4681bb473c02ac00f0bce01542a38555282902b633b86731bd101666d1847b1bd1011e3388daa801f016400787b7008e123c06e87190e2a03cc6d3867301f90166023800f00b2368c0bb86771b4d016602c80ad026a05dc38c85ff1bed05de023848f01ba03ca09ac675008d02b602c8047091e03740798de480b30e94023848f01ba1c6438b85470aaa069c02c80ad1b1237a4225860b0b8617946f68dcd09ca133c6e6848f0a9e151c2cb858d182902b633b804680b319cc023c00f008e02b402c81771b4604d462c41778f6e095202cc0ad001e01646d181770e0236ca0bbc00f02ee18740078d5b034e1c5c38c85db0b8600647c3802b004e052400781e11a66096c0014177a3ba05766ad860703c234ca02cc0ad0f6e36240ae8d6703c234fc6e687b727fe09346518059034e1e3c2f28ded1ace00dc0068167251505763db80ad1b1200340ae8ded1b9a23042678805236e37cc3898715072a1d8c2c481630a6d02b600780ad02ee35f43118d9082ef02b402381770336003c12ac0d91895066e09a862318c105de056800f02ee36ac00785f903ca34ca0bbc037015a0034389871502ee05743118e071c1a0e546ea876302c616249304177815a188c0f68d6e815b011c33880ac82bb1c5c38984e0826b003420e40ad801e02b42e28da681fb4ebc6d540ad8f6e02b42e28de4815b1c6438a82e90b8a36346fb85ed0b8a036462e8037001a1c6438b81a70a6607946a18613147e1e6c63e82af05a233c46fd80ab1ba213ec1d8404d826a1452023c7190e2603740ae800f1b321edc6dc8255009a357c0078d990f6e011c6dc404d801e36643db8db9009a34dc03f867113e23702026c00f1b3201346e18d7f015a1edc6dc87150ce205da056c7b71b7217cc0d085c907360e9400687190ab21c5c19e854f0a8e069c34985a10b863714662860b0d0e228c3d38dc0809b003c6cc87b71b720e9438c8717034e17942e1860b04a9011e0f681e3189e45d469b400f808e037405680f301fa003c63b804d037a1c540658c9b090605de8be8dc0801f011c06e8177015a003c6dc819b01e603f46df87190e2a0a648f782971abe078c69b86712576370214cc4511b86151c3898555198a13b426a8b290c72305a07ec047015a003c6dc8dbf01fa09563388dc081fb02b402380fd044a31da07ec0ad008e36fc1068177001e36e42e4800d0e321c5401e845101fa200c95d878d1a6e079462780cd271e326a0cdc7190e2a03cc6df86711b824aec69b81e503c6313c8f38d5e801f011c06e85db001e176c0568177008e0f3c00687190e2e069c6df819b0b86180c3038dc5083e09541208c7684ab173407e87ff240649b46da419b815a011c6df819b1b8205dc2ed80dd0e2a30f463b84510cb626c20cdc7190c021e2a056c7190e2a066c9d7819b015a1c5434d8254815b066c2fc804701ba03cc33b8d4303ca317406680ac84ab11f4651419b88f6011c0bb80dd033637a42ed80f31bee112c2e6800d187a320401e80fd100620243c6878904aa318402f808508fa32ac3468d4703c235bc79d815719a909562ed8c3d190215642a785470aaa45b410680cd271e32a20cdc47b008e037407986771bed05de02380dd0e321c4c0cd8d890bb605dc0cd8d89008e35fc38c87150ce64ebc6c8419b808e35fc23d847d1b22325412a8d2f03ca033462341778c9a36320aed17f1b7d03f601e862c81e71c64389917e819f11ec6fb40ad88fa329a023c047015a0f3c00687170e26036421880cf1b12316402f80fd0bca40bc6968ccd0d8203cc0ae84d1053205dc3b78d671be2078416e8d3e81fb02b40678d8901b23164023800d1bda133c46087ff100a480c8db8d0d033637c467682dd1a7e07843c28d66819f036407e8c4703ca34bc2fc80ce81fb03f406c87170e2617c41d784e18bca40bc14c8d2d0d810ebe2e280470aaa151c27280ad079e0364218800d0e2a0ebc6fd8c5d099e07946038d430bf2196c6fb43af808e15542a384e5015a03641e7843101fa17c427085f7075e) (ReplayFast.packedGroup 6 0xe8c08c852f05d24fca07ec31101fa05ea1d2c5bb0b5a16fc32786c1074e0ba429240cf862200642d681bd01ba033c2dd93dd0d66193c22d93f2852f0df43a34137874a0e8c14b8137021f037408745c99d32077482845c7800e344c68384cf1a41171605d846e8a6715ac25780f91821142e066800a89fb14742c744e1a50a2ba222dc18f11c618e448c42e985d224d431d89ac874f0e9c1d18c12884b1d7495f4423841649aa20fc3d10909033e5a78989019e244a1e9c6b90bd1070624a932a81fb00ac00c80fc819f07041ca839104ba24fc1e98957069a033c2dd85b50b5a107a0e0c1c113a61d742d685b50b7607044e9835904ba24fc1e98957069a033c20fc02b003219ac32f825f037e24c40d881f51a3e3d4c9608111230e259220ed40922e62ba20e0c25f0e3609741e985bb0b6a16b40108019074624c40e0841d014a02a44d381d50c9e18e423880d90a49107612e893f03ea15cc1e98957069a033c3d2818287df07d451343d387a61d5c4ec875d13a6097449f8373258a097c49843d3821e0c341ab85ad26ba0974195836306fa24fc12f89d91262324496286b313a5033e067810e876f0d74153403984ce0e0401c40cf98e2033c4cd80f106220bfa1d8c34f22d6242217fc09302f50b7e13382ff06f20b7a1d7c49308b50ea61c08d00873312bc6ef8bd685b746e42c7413d81823d0206ec0dd0eb604f42ce41a189fe3e5206ec0dd027a3e020bbc81d10e5037606e813d819e03ce254811a81bb03741d283a3052e10b42ce8919012623640cb8761131d03762dd85ad074e0e8c0d080dd02ee11bc05d864e81bb0e941d18297085a16ec2da86670b5a19341d4863701ba04f448f40dd8342165c2c083990b3a0a5c1d283a3085a024c1d4856f0c6e16ec2d6864d0e1e502444991390ec21bec16d80dd0872125442480f321bd0ea69ec890083430e941d18297085a16741cc85bb0b5a15042ba85770c9a024c3b086f50df60ea40d08977032e231a0d0c637092a0e941d190df21f241a40d043a9874624044838637092a41a209ec49502790e661d283a3052e12a4215433d8c6e4c9a174c6370c722492159c5810a250a5e067811a81fb03f408c40cf819e036419e83e9052e0acc174433d852e0ffc20283ed019e0fa41d282b301b24372174c3a507460ba4857840b21550ba61fc83f321750b6e46681911301043e08788d2852f033c1d283a305b60a5c85690e301b2100486d429781b20a5a16dc3e9056716d42d68620852f0a5c85c83ef21ed0a5e1fa83eb2185033e1f485b50b5a0e941d180cf0c420a469bd83fb0822101c857415f87da0fe473e40fd8d620cf2067c3a50746033c174938705223a6a067c2db019e16ec2d683a502be13c414b83ed0a460acc07e833d134e19344e986371d150cf61d183a924a50a669cf8842852f0e94584815f85b60e941748e871d42173c0af833d136a131c14c83d30e6e033c4e18561115e0a5c24783a3074a4e1c74d8c530732016c15691f30eae1d3c751885710b226044e386870d9a212489e83490c4e1c8a14cc9cd0b7616d414c433d8b6a0ba41d28ea11d0e0b6c2dd83a9067a3a8c28885850cce3a7c34385fb0b9e0e6432d88b10cb21b3219ec2e907460e949c382ad1d35057e2d682e907460e949c38e9b0b760ea407e84e50a8215f43268e9d02be0ab428842e98b5a16d41f483a505b60fb420286211d110b6e1d183a507d216d42d68e771cf60fe43108e7c85674ecc4e1851f13710a4637d805a82bf269431b89c6819f0e8c1d2850b0522033c0af83ed07f6311415942d1880a3a220afc291019e0e8c1d2850b02be3124159415f8522033c1d183a50a164eac203815f216d0a461d183a50a160a4414b82b382be016a14cc6670cb63a7a14bc3a507460a5c73d8e8707d63a4214bc3a507460a5c1fb840321590a5e1d283a321720fc486d4291874a0e8c9d58c5083430e941d48511272e02aa0bbc5770d75057e1d383a90b22164c2ae40cf819e0e941d1815f1cee0fcc73c415f87fe0fb474240cf880e033a0aec57324ae502209ec65b220d04de049842c81fb15ec6e740f3895e13f439c89c081bb0e8c1d489fa81ab1ea436840cf874a0e8c20683fb215502b6164926280c7169c9cd40578c0e4ab202ac3530c72159439140438086015402b840b1f4a061478f40579f46061478e405587e60fd47964043808606147928f2307f23c6a021cfad1f420fe47d5400f884e1764958400d8af20b6a003c00f0086001c25f8056800f010c03180551abe36d400783b70bd614d413a800d0a9e0cc419b8555015a36e43db86030c0e36646e2851105c2107c06a876f000e339c0b38cc5027a313a056c04300c601546af8db5001e0edc00680ad205e33140af80cf1b82182c30686091b32107c3b78dc4819f018c02180cf001d02b602180631b6a003c1db853504ea00346e185c7015a3704067c671026e36fa02ac04300a902b6305860d0c12366420f80dd1b89010e067800f0a6a010c35c80ac819f010c00785350d7243c2021c00f0086179c2d085470aaa13a40674043801e010c067d0f1015b12941624043801e0edc29a8275001a12fc02184250846105c0568c431ace358c6b88d5b0b8e017c06e8d730c22079469540ad801e010c2118425076e02b430880cf03da078c61f40cf801e)) (q (ReplayFast.packedGroup 6 0x9fe23d847f1e3909f6181884280d312bc02cc56b1821011e02483c6807f381444940318236016401f8069007e016402392550c2e367c28780310ce217e46ea404788220fe42059255189636649cc8da70bf2011a034d25508c1016601f806900b1072e232923480b3001c0e580591a05072e00381e903c633fa09ad25b0a2504a6202811a80b307a40ef8d2a807f01a401f854f0aaa01640e586fb0dea04a409a806f0a2a404c1418329023609fc1f980d904f909fe6b1827f1bb10ca66d6827f1ab50a0e0038d131a16046c1f980d9000104a602c803f039615642a381290ffa0a0c06c85ea8507153c2a385d900921c6438987150c9e04042cb825f0ec504a619b8059007e072c37a833100d21bec14182e1000e0ca415287190a9e151c38987150aaa13942008b9917562e141b883ed0c661754094864f0a2211b45d28b8f0d960bcc6b9446d8ec22e9c25092d504b22d121f6c5550a8e1394003833706520a942ac871307da0cea200c5c7080211b42678d7103b6352a236cd6303b634ea200cd5703b634ba1f6cba90c6e2e7c06c846c8677001c6b58d1b03b6350a141c007066e0ca4152833b0ab20cc42a387130aaa181c0698cf527c6188411982e30bb201bc2728475026a0a0c6c68c7f056237442678dfa85632bf454980a9173d0a0e14186390c6e2bea141cba30c762c0a0e5c059007e01a400383290a8e1c4c19b85550396310c61d8c55046e1bec63482a518ca09fc141860727c6188462e85d909ca311c26782b117510a0e0038c3b1886076c61f41cb80b201a400381cb1a26046c20383fb1a0e44ac68541cb83961764310860703ce077469541cb83ce072c08d4281880e046a13ecd5f04fe370a0e5cd631aae101c6214135800e04d46818d21050232e209ac27d04fe0a0c65f406b8c0e33d202cc0071a2e01a46b3805903ce316202cc06900b2001c68b8d6703b634fa02cd17501b2495402c4069826a072c034803f00d6036462c406b800e345c3898715072a1d8c6e686f70b1237c40b1805f1b4601ac0ee8d3e80d7153c2aa806a80bf017c1fd886887ab0fec08d421187464a6453841cb826a072c0ef803f026a1bdc034811b0a9e15541088d3b01b2143c0358d9e8423153c2aa83f90822084406c806b1895084606c8c3e8397001c689811b000e104406c8c3a826b04d401f41498802046a09ac54f0a8e1c4c38a813480d7402c0354135872a04d2036c6fd09d101ae28a87bc80b301646dc40698e0200fa02bc65f0cb62dea01fc0071a4e01b40a48db309a237cc02b8cdd00d2365c2e98de107da00fc3ff92030422354c1ea81ca80d3000c0a48db309a237cc03685d90df2384c2fd805719ba001c69387190e2e153c2aa8de10a2213dc2698069132e203c2e192470c0e354c0ee806b18da01247e58cfb057a4ae2269cde109a237cc2ec8057029236cc03685470aaa0fec6368049231e0f2a1eac6f91c2613dc6f0406983960f546a980690d8e33ea268c1491b66153c38a85551bc20fe42688e0d09a6384c28884f70cb63032269c06d000e349c0ef81eb1aa64a9463644d180da001c69384d31aa6134495281eb18d9134600187170e3205246d98de109a6354c908860d03520fe430b854f0aaa384c28884f70e0637742f18c011b2e134402b8cdc89a7001c0ef8d268293001c69381491be6077c2f8414980ae33740a48e1300da001c69383290a8e1c4c19b85550c0a1bfc70882ab0506134c6cb84ed09aa2ea44a887430baa380c6f082b18d0e174415888810eee18e43dc44d3800633740038d271c220a0c19b832905561c6438b85470aaa17642e18de109d2134c4a84149823617cc6f98de10c1e496438c871700e6052463685d9080e365a2f9c60f0be60f8c63645f3800e07ac69345f1a4aa354a036c0071a4e35e403681e718d9084692a8de11b66046c00181a90e321c5c1fc83ed1be6365c30385d90b8501b606c80071a3a01b46bc80071a4e08440ed8d528423034c9f1821080db37240368d9707fe3782036cdc900da15642a387fd1bc20fcc6d981290bd7034c239406d9be6102c6f04057800e349c0368d791a3a079c0ed8c6d1aa64f8c069805701b208446f08d9707fe3722036c003000e349c38c87170a9e151c2aa806d18da07ac0ee8df31aa606a4363860719f6170c37f85d91c22365c6f084e5046e133c2038e130a2a13ec600406d99b201cc06c806d1b66372423e8cb28423380c6e480071a4e0cec2ac83290a8e11cc6438233089e084458f45e986fa362a2f2c355015245ea2e6c333064a0a8a1d2c3a5277a172e0c68a708b7f06c410b45bb800602cc9ac45b59cce39b41fa8e6888b74d8c22d45ad802a4922228c5ad08a23b642258ed488a3113c22890b88b5b43e4770844d2189116e5f58bf10a4228da0d2cfe3034a2b2a1d3c63b14e10e960c7819514cd0e8e0c7819313bd0ba6180900081bb4cbc45540038006037463842db894204de16d8bc2821f160c3a240fda616215a001c25f0006043a067c75d0be900ae67781dd03d6417a013c683004307b40f48e4e80330dd43f94003819e1d740678395004200ac00c802704ba000c09b80d90b5a06f42dd85b50c9e34c42928621094a0ba2067c13701b2035c010802b0032009c12e8003019e0c442d681bd01fa0e940bd85bb0b5a193c00c81bd0056) (q (ReplayFast.packedGroup 6 0x654487480583520c241c387170752246c402889322721ce4361878317862392402c9150ece46ba401c6550aea4a3a3ffc26522151fce33080c126951ede0fa920a8c9b1ecc0c445c1820224cc31b89228a5712a432a41018c7218ec4d44029802e00a408c810102f61eec464419d939e18e44964101812a04040ce852b119e063c459452b862211966109395121d06760ce817b119d06760c7817b11650666610890e820311940804117822e06740cc88f0822f243c0cb8984820302542d78017034e045c0808e311c42077c0ed8e2b1c4a1c04714852b099e255471381b10d3a0f3449684ef139d045e0d48e2302c63d6a080c16303ba3d4204ac64d0e2e16bc2e081010f6e1b0404a80170052045c3f988b91192235434e81a9034e22cc7b180fb1eaa07747af4095802e007c3d380948fe7193438b87b7002e00a408b87a70b6e16bc0d48017003e069c3108095202e06a40d387bf82b6058c7108e2b03be388a3ddc7bb02b6058c0b28e248f771eec73581591c511eee0b081571ec11ee63dc87bb0296055c7a247bb8f7238a40a28e348f73056c0b1814f1c3d1ede00f87170ec24d1c2db91a10b3a19342d780170f4e129c08d80950792016a3d3c4a924451c5e3d3818b0e2d1e9e32688bd0c9a063445947a586d6470498c478f8aee4b6a3c1c1a9035a225a3b3c9150c72237a326c1010ece1e2c2db85af002e007c3c783110f4a1934254859d0e0210cc21a859f24864682326c1010ece1e2c3c78311129a1e942db85af002e007c2e0862112de186c32687550b064cd4941859f0f0623c48da86c112f20a447b147a58b6e16bc049862112de186c32687958eaa1e4606c859c8c9b16f42d789930f22129c88c89730c9a196c31b91208f231e444b7478f8b6e16bc3c780930c4203642ce92230eaa25bc30d87919326446432d849922091e3e2db85af0352007c01481ad034e05e40bd8d31023a1884254859d24461d5437a89930f06490c0a0924f06ee0b84455837f0f664b3449c4783802e00a43c1478b8b6e16bc0d481a713160c4491184a901b2188469847678ece04040c689148f0715d408c47678ece063417b88e88ecf06341b4834907161fe489e8c350ece1d542c185f111f91d9e1a4838b0fee44e46e5891a8d47160497b45958aea4cd2232c0f701f223a2080c101002e00a4351811108ca16543b3818b11911d9e3ad85790ece1e0c296852124de167425489968f071d9c3ad857924de167446584a90a3e230a3b3c0fb0af2062c99a878311b5165601480170d46044423281010eb615e400f88b3120603e43b3926f121604e40908f4488cb1d6c2bc86b109d211942ca47678a5a148447b890b09524ca2232c75b08ca1d9a3c1d1190cb63dd23b3c75b0ecd119670486b108ca13aa3b3c5bd0b5e3f34704835f0ca11a8e2bc875b0ece1a8c18493650f06007c93785b7234216743c790808f071d6c2bc926f0f151a8e2bc93350eb649bc3c183110d461e2e485818d12f91a8e3ad857924de4cd43c183110b6e17043768029003e05042cc91a10aa2167408087130f161a8c1af916f04b60e123c5c78b0f1f12a43c6c3d102351e2e7d1812712ba063447546a3834e007c3ad857924de16dc8d087850b3a129c254811b0d46147c0d889268f0b21444468ffa8ecf0bac3b347838b6e005c00f80290b82050437681751dfa04623b3c75b002e00a42ce84a9094e1a8c08c80d902f51b5e099899882031b5c175875b0af2005c937859d0ece382435893d102021c323bbc4391f851d9e3b38017003e00a4474811902ea05049b2818d12991dbe45592ea8daf1b5c3b3c8b9031623a23a1c75b25bd1c6635891428daf4dd43ad85790b6e007c01485c124de4cd44a986d712b60c248d089470dda050436581271f520f443a146d78eb61c647e6895126ea254c36b851f0e8712a44a746d792a61d6c2bc8719232618cc9ba848f0e2606ac00f8029035a358419f87430dae05023a1c1ab0e261c640d68d61067e1d6c2bc91930c664dd42478f95024e251c36bc37f07024d9449b895b0dae253238cc359129a06344744717832223c237cc1a9034e34c2372c41b0a211b562c291668da7128c2ce46d1892a4b7235ec6bd1fb91b36302888a8d8f102c1f990ec8d77057c73b46ad87a60f9c66f46a38aea1ac43ad872d0bd648d49e8469b8e1e15ac3f7469387a2122a103c20726f91a362c0875b0b311a1e0608f388d0b0f4428146758b061d641be87488ccf13a49d384e48c6b0eb4229462d89521672314c2cf18c5189e2c1866c8c4b1254433408b8122022c01646238e6215042a4874922de118204cc0990096000a307c35d0d663512200c5b10606099c2d985a70801182614d935108e1180e1af918524d2464c32083288bff1b843ca45fb80f20f822fcc6290c160ca22fbc4710f3a00022f9c6e123ad118e2c084b108c517c62bb84a70b3517ae72192828ba704ac09785ba8ba3183412780ad03a5171e0278c6b079a178c39a4003800645122e1c0032789144e00186ac8a1f000c64144ed80064a82269c003193113460018ddc88f7000c369446d8006315a234c0031bdd118600184688853000c2144401800630ba1f6c0030dc90dc600191a2866f000c976433180064872194c0030b8500b6001802c8507161436f874484ff09fc797847d21cd) (ReplayFast.packedGroup 6 0x63441948658952024c06d483390ca12a41aa85730e1e0e841cf92430aee488c4ba8833186921963d3897e900b15cc2b788fe8f8318dca04478b8c5a1d8445f862b831a22d229fc53f11ae1c3c1d0839d073e18ac2818127117617fc46e87670ae622d2315c70f07420e7c41b877b0fde229c2af9335249e237229fc39b07420e741cf862b0a7e1e2c28188370fde1c446ce8d8313b6105c7c0478b8a7e0e841cf812712ce17fc3b7c9db0e221d9e1bb864f8fe21dba29fc3a1073a0e7c387853f109a1fec3bd8503023a049c04987a702f20bac18783091292257c1a78369071518ae1d0839d0abe4cd4049862b0ae6193c281877b114e493c48e464f823a049c0bc830911d918ae1d0839d13b6493c453877b0a06047409381790612259a301c8ff0946488c47945f9831a245a2eec4a90b2d174e2af8569234a26aa2e4c59b0e1e062c48b45c38d3200322e0c0c1073a0e7c41184870b7b123c2ce45bb86ba1acc66945b7a13e3ab40f0905e8b5f29c456f933315950ede13383b68b370e7c1d087ee8ab701e443845598af21cd2289c345071513b618691c30229134e27d84f71f25134610291bc88ff11fc73581dd1fc111fe0ed81e11c8911ee7e781e7207111b62b5846985de2e2a087c755021d119630e811a88c317743158116802f005c3e04099802e0262045c0170115100600b85d287db005c2fc4393802e180a1c7c01708010dc600b85ba8007005c001433b802e170a19bc0170a250ca600b84ec8513005c26941ad802e13420d5c01708f506a600b846c834f005c234419d802e11820ccc01707d9061e00b8370827b005c19b4117802e0ca2016c017005900a698484ce804b2f5400fc01f20b20774753401f83d6077c72e40178b7a16dc2d781a9034e005c12e825f0cd60094014801f0056232c3278621119a170433984a50b920002014c0250b7a16dc00b825d0cd6097c2d780d9019a061c3278029221a44b423f8f3c805303640148025002e097c0c385c101a616bc2de864f08e615342cd819c8053005c12f81870b8215dc0ce40258b7a005c12f85af072a0e4c1c781871192193c01480d901a6009408b916e804b16bc2de864f03521564012833a805316bc2de81870c9e16dc0d481ad034e1d9c698852522de188437d85c10ab20a942528c5f0051045e2ad802f004b11cc2e0401f830e005e09e846511a6005c2de85b7003e009408b866b1272031c3aa8100827b2014232411791a6096c490801708ca160c4c581170cae23c4432848f092a4bcc4b94117802e4de423240958c720252080c65f0279025624d85652281005e04a8101002e0a2204ac101119e22f492788a5227a045c4028095131623c40d581a706aa50244298c350c6624840cc89728203233c469924f114a30844c28805012a1e2c18788f106aa0402469c01708c9233e4c988cf002f201400b48cf832a275243fc0c103ea34e2307c30f0c1d1d9e0d481a7199e1c0443f41b3836641047f581dd1ce906760ce818f0ecd23360d481a720ca40b40ee8eb4919706a40d390672062077475b463d86a64ccc31e92c2805700ac6778fd903ca409a464c5470a9245ba463c56525a22422461c0bf1911230614d805109d522e651f93a88f831d741ac847a8bcf15fc39a42d98eb61f0216ac2d905aa0cfa2d0c5e70b4122ce36d826f05c50ab638382ad0e1922c62518d34915f175c2ea872c914703c40c148978b0a1b7c3a783830e9122560498178911b1614446488f86ea4b122f2c5710bc9057e1fd815e911b04cc8ab46d786121b5a38cc57d0e3100e618180388bff1d542ff48858c863132440c37325f909ee1a5827a88ef0d2c23b487d9f92221243dc227271121e61b692e0851b001c146487786a632f2439c375229121a61758fd090a30c3c8fd484184de1a5a41fc74f1f9920c61be87570e65204666f829b07a5203e136812b246119a623e9176871b099439d41878eba0d6438981ab035a061c779833e830f09742de85b706fa19a41bc81a9030e250c4b481c50cbe419a0c3c5bd0b6e0df433481a9034e20140c3865d2062419c0ed838d214d203618182a490131acc1da4805812e025239cc3091be91c5e6c78ae88df307d432f889510a504062b981ad034e1e8489e872128121a6431982a9054a03c41ad8183014a133c0808c351245133e253878e802f063400b81911165066605d804186b608ca00bc1990e7223ac48a801705e6010200bc8050e2e240c2b583650b5e005c37c809311ee0f2c30d82f320e24c04267908e900b1c5c481830f100a23a20ccc1990e2f069c66f83870e2e20220ccc199122a1ce447589030ad61a641b2880d2601066648a89030e7223ac0cc880511d20c3c383480586ca0bb41d84199922a240c39c88eb06ca0664175830f076223a20ccc199070e201438b8762900b24540cc891b120615ac0d681a7054a0d6c3b392c7235d066648a8903070e201434c869d11d20c3c38387550331201648a89030ad61ce4475891506921c8444f87fb1009203639c82f311d520161b2878385e60e2a39cc91506920e1c0d38369032a243c38b873919be2014481473983520c2436b890b035a069c38b835b0752337c15182a51236240c07886990ad612bc390889311321eac89c88310e72136c36184fb0f06062406088e4900b24542b588051013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ada2dec56b0d3a469a13dd13d0e1e09ec903409586a602522cdc37d0eae282a28cc85322b2144a26ec36b043510a633084932565105e0dc912f1181104e1a4886684731f9c3e88365038a08e21f2c3bd10750f6604991b480130d7c27783c51f92178c39740058012063c00243a188520b92137c26f27910e7e3718706873b1b8c36c8116800b00142098005073a26dc1ec91c313a10e7600280090ada0f944eb871107420e7c3f888ab04ba0e721f2c00507ca261c1be8009082e274449d818b11a1135e3238734882f00141ec8413930e0f960c6800887b300242b9870f07420e7c3f887d7000a097412f893d125e0ede32f8373229d0026002800912210e765e1893c8437470428940098436162c004421b89360edc10d8823073a239c1d0839f06e603043f7831d1d790ede32f88e7073b065412e88f287370ee4252913108dd0b8e90784dc801300241bb82e30011086e1ce839f04350b8e0028911073a0e7c32d886111521df410dc49b09090026004890d123a0e6c41888f280130e6c479821b00120b8c48e859b0d46224c09388ed06f20014488893b122e097c02a88e085c70e6c479837d043600241db811d024e23b41828807122e1c3c36986c305c60c8c3ab9186876f0e6c479821b0ba61c3c48b87531bbd086e10d88f3073700140ca891084370014488856104362412004c0091169086e2b291c3122d057603983e50a31027618183b6801300140c98910800b057404e83d9123a0014209821b0011001604e8417000a057428f88f8813b02740aec15d00120f644e592e5138a117432b8413082e0e841ce839f0d36208c242409d87b218ac2e4839b013a048446e409d80120f6431585c90736049c4b58379023a105c2b685bd060a461c9b2832313b60274171439b882e15b4004839b07420e7428185d3106e1c3c41789db0b86135a2e4c4170ada00241cd83a1073a4b9433a86c30a021b4c41b870f105e172446b84d926da03ec4ac462b882e00142e0c51f0235086e22e821b0ce916f63b08008882700243b085bc813b1c3c36186d2801300242e088bf0c5605744bf809d132a1c4420b800512e2147c1cd83a1073a0e7c3c487ef0d46166c40a84128f13105c004856d11e518ae0048005093225c2209c11d024e20b4209895f09b202041848d088437195c361821a8b8300240ae897f11e6105c2b680f7073600144b8851f07421364416839f0b82263438788488b8300240ae897f11e6105c2b680f7073600144b8851f07421364416859b0ea226522cdc3a1073e1c444244417882e00241ec89950b2a25ea20bc3d9082e1e2448e87612386276c38785730b36170431547898b064a4210dc3a1073a0e7c242821b0a011b4e1d0839d0da5105e1ec89bf25ca26ec38787590b06488c24785990aee105c4d0462b84ba25121ecc3d900120014315897087b31d842ce848f073a0e7c1ec476f8efa22a492746a38e22174a315c39d073e12641ec409d80121d444c6870f000a25c41cd83a1073e4cd42af857712ea127404e415d8b021a8c3158009000a0e6c1d0839f0ede05744b88975132a12743a8898d0e1e02720aec5810d461dbc41889af123a05743af89da82bb00140ae899e8edf1604351876e8ebf15e43af85988edf18ac002876e8c57157c31585988edf196c388839d073e166c41184850c9f126408d462b801218ac3af88f30ae225d2315c805122e15c44d545d387420e742e944a3830e00b41e184e6801300243aa84a30b390026327859d0eb600143c4862b001223e2315c36b0ede15cc3154789831a2472251c4a709451dbe004899c8ecf1ebc281400989320022327c64f091e129c4d78009873a0e7c00446eb87be0f842d3801107911b4e2cd902a8c9f110c251462b8e220e841cf864e82bb18dc0ae44a38c561b4c0c6891709461d4448e46d3831a23fa315c805069200141cd839f031a23e447f8c350c6e127492b415d87360e7c24e815c8c070d2424a865f10cd17e6133830112c5177624a92a68ba7166c41b85028a7f12a47c040058c5a1d6c00240098012372a251c39d073e12541ecd24f0013196c95a40058c5a1d840028191031623ca002c3d9000a14fc251922307b2001429f80090b06110c387899506ee4bac452859b0ae6180a29fc70f07420e7c2548f810f4e25d44ca856f0ecd14de34d8822882f0e6c1d0839f0ade0276424881725f10016002862c810b18dc9a240098aee4692002c18d0eaa2474315818d07b20d24387809d07d216241cd8009000a0e841ce839f0cb6372c45288a9227a1a6c2cd877d186a14dc2af848d108e12a404980bf0f12165c06d80850a9a1b4c47f83b918be02ec21a92751d010f661ec858313b6105c060894104ba17e44c64417a49e22a43be839d073e196c24643d987420e7c1ec84a90b3a1dbc4c683690eaa276c388864e87b3157c2ee40a18dd6145a04ec39b0a7e1e2c41989c50b02174c2ba84b101420f6420b8d811b0a2c442ae809d030d105e20b8654814316042ba84b107360e746cf92e31b3642b42ae8131025a0ee41df89c9013b028404e88648ba714fc41989c50b0226ec2e98871131a18b43b7c3a1073e1d643b748718bf220ce29f883310e222ec369c3a1073e24142b5869b268a229431b8dcb11fe24743aa86d291771e9c4794871921a160429548338a7e) (ReplayFast.packedGroup 6 0x488c24788f30a6e23944b7896512c628024b7ca53038248a424849658ade1c3c9ad8a1d12c712bc3bb48e58152060450083d11ed914de4f789ed092212bc21c853688af27cc5028a551442125447984569147281c12e84c3892a49cc50940d592d2130c06a45dd8872196c2ee44c392ca228c51889e70ade18dc1aa84c3148628ea261c9651146279c1aa8a310c6e15bc38785830eaa17fc9418a33087212547c084a902360eb49818817103e206c42487a9113612bc9678a3509961a7426186df24de060c50b88e510fa3da2451c96511460d2461a88932272258c0c68dcb13e9258e2c18755250618dc2b7818d13da10e43018963268a29f425789ee92cb25945188a390ea228ec1bb8439092a196c95380c104b628224b2c96b11461d442bc875b24de20b40c689f513de27b438884391b9615a490d4963831a278206ac0d512dd1a8e32e84e081ab03542b7871b11e61a8c4fc896513cd234e44d88528d4703544b489630ade234c4499139069206344f084951b96219c35189f492e7338434149638ade1c6c479860313f20d4c4b189e681ab03544b7ca31114706344f540d592d225bc06a8a3911e63aca06ac9690af225bc388897313f218ec21c84950eb6025c9378a1713ce28d41a58571015203547e18459146612b440f86b10f52228c2744973831a277c98b896f92de25cc3298a5f142223cc3aa85ff14fa04ec5168a59024e3f124b9c9730ea228ea4b9c18d0ea227d24b7c96f13fa293c0fa8751122629424b7c96f12e30dd44b3c65d087212544b3496f92de2574503496f8ea228e44b5c18d13e50ade15b9338892310e4248841e81ab4a3425780d492d3133412f895e92cf0304953495f92be097426649658152070440d889b2811258e054933b0f9a1fd40e0495f949a283c501895d892a49ca4adc2f713c5256617982f71429255e17989e492ab15d42744953a31a46624a8c2c50465253e85d90f7080e3a4a323c6470ab1253686190d309f63e6a4a4c39d0a2d1aee9c282910d75251e0008e9703d644124a2c9e7146603ec50b4943886a1814216493786ea24da4a0c75514f924fe36f810e927b2b3431c8a6a927345cc02a49378cba4cfa49acbc316b118368ea83a90c1a00e2499c357257d0c1e1be86e1257e0c1c71d48c187a22eca067c8c1019d173634e91ac843b08742e649318e02405a311c35b0e2a1d3c35985f524d21904311491f840a247a497c3430362371c18d8284813b1acc04e492d86b21092493c1b1042923fe07f825d11fd2496963933292470d3c9638c349243457442b491f86fe485248ec0c3018a00b248dc3ad260523fe07f883111fd246641487d6922f197c04a48ff832623fc0c789ea922b07d4489c65d1223030491248ff91fe241e0c9818f13c123fe07f85890326241c32e849f178622a443788ff04be0842487c355252924360c789e29217063c4f94907831e27d2306c60d195d23ce31b863b140923061958d3c8db30d7c36c423985e608e21cdc57b0735074647981d0853b0a7446048158e9e2052199c35b066513b618884ec91630ee445845338a4214ca471c34311c5057620d815c84df1b6c137459b86ae166a1c7c37f071d188e3a786228bd715d42f5490586920d1c56649038402080c22049018e9e0a0a07bc0f7171d23fe31d867e8d6f18dc5a0443f896e1adc08b4209887e082247ec6f70a2d23e637b851491ef1ce40e848f3a7fe4994167851691db01241e648e980423ab245ec54124b91cd610091bc808b012402284e68dc7495492d82e48db31b64371472f8e5e22f438346e38dc61bcc476447f800211fc73481dd206d11fe0f38b6888f723a423f847a8b6f16dc39a8e7503ca4102478c00111e207a40ed904c91e342140ef903691db1e2c39748eb8b4e3aea3cbc17d0f2d23a623f8e5880cf10cc21680670799239e30e843291cb150c46492cb0a21238e1a7834d156d238620884051cf11af62be86bc854f2edc5da83ad176508be13386e706fe0c0c174822f054e36c48fb487d878a178c43e48bb8c620cda35fc6bf1175124e2bf8336890f10e4249848691bf16143a78d4891bb15942b38ab691b7159c2b08ab090171454288813110152366024805302e5235e30a864289af014c08c433186be1abc26b40b5866202d401648d5a1e24c1c11948d38c6e46ba468c61f0799233e2d487490e9735043a548cd8a52231a465d29f24aa1b5a464c5431ff90cce1998bcc8c871924321811686630cc401647358e6a16da460c0071a2122de1b58375116d187630e861f022d22fe29a900309c922f636c878a91770f04776433186624042174c13305d1213e098884e916b0f3c28b487197ca2f7c4848b8c90cb0c2c35086b3019e089c9cf45e9a5ea4dac2f44863838a375a430c4b10af617f242fc43926e6114a427c12d005910a61b980c10851211e016808b26e11ffe1a7929485e30bc43ff4837978619748fe48338cb64a9a416c35f1f992056934819c900b06749e047f1868e0d0c54a46dd8e9e49a41c9918503521b749e047af8cbe48da3c5c6470c82045a3c4c65f0da11dd638382370e1918ae91c885e8b9317243154771954a0bbc54a473583da36ba111c21d04460cfa369c56b235d1a8e32b9378800b00143ba462b800a213a2e9c00510c5169600285a48b9300143b845c38a96)) (q (ReplayFast.packedGroup 6 0x4140858087005a081426540af86120dfc18b8bf111ea4a4c057826d011a046218bcab517d615b45fc87110afe12bc18b80bf0186031423a811d080204ac99c802d0f5a1ec43f7877d086e16bc5ec84a5077a11ba23ac30915d222a43be85af112a2f6218bc57f156a2fac25784f10ada2c645c981b10e222ba445287a10fde497c21b80a508ea173c247831688eb11d4954468b891a18d40a181ab00c112360fe8b5f091a2fe432e8b1903ea244232cc309252512360fe8b5f06e62c640fa8b93156a0d4432c8bbb04ca0e8432f80c117e248dc85187d70a7a1ecc40e848d03121a261e7811d0dbe145a32cc8df03fa2d7c1b98b190c6a2fc432f80c1246e1f5c3d9881d031204742d78bd901261936184817884330d4410c463583fa11e451b460f96fe07145e845ed993a095a2f0c75d0d420cac30745d3894a30e20fec1fd070e0e920fec1fd070e11e22e4c3030b9111d63ce87ed08e9173e04984a501b5172e8f187088b5f12643494473871648241b58b7e87db12941dc883a845f1d3c75f883f0d623824191832123ca18fc0ce81170e8e1804381420788e211cc1e1843d005907f61c3806119c60da410383ed031a133457081fd1b9622b43fd838b0b960d7435e86b3045e47fa0fec18d15c20e1c266857f15b216bc18785c9154e0bcc0fe45c98d66099c6db45afa49e174c45643ed840e063457089151509081e1c38061040e225c1f644e59ada202a1f6c18d06d22a140608a850e9e1b7c4808ebf03ae1ccc32b8321246e0fb43eb811d0c99081e1c38061031a2b641038aa709ca06ac54244e586d20e86060865f19124d2491b4207835606341c384cd06d22a141c0857f0e9e1b848ea83090cae030491b87d70f66062408e8e3b074106ae1c1874f1d7e13940d583230b5e06a410381168b5f1d3c35391e489cb16c43328804899704140c3837120210e861c0874f0dc2334c45991d50742464a249c6450925112624e8634888b112422284472179120e8ed83a7904e12421cfd28d01f61e8a18ac2f70761018603081a4838f4c7c5e140658c6e290a030c06101aa019418a825b038d0c5e1d9861b17b10c5658c8ab511ca196c1a8857106ee18ec57488a1114a12743d0918d17b2060c2df809301e24d7c5c941c792e22d7a032c06100ca096c0e341fd8e760c541b5915083f70994176873a80cb063403241c786d606344b38a8483470d7c1cf4065874e3aca030c0d500c2068c0328bf7038e096c5af41c98f52060a0e3c98301c3030401ec65f092a10e431b856f0e1e0dcc3688ebd104620ac18b81fb03fa206489e87ef0f6a1f640e09303259e062411e803d0b9e1a2407081c703921722032c0d500c2068c5fc835f00ca2eec21c84950e9e49a41b7848316be197c060848910561ed4644818917e2047448086df04df075c1f6406584b601920d1cb190c76068c5fb870f0ade0d4c55a88e5087212543bb81c124a2207c3d487cf0306132c2df8beb09ca2e4a0d1cbf903460e0c58c863b0e9e2ad4472857106a2070440f87a90f9e060c07885bf17263544359830f0bea322c2a082a90bc21e2a11dc74f04dd068e58c895d16bd018603085af034508e611c82f30fee4822051c1f30476028a218d233086116be12d85ae8ba71fec2e5c369031a4c6c54b45af8a2606343018a848a27063456f41a38afa172c1b48061034606342d787f923fe144a2d7d13d0b5d0abe043802c83470d141b48061232a194c15786e10156063456f870f0ade46bc449889b113e206c43787fb0a2610e424a93031092219c34191970d1617b432c81e90d9e18f444181a30ba51b768f78f0702f517ce4ae8a70827f2c044ae8b4680c3018409f857d831a2b821cfc39f0e5d139635684d5861e13260499152827f04fc241c3830e9e1b7209fc0d500ca04fc229c18d15090fb628b88c907da464a09fcc730e9e20b40c68ad3154e15a421c84950cbe03043c48ebd10561df418e87b51096062464484ad023a132456c40658e9e0d7c37091d5027e464c03285f2877f03043c4406181aa0634538896915c20efc0308a96877f1d3c6a886b3061e17d42a08cdb26ed01863a7826f154e225c56c8127092a10e42298ad30afa20fc70486b1064a018405f80c501862e6c0c38ac109d613a41df88f280c3018c13a8383068a1fb40d880010956135493e83bf00c2095c3b9807b1dde3e142418f7e89ab0bb413284eb09ca03c42a582850e921f6c36187e710a9114e24a8439095e15a417682650c760d140d884d50f921f343ef87f5050e114c14244d5836215a431d8345042a0c74426884b0fbe206c497915b08a713542294969831a29c44ae8a8492cb0c3c17f4963823a05e240ac103021200b236ec6dd0a824ddc3a4866310291e2e0d4937684df352437091d50612152c2a086650cc609bc08b86af19421cb2395c5430c821e2c39588150d2d23ce25a802c91cb2c640548ab49147049c4f240d591460352261c1851f5d115e1aa835313bd035622b80d504be130c4188a508987097441884c3140d115e22b88a381aa25a43d3811b0cb614de24c861b0765115e06a825f01aa25a43d3811b08ae292c52889fd07a24b942c186750b36194c5279291257a27ac50d81150c72292407d8f6c88af228c3d3811b25ca11742c186750b36194c32b9291257a045422b870f0ade) (ReplayFast.packedGroup 6 0x18e428c8309125e2b4c078888d02f60364057402f8686378c1b4838b07621fdc3f3802f04b606345428aa715a6071413282bf023a049c36a8ad8805f0e94130838306d20d0c6f1838b0ff21f748c683b10e2a001431c88870a324bec13d86990abe07cc017406181e224ba017cde306c22b4c497802f01e212cc19f403d807a393481281e51fad007e00f8005028e018412f825d167a2c045968af10ffe2cfa030c01f000a018410780a7175e2e845c98bb1069215bc1de93a2814f01841078147003e0014053825b232a2cf45968b3f16320d3c14b40a7803e029c030820f000a0bf41fc834f0ade1c8c449889f22721fec2398b5f17862fe2053c061000a33f41a181e30c6e029c60e41e380c2083c002930d1851051e00f8005041a194c8ca814704ba0a140f18baf17422d1c5d88353126e4cca0f1c25d000a08348ca8653036240b4163839505f603540f186fb205209e41a5831f05f22db400c8c1c863f30a400c8b7c85f318f499981f511361f2c94b8a8483c7078c09f88f708a50a160dd922d1e9a0a12163d02d072a3f920a3c005041a465432980610ec6050c10790a50626051c81681b1175e2e845c98bb124820a5e2b793a2828f47bc8f48f071ef6449475a814703ca3f141679064850b47a478391df22423abc0f2906083e311d41b7419f802a00440a0403d807a077c0f58e60807b41740ee8eaa803f0014142825f04ba007c78380cd01b200f40cf41d383a6078e0f181e903b641620f1d02103c63f4a0e9d0991fca077c81e401f850a097c0f891e9003e0014329919504ba149430381d3195e1d5c18341f1850a1d5c0f8420b87d6082c0f181ed1cb9082e82c81e11d4d04fe09f820b03ce07a4753420b9cde07ac84c41f1803e0014142825f232a194c12e803d027e06ec0dc91ef0b4e16a400a80110cd6075414b831f07d61b840a0817101aa0bec0f8413f9fca40840f68e48803f0014142825f232a194c12e803d003e47a409f80cd01b2067e418800a827f0c4417c80d4803f0014142825f04ba0e5401e8391232a194c00f8f07019a036400584670bd2082a01ec19f027e06c459e8b2d15e2081c01e413f827e2e82105c311106204ec5e5800b1f22077c7dd401f80ba0df438a801f084600940dd81b90b4e16a4009866b04160b1c14b44238e2a499405682970c5e486200fc05d0e2a33e400f8bd5037606e42d585a900260054211447588ea23844a7447587fe102c2068e7c88a7033406c800a87f306445f143eba13239bc0f2903c877b18dc5d743a19d2640ec1fc8e8486df4edc748435180a60f2217ec19117ed0be6724816320310bc68cd8b9317760bc45f542bd80fa04e20ebc1d7195a1b0215dc013281d0ade2d383de8113023c044802c850b11e4030420f85f60bf45c9420781822bc2051c0e324250016002825f014507667e48950838f240c2ae40a786d6071c0cb80a7152e0d0c0ec40a38146050c26641c7832e2a120dfc12f025604f2051c207041e071c002864b04b61cdc33683b509de1bec3ae86af0dfa20240518de3037e196c850909b1fce19dc84480d903d639c2051c005076a13bc377875d0d5e1bf41af80bb0c96096c40481bf04660a1432d80a2850b114c5af40a386ea2f0c8a380a2837f40bc0df808d02f5071e002820f04b6081c277875d101228dc5078a1f06d6071a107c20f000909b61f5811a848701ec0bc42078486081c002825f17f1090e10380050e36466c277820f84be0182103c387000a081c277874f03f1081e1c3806083fb0ddc38881f50cc203043b682b7048507e62be8bf883df09b408292ee815f3c1c28540a785f2065c54b4005800a097405380050bc202ba092cd4d10f102be05380050622001440380a706b207bc3ae84251276472c1b1866d1e9a02bc5808af1161e0bbc0e280c11e224c8c81f40af9e9a19b40578b47118a2d42057cf4d024a0d440fa8711015e2e2443c80c10fae21cc85187b305764ce2057c1f50e2206c496080af10fe21144a987d283df00144038359167e2ec45bf834b03ea06c43ae842523962f443368f4d1a3e4b02053c0a7000a033e18683590d421acc0674123824605840a68e38824739c40a58f96814f001412e8211000a029c0f881230afe0d6499e91c3022a07e441892870cda3d340f78a0f239228aa0fcc13b179607e480781b11e8507e65078a57145607de1b783a083e307c450f40a7800a097405341f183162a5a0f7d00f03623d4a092ca85152e2b848e48aa6824724b400240af96a225745e340a792be062c54285f3159500160028635028601842bf81fd1aaa2fe49d0865b0c8a18fc3198d5517f20ddc2bf87171142185c30d848f17b2024c219830f0d661724384817902f60e7403e9324800b12340fe8635028601843458bf9015e196c5c98bbb04ca2ad458c8de3000a2fac358808117e235b429b8bd881030ddc09386cb2442476a002c1b104ca0ddc3888351130603ec14287db0fc21f8c3d591390fd61f0c437877f0e7e07e40fb925f0d921b1405280a7041e020405f8189024a048c15e800503de18642d240818b9e2f6430d81f10cfa020424780da815f2fe432d830917f20ddc2bf80af15d222ac3d98207017e030c0628189030e3102103cae9115221bc18b8401025e04ac2e78bd90c360ecc33d848f0c66081a18bc17502f2))) (q (q (ReplayFast.packedGroup 6 0x68c18dc18f06350c7e56b82f115c50c6e48a82fd922e2b8a17cc09f058e063c47f819305f227b4258883113ea2f0c45587b311521f541b9866d01821ebc00f873d074604741e788850d7e252217cc8310326063c4fa8bc3115620a43d988a90faa23fc1b9866d0182126c3d7801f0e7a47cc1d1811d079e046c1dd888512910abe5518a6505e22a7a0d1c30b0eba1acc0d180ce853b1de402a420f811a0aba04cc09902f107f60fa862b00a904de5e188a5115222ac3ea87b303f9027e04f80c7832a063c559409f832a0b1c04f80c7031e2adc477858901c20692063c18f11fe0c3c1b985890d660be40d289671571027e163818f0b12133443088db1562126c32f820f047e027c3368ab90ec604dc17e910e813f063c0608589099a218455886df0bf22a7404f811b23e6215c3d58821003e122c08e88b4813f162426686df01760c3c25280930b9e331c0bd80c7013e23dc0bf829c841f0d743598d550bce083c55c43198cba1c5a182c63906a61a8a17ec52927690a760e2847f20a2413c3a0829c85f31d3c28d42c784f2063c53b4279920e09e412f82c6815f24a43658127015d0b1e13c859b031e0b1c2b28a6115120d4c52342f18a520a5a163c2c7031e2a1a163c27910ca033a161ca8723862a020cec6b30e9e354431185f524d2150419586410e56067438286010e890afe2328708852f159402a84a125a10a5640a817a84f306540c78a7a84e71a541394253836647a42db424d93be245c4f942498c361a0211fcab7122e299a118c37514ce47345574217a3c61c2a109c829103a44dc2c7420f8c662902103ca950a3a2a4a0f1c5391d79069e25a8107256d051e24d84fc815f499c3b2402f8b0a321436f81a709c9007e1b992cc802715ec251400f800a003c12f825d0026007c5d78b01152e2d1c4478bb0803f004c007801f04ba097c002866d1e9a00bc057834d167a2bc410391b3167e0dcc41b9225249e138410881c503e6229445488ab0c662c3c14a913d0faa1ecc182814712121ca459a869903320f0429740af815e2df448a8c28815f214c4499139041e493c5bf402f805e2a12009c00500262ebc007825d168e097c5808a9710a6026e449804d8fa20eda009c09b01960334068800f04ba007c12f8005009a2cf456f81b10316078c52d84990026303a026c00f04be097404d80bf009a0014017820f0cbe20c40578b3b164a16bc24c81f98c3607e2057c00f04be001400f802f0136032c06680d104ba062c50180138622004a026c34f15e22a140d8863910a6224c44d875710621eac3e58b77042a322418c8b51009a062204dc00f04ba007c12f80050136129424780af167a2df4607865f06e6079430d87d122f102be24780af005e083c1038b250eae186c08082971e6d02be5788a8516ce18e4429861b227d026e002800f04be007c057802f069a026c59e81b106e607940c587d314b6463410980a503c6173c24c8c0e81370014007825f003e02bc017825d0e2a083c1038757020232c410b80d3247e026c70e8f0b03ce077478a8f0d0722174210bcf2b042212642e78b24841f0d349aa40af801e097412f800516fa2bc4542863910a606c444d88310f9602bc9c182168027029c0bd817901c608c4009811883c700043f685f6809b0474183402f95be29c41a7934e801f00bc5c9801f009a096c5af800f017e0344066800517ee2ad41b980bb0cbe078c3198fdf099a083c5f5890911261eac3e88189047e047418d93151bd5083e8e883b9086e2f6430d8499091207e60bb868083c7197c55a857306e60d3ca0484e1112613345fc87ab0fa208f40e281e31775003e017804d003e096c5af8373172600145fb865f0182003c24784a517b2186c34084cd10d621b43d587d1104244f40c4823d0b5e242408e8bf117d61b541d987390c1d003e017804d04b62d7c060865f03f218cc00f80bb01b63f7c26685cf17b2186c24c8f25001e3ca20fcc02f009a007c12d8b5f01762e4c0028bf7069e00145fb8ab50ae6197c8a084cd0932173c5ec404d805e2e4c0028bf7069e2c640fc81b1009a02fc129824d156a214c4499139249e2fe46428bf10c722ad4429889311361eac3e58c89042a2eec18c86e10312133408e9162809b00bc5c98b19049200145fb8639009a2fe41bb820f091e0b0a124c00517ee18e405282bf0b7d083e0178b93163206c4002804d0ec62fe45fb863901b63c1c0008f0b205a196c23e9031066a401a026c02f163200145fb8639003e013424784a517b2186c341886d227a214c55a404d805e007c0fc800517ee013413c8ab4809b00bc00f8b93163200140d8820f01b6161436f8a7d190a3c1c1248001202212645ec85cf0112029c51b84b9009a0bc20fcc02f16be0dcc58c800517ee2e4c31c81f503f20d3c387919e857f2ad43e588d2852f3d64958428582563c0a13cc57317262c640d88639069e029491f85bf00021f343e584990efe226c08d818324be1c940788c3117d5083e05780da83f31f4c0f240a78772029c8fa402f805e063454b41e581821eba017c02f000a144a053c43b08e2364c1cd402f805e0d0c3d281f8805f0da4053825b005e0d0c17b838b0fee1eac3e884cd031a2a140f1c6e10612051e32f80c1047a06240e19304814f0da417b834307161fe43ee918d076200bc1d284cd0362) (ReplayFast.packedGroup 6 0x31a0f1c02f032a02840d58aaf093e299c31d803f151a1d3c0d880d1221a1fb400041ab955e02fc55c83770bb902860ca803f151a299c01780bf093606ac53d837303ea078c16881e50cbe2ae43e987d71d7a1ecc40e853d003e122c8d5811d079e13e413280c701422a720f9c377106506ae0ca81f3114a10ac24d819514ce00fc1e181ab03f9085630d829c83fb2adc2528ce1053907ce0ca8a67227a11e424d803f0786129408d861b090212320f7c12b03dd037604983ec812b06c454d402f832a16241d2818f005e29ec2518195031e00bc53d8399087a2ae4117823e805f03740ca818f007e0c7c2c483a5005e3f8c0fe8215156e11e444d881b070618ec2c5858d26060eac0d88095053a18f432b8617080a07cc64284b8842b07f40ca802f01ba0e6410a811b01260e0c0c7803f063e16241d2823b107e1d3c44b8a9d064a3824063812700c61fb40d882ef1f123fac3cd8257255600aa10ac523112e031a0fec589074a06540c7802f1fc62ae41bb8488805f03742c6803f063e16241d2834b031e06541cc820507d6046c29180c70962232c0178a9d0856099445287dd227a11e4358871903fa03c4427831705d64d8206ec195031e00fc2c483a508763f8c249818f0ac60c7c06e8383093e158c2c7885b10de216440c918d075e2adc31d834b26060eac0d886830cfe085430b861b0cae07cc44b84b98236095c049843081bb063c06e443b832a063c2c483a50876124e53d81e383ea0dcc24d865f092603040f1443d8b120e940ca818f087910ee0ca818f007e16241d2849b08760fac08d829703562ada21dc18f032a2ae41bb8399007e126c06e842b07d614e446e865b1152046c953877d030a12141e783d1018e081438c810b109e0c5c47e8fb885a300fc32e8bc3115221bc124843a82ff05fc16844b3a49e2b72246c1ab15710e660c78398887b245453d439987320ddc2c483a5091a0654558803f087a1634294843a887b06541cc873711b6037606e842a873316241d28195031e0e6453d843d094725747f1449386e64cb448c81e4887b06540c7839914f62ae4558823f093610f4060874f0a524ed4795443d847e03043a78f32873306540c78ab9156200fc18f8589074a236c21e8fe3093e0e6428e80c7190a225c32b8095156d0e66463858f156e215c44b874f0732031a21ec589074a00fc0d58ab709360bc421dc11b07d712941e1c31f0b120e9495793be86bb4bac54d431f832a063c546430b861249e41bf828500590b462bd855d087a004a160c5650a460ab421d858e857f2aa44318a8684f33ec487f84f921c107f608583c309d5068e02a8a6a828f07f454440fd85de0b02034c51d00d1033e0d88a60807f00fc2c484cd04ea03f201fc195102200fc82980cf11b502f605c84a5011e036a04ec19f003646c405e4091821202440bd403f831e064c0ca81a313ce06540c781a310222ac4187809d156e16241d2803f00aa0bc444e811b105209e42328147156509e60ca818f0346027411f82788347166c01fc195031e00fc2c483a5013a2adc1a98a47157100fe13a80fd013a063c12e881104f200fc5368ad7060a2b5201fc27504ba09e40d18811013a063c01f82bf122a0b4217ed1cd178624e456642d186ae099c13a825d034612bc28e827906e60c3404e818f14e62f0c32e88a511564a04417882914d6163c24784a102360bfc04980f102f2136426d840107561a6469e8470857f097413c81fd85fa29d201fc18f046207f4168803f155507f628e818f015e2b8c18f811b00aa07f41d78893014a2b3c3d588c30b9d08c653a80af14c9027604e823106ba06540c78589099a1acc6a8883f0e9e35542dd83eb061e1504558851b1fc62a74559849f024e14742c78857106a1d94361870525561d12118c275100e0c2c07ec25d01fd02762c480cf074a13340ca818f1572204455880fd015e2a7418782670d4a06540c780cf0b1213344088ab1074a2ae407e851d1fc608c424f82790b1e027442b8d23153903f60ca818f15620ddc2c484cd061e2acc24982bf094203f48f9449386ee12367f184898c761e62240c49b07f911e602a8ab6873b2fcc0938bbc85a30154554429f8d6e2cc204ec30f06ba1c4c14f809c857f12dc359835d05a2179c31f8117073a0afa239c4810a05119e18784b70dbe32143328663035210fc6ca870885d31b9c1744465896e1b7c6428cb70351114e2b2856714e510ee34c918a884728fc2118772804300844748e74804300846f38fea8043079c0109026853f099c694881502fe247a149c29f052510ae9278ab8840b0814061843d016646f2214c4a523e9108e308851685a3169c2d48492852318dc0e0415fa70a1aec148815f05a10fe61dc84a508550fae3a785f487830fdc87143bda6ce32421ddca2505e628ba1cac65b17dd0e467d584ff21b50cd6102901081ff0b1c07f8335031e166c0c989f51786229489e89f300aa097c4ef433584be033a17cc5ab0b4e1bb20d1c1a3013e0b1c12f818f019e29bc48b8ada8347027c16381a305f10c6e07885e48347097c0c7883103460c6c2148a748347110c0d188fe85f3027c16382f9031e20c419a8acf1786229489e81a3159a015412f8a6a866b097c430818f06160cd453a8a6d17860dd645587b310520dbe24d801f23e6047444a811a866b)) (q (ReplayFast.packedGroup 6 0x5fe0608ab11212231c449851d0f562084559801f0d12122a04fc027032a05c40a38443005e1594546809f02fe215c996830f0a3a148c55884c9155905fe53d80c10cbe02ec3d58821003e32242d7811d153a2ab418083810b9e4dbc9a9412d8e2a161425886d5025a04c40bf801282e3096c01341478b12110c013802f0e361d8c0ca842b1572126c32d88a910de096c340866d0c36443c2528aac824b15a422440ff9bfe0762076c343045d001e0038222815f15ac2e640a78dee1b62034c3690355019613a80fe80a303b4139402f831e16240d2802f004e192c0ca835f04b629ec27783b523e21d3c37e8ab106ea10aa017c195156d009e09280690ca6019401780a700a200fc0c78a6314d6126c5398637201202bc44d8a7510de024c1888757067642940dc802680cb04940348653005e029c2c4849b095601940c78a6b14e618dc3ab910c80cb01a40538125028e00fc0c78a6314d629d40328a72828f159c2b18a6a824b063c053802f00a20c4401f8a6300d229cc1a7849b024a29d4418875714de0b0408d83b901260374252842d00fe094a092c0a700a2126c01f8a6300d229cc1a78453249e196c45288a909c244f443786330e421a642e9824914d1033e21686cd086902be1bb8798814f063c017831100a2470c067803f01260bfc0bc8105014e194c05781250eae105c31c93f11d69049609280af005e014406791c301260c440bc82ff020a029c49292c703450496028802f238609740a340af80a200bc8e180cf01260c440bc82ff020a029c01f8a99024a02bc571412586ee0bf415740a7894a0ee4053842d00fa0dc2067c18f024a00fc03480af019d04960c7811b005e014403484bf0942186c14e8ae30766197412e82c2819f2a6454784a10429022e045914b005902be01783110eae00bc12e803f0dba06c480f858d00020364129802102f201ec8e9409982be046a034c02f238601460288069031e29b2032c34f00c901a60c7802f019e20c402880af01320c4401f8a7303ae29bc4638069094203c417f8a68819f01440578099031e29d453992c7121102be0288099005e24ec1bd8311100e0d64212875d031e00bc1888a6514c208c417781c514de23dc8204099807e063c53140958696291a038cefb0a2d015604c817a80a3014402a8095069600bc4188071015e414c0c78ad7148e2b52057c71b04ba063c56b8aa323920b0a028c0510a52015404a802f062220c403880af27ca0bfc078818f0ac2033c973825d050d033e5718469155502be0178311007e0d643ae825d239623dc08d80930365015604a8051005e00fc05780cf031e0c440eb8ad10a46015455e889302e244e4927812515ad075e18885290a3a242455f889302e244e425981258eae1b848ea870704ba075a067c18f15aa147456d40af812a00bc1ac8051007e0c443ae8425239605c40d88feb031e046c2918770812b00bc01f8095015e20c40c783530aca291c54d40af807e01440c78206812b014404a802f00e220c401f825d058e063c54581251535025601f80af005e0c444038094815f08ec5d64095805e00fc1ac842505a1014601780511062025402880af00e2079413b818f019e0ddc14382fd075e29fa0f2c05100e202bc028802f0622079413b88f704ee025401f818f057e0a5c14342bf81261294957847a850f2aa48e48a8684ef097401741e5815e02540c780cf95c62b5c1438aaa817b03ec23440af805e0254829831e812b01440178359007e0c443ae825d2396425c47b901f03b6415a028c02f00a202542218653015e18ec3ab911a815f063c2b1849f075e163c4908ae2812b00bc028803f015e00bc1ac871b007e0c4449d875d100e09741b191cb0ac618ec24f858f10b2216c3d0886f0d06185c04a818f0586473456b4095807e4a3404a80d9004102be1ac8311084a201c1684051819e00bc01f831105e202bc1bc827720a601440c780bd15ae0c1412e8a80817b0c4448488930f56079417f809301e205e4034811d02562b2456e9339023202fc05e41e583ca046a028c18f0622414c5668ae3057e0bfc04984a502f204ac08c805300a2097421693ff08f50afe56182db055f097454340af805e0c4401f8171015e0df43ab825d19f20afc0c78297855e0a1c14b8abc850f0a1c48442bf831e0afa057c0af052e046a057c18f15b62aa457180af15a90bc60178311007e0cbc1be8757072e0c8c17886e123aa0c1c170812f13e10bc60b88317031e2a4c1788a8e865f414c017831f807e0c5c0c78a9b060a09741634317831e2a62168c18f05a109de370875723aa0c1c8c3812f064627c4170417186220bfc049930f02f2038c0a040cf805e0c444038359007e1d748e5825d084a16240c782d102e2033c24d809482e32a845678ac908ee29fa067c0d912760cbc18888070eba0d6438980170afe21142d9873108be161c347855d097a05c204ac34b0002423413b80cf00320252168ca9b15262a540578a8a80e31b5c94f865900e223dc0e783d8850f1a7444c87df03c70d2c0d881e2847f047498a423b8a3a2ea2117c365278507f631c8c1e83cb125c46641e385de0a1a0d5c37706e62d8a017c18f005d02860718118805f00bc0ca80a103562abc533895d14f610e42b180bf03c611e455b88930e1e0ebc4108849090e1b442798657190a) (q (ReplayFast.packedGroup 6 0x2dc05890fd109e051a160c02717ee12a415f855f0aee2adc2ba8bed03920b045f242c7804e07cc16d8bf709520afc2af8577156e15d45f681c917ca10e424a82d109821154160c81710420b1a0f9c02717ee12a415f857717ca10e424a859d0126029406d80bf03e60b0216dc02717ee12a42ce871105810b460138bf709520afc2af8577156e15d45f681c917ca10e4425877d058f0efc12d8b6083932f9424a8b1b25fe064c32980a91b7a070487c8777103e13140e44297804e2fdc254859d052e0b063aa8bfa857f009c5fb84a924862fcc2cb858317f60a5e32d8ae9052e22aa0eac02717ee15dc2ba82c507d20f141e38dff10023f242d38011009207540138bf7156e15dc5f28b1b032602a477041d584b6075480b429d804e2fdc2c9857517da15dc5f283ad21990a5e1438027052e2fb42578bf7095220f43bf87b301260a7499c80bf01b60afc5de86cb0a120f3c21986170cd10afe0528309156e05e40bd856d037e03c497f8182853b13c414e42978f6613c41438093052e0a7608e864d07390a5e013809317ee12a432a854d003e4ce45b080bf01b6096c052924f09aa2c6c4528b95231a16fc31988b103250a1e51c818b156d0a0e5f08bf312462e4213dcbbf153a2ed44878bbc84a712bc28f86848437009c32980970009068e24e886681db009c0078085831a01843aa93350aea167425482590aee02140768ac8810b01843a893350aee15d43aa859d0952157c2ff825906d2068c04281b883df186c38e41b9952a2b6c3b883b0810b10e4257808515522b0c09383ad07a2147c7d190ad033e0f1a0d1ca9315aa0d0c31b821a80c3019403085790eb616742cc848f094e12a42a581a304b206340f78add158a2b3c56b83d10c7615a428f8d9d037107be0f79317159107be98b80ed9576094c563406180ca06340f78a9b15c618e41a2836905062b3c13d8a8900c20c5456b4061840a15dc25385970a9618e40098aab05da03b444387f90d3246343ee8061256d004e184801284f70da431c81f5076e09ec3e942838ade086e17b92fa83df086c25381ef068a2a6431c93370cb612642708717151e15ac30b8093056a2a4a10dc28303df0dac17b821a8027129c0f78655032a152c097801284b347641f09015261e05ca032c18d00c909362b98a4283f715cc07d84af04b1068e358924d1c11019603287f115ba1e9454a4065834615e43ad859d091e129c254829700ca29d45678ac506be20b48c9800915ae18cc2b4851f075a360c0dc40658eb6167425484a703f601945358a69050e372a032c75b0b3a12a4253848f0af20d7c0328331232616c43198dcb0cb622a43be886f0cf2185c1268aa109222a7a14bca9b15222a3c92782878cb60e9a0d1c287053a0d0c14b81a3055e096c53a41a386d20abc53a8a890182197c17b931b07621fdc56b882102fe068a157c369263e493a14ec36914c62a6c54c835d01760d2432d88a51152133c89e877d0c6646bc38f85390ad61a64549839b151e126420f428785060d0c14e82870f4a2b3a14ec343052f1e94571428786d2316c98e889e85070da454c8a9118b6224c89c835c84ef15dc2e241f183e211d413b894f0806430a13bc40f271509d67de81851e6909ce5df8b9708da2fba137c84f005a211c28b817907ba0f8a12cc69d05c5094e1e8851f21d108ee1538bb711822ecc28f90ac8463402443840a7814e2ef2117cbdb0a3e2fb20d5c0430235067636d884083272c6c31d8be4831f49e41f040658eb60e4a02ccb4d12522d8a01fc4af0a3e0162017c6390c6e2c4a013c18f00ca00bc0ce822f004e06ac12c803e804f064c01389f5069e15941188259045d08c652389de845f064c4f0802713ea1594182825f0745029e177838c80cb0194017822e80cb067412e8231032600bc9008bc3114e1fa449680650356029c4f24231805e009c0c989f4804f067412e80268357064c4864027804e00bc0c981aa804f064c0c78275004e1d4c1ac837d100e20c449d892d19f2097c27689ef13c227948e58230804f064c12f8027031e08ea126c30903321c2a109c34b0362084a11dc24d13c108c6278813b074607140d88f491efa0514451422f8326242a111c19f014108564fa89e50fe62782109c26505de0e7a07bc94501ee03d607a80f91561081e53381b11519079658381b11705076609591c683af14ec24241b988724dfc40b891a83570194486419d8b1200bc266419582ea05e40438186805f063c017417f8176024c25283b9073610a423889430d5211820b8c8b716c60db45df41478de22322096c93517cd03f636f880b05050376356887c805f009c12f802e814f09941b982ef038a4b6441b409f823a007a017c19502e229ec06e802f1fc6027c55b900901fa224a04fc19502e229ec0178fe3093e027c2b1802706be1d3c41f926915620efc415877d0f6a216c00f858f023a14741b78ab3014e09bc14140fd90420efa06ec027032a2a340178fe3013e037455b825b14f623bc07040dd861e0672063c30f02f1027e0ca8ab9005e3f8c013897104b629ea03cc26501f900be0b881470886009c01780bb032a126c53d865f0182027c0bf81ab025a031c2918aad094a024c06e83b90b9e01e421641ab869e15942c7821310ae227441087230e4218cc34c812d0ba6031c0d1c5af0235) (ReplayFast.packedGroup 6 0x3642ce8253019a034c049808d010e096c12f9307068623ac1ec91b506d605d447e8043061e03b2021c013008604921b5c22b0442024c01880cd01a6096c12f837b0a8a15241b5437b845608840498031016a033406980d904b6097c2cb854d0aa20dae39a820f025603a46bd43438aee374c97b42a385aa23ea129c795016904965e9896d01c22d5a06ec791016b003c00280d301b2024c12f80b501ba0f643fe861702360f4c24c83e3034a049431b84451db90376049825f259202d4007809304be036400280dd0d5a034c24c81a50c3642ec76d8447024902d6007835b019a0364049808d010e02d40818269061e0a8c428887a840712bc21c883904a507fe2c1832d03fe080c3a5906283931b2c0e4419786b20e0c0cb832285fb46f410742ad8ec224ca14ac755250507361b5883281930c3c14a4055800a0c5a010c0210732277c17e87610eaa1d6c5338a7514e6391c6e5865b114a44f462d8a6b0aee4bdc253854b0b02019418785fd14da15ac2708ce50c661a643c788bd1ab202cc02a826114ea073414d917d261a0aa41e582f30206022c5324055819201520e6c29b261a0aa464e939f05e6205412b81cd14c9008617e839913be0dec533859d094e29ac0108a6112e2180c53a875114e5008617e8a6700420bac1878a63010a0d0c4a0930d14e9008617e859d095229a415680d902f205ec150866f00420e76774805a86f70e644ef82fd073a29ac1bd85830cea4b949b686c314e6298c387856f0c6e10542ba8a6d244620c470085bd091e29bc53288931136049c25788351036217c282437b873a29ac1cc89df05fa29d41bb837b14e618dc911848f25aa0974530437b94ea0bf442e8633244624ec247837b25aa298220ad33505f90e7617e84a724450e6617e83990b020644533876124de4d1c3af857714da29cc53586530c6e446c29687a714d10e661cc8a7505fa06445338a6f0f4e29a429380830c360e7440982fd0f4e29a43b0859d091e10521ced13904ba2f0c53043998322299c4188a6f05fa1d542c1819114ce17c497292910b3629ac5398a6d12c2298a121ccf504861dca16bc17d101e0b5c142402784ba009a14bc59b001d009e002839905a2097c1ce863906a6003c2cd8005073215cc14b802709c1107e89f940887db169c6b2429f8c7218dc57541fd853e18ec0fe43eb81da0c4a092c1a502360f8c25d86370d0621b440c913d024a46bc1b243e386b20f760c6838283df127431b81ee87b323ac7fc426da1ee438c13690c2879f0d2497d43c3884e01241e543b58b06167c2cb4027804e3d32007c027001d0016013800481ab009c06a43af804e239202fc02700bd0e9e01392608747009c8ca42f5804e0bd21cfc02712550e760138af08733009c5be4393804e306a1c1c02715bd0e060138aa686f3009c5dd4375804e2f3a1b7c02718290d960138bea86c7009c612435f804e309a1acc02717ed0cee0138be28663009c5ec432f804e2972191c02714b50c7e0138b0e862f009c59e4315804e2cb2183c02716690bf60138a7085e3009c55a42ed804e2b82171c02715810b6e0138ad285a3009c54242c7804e2d7a160c02717f10afe0138c1c853b009c6144297804e2dfa143c027167d061678781851f2908be7598acc83e73dc47ad81df1ea1075681a84f91f15064e84781df2071063e013818b01a9051e4458432814f0644009c027028e2f6c0c98bf317ee063c1178575266a2fec32d8377002613ec39f88a90efa06142d74013804e2fdc0c98bf3028e063c117857517b6149c51c933517f60ddc32d81d50d3e2e540f98ae911561ecc00f8b61040a004c05341f3804e2fdc117857517b64cd45fd871117ca10e42488ab710461df42b888a90fde13d439f418f831e0a1a0ebd1d907be23ac30586051f6a3edc3388fb283ab009c0c98bf3028e2f6c5fb92f717ca1dbc248418f804e064c5f9814717b60f445fb818f17f6160c97b8be503ae07cc24888250ef6075428341f3804e2fdc32b865f26f22d820ebc02717ee063c5fd85830d86075c32b865f23c22d820ebc02717ee063c5fd819317e6075c257859517d9075e013819317e62fdc0c78bfb0b064bdc5f2814717b61244412877b07a2140c0eac5ff0739063e013814717b612640c98bf307a22fdc32d837703921b0c3658bbd06121dbc24885af17ca03042538b61031e436a0e4c73f114e22a43bd877d03ae14020c9c02717ee16040a38bdb25ee2adc0f98bed039216742cc854301b2075451c8193078a20043b5817b061e03f45ca8bfb22fa186c07d865b1eed064e013814717ee16040e485990a86075451c859d01a2035c5ed92f717ca07cc5f683ad156e03f45fd865b052e096c58d81930ca602a476b429796c219b40608f1683ab009c5fb81c90b3a16042cc81f317da051c5ed852d03aa0a720e4c02717ee160497b8ab70eaa2fec0e4829716c107265fd8be5028e2f6c24e81c8852f009c5fb858125ee25c45f241f3804e2fdc2c0934725ee2f943aa8bfb03e625c45b041f3804e2fdc2c092f7156e195424793470eaa2fec0e4c25b17ca10e42b88b1b032602a49c0845883831ba466b4147956e02dc0c58a38816f009c5fb82bf0aea2fb455b857717ca157c04984a9052e2fcc24a843903920b6c0f982c10382115431983ab058e0b4421a8451098e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc55c81fb1211043e20e8ab1151a15ac47184e0821b002412f8077095216743ad80ed016e3e0412d8ab317ea1e1c1aa857309c20a0c31992d2816b0d54312407784b6097c03b82c7031a0b4203bc25f001e010c03b80c10cbe0c3c05a87b10f661f54455823d1786070c0e282c107520de205ac963003d01de00283dd0182097c12d800f0012010c1a48603031a069425280bb0b9e00e41878179023a007c11c87b3070222ac1d48bc305d900e69ff807708650026021825b0012003c01c830f02f204740c682d10cbe063400f82e30f621264437824880730024007825b04be0b1c198861b0932030432f8681076621ac16087ab0fa2007c11e811d038a00e41bc401da37e3ba400e801102f205cc187811880d3178c2ac400984b6010c003811b016a002424e8069021a043c0c68369150e2b5421c83bf16ca03042b48ebd104604740e6831d0fde05e457184ad095e0c2418785830eaa03f40dc410f8af2025c34680ec821b0d240d140698cbe195c05a825b00d2196c0c4406984b6010c00380ff0236160c3aa810f127e07fc11b92bd00d2057a004c0b504b6010c00380ff0012197c08640c78cb6197c5b84009816a096c021800701fe046c06387510cda1d6c0044125880a101c75440098012436475b84072239031e063810d831a29fa063c9050932092443588750f561fec00f823f241102d612d8043000e03fc08d825f0932186c05a8b590cbe0434340886b10da1eac89e801f10e20474063410d96b2197c24c875107662f9a05ac11b04be096c30d8499021a29ec05a80130ea20ff45b1410d82361264081c65f03f20efa07fc4a701761e3c1a180db05764c1a05ac49d0c6e107a034c0ff078a0c84467406586d20dcc16340078086096c12f8007021a003c032806925ee129c05d878f0686160c2c086270b3a036c11383b901da1c0418485fb2646405c08d80b50203196c32f8b62816b1b1c4a34069800e0434007806502d602d4034810304be096c076859502ea197c336804306124c4c13d8013038a18dc08086170c360494254843301b64ffc1169060820309d4380810082eb097c076825b02e9040e12f8007021a02d4076800f0aea096c5a18b5914f60d34081933516c5040e24a865b04be219c989801280d3097c003810d016a03b4085800f00ca15d412d80bf01a2165c2a58583117e040c5ac8b6300d21772081c25f04b6003c07680430b2e160c32f8627020605d618483d282071e2424a882b00023a5c3ec81dd047902d6003806502d6043400793470b0212c447c40658086001c086800f02f204742ba825b04be4cd4081848f094e035c06880652626004c05a8be7132203845b140b58cb602d400f8b4316b2238c4334065841a096c003810d001e15d408e933502160194346884f0e6a10dc0be81ab0cba05d20d5c1ab038f063454341ab831a0cf453f417d82fa06260c68a8882fb05fc32f817c82ff0634571417d8826063456741758182453400f4103800e0434007857504b64cd4336804302f2047412f92450b2e1674076854b0eb6004c03681bf01b602fc081817f0f1e0d0c44286331df219bc0cc87090c2e033c3d687b1227a21bca04867b0257196c55c4103816a033e0348188816b1eb43d9913d115604b480487c1151901b612d825f11f6455406d80bb044a08b41e986370a49001e021817b000e15d4028c30f001d001e0038043016a035c0bd80510a5616742a5806c816b001c021825b016a12a40bd8173248a036c1849154816b001c028c4d5001d005606780da800f02d4003801500220144021817b02e60c240a080e7a78e1bf49a340dd8672071a05ac57500a1001e0038051801e010c9af4007808605ec003854b09d2139c2f183c9094e0b32003d2f72266010c9af804302e603ac32a80d701a2154c39a802d00f604bc258855702f6166438092f7016a096c12f80ed00a2004c3aa86fd070a0f4c2758007180618dc01240b5a6260012021c0b500861d6c06e404384a602d406680d301b2024c04680870b3a0e5439a820f0086061c2ba84b509d2139c37e86b502ea0f241b584ce8087034c06680d9016a0e5439a820f04a6024c018808d04b6097c021816f01c6039c983822104560d0c3cb83d9070a1b8c0d540e7816a033406980d9072a1cd41078043020603c41298093011a096c12f84cf078e039c39c80ed002600fc228811b02560d3c1aa8a8c825704ac28f8bef252a2d6a095cb5d17ea12741c4403f97a62f7c5f0803f1719039e04980d3016a033406c83950e6a083c02180e301ce040c129820d025605f403241ef914a22b489e87fb0716316c17b818d152104ae06980cd01b202d41ca8735041e010c071825b04be094c0468093099e0f1c073810301e2004c139812b02fb160409a85148257004c267825907a6049432d8283090608ea021c0d3019a036405a83950e6a083c0be825304b6097c1bd84cf008605d409580e9070a001c61580cd016a0364049825f04b6034c129837b099e010c0ba808d072a1cd4427820f0256167407681ef00250e562a2918283df049433683c703de0f4c377839483df19b41e981ef024a1bec1cac6370932441c834839483df0f4c2b7811b0e121a640f743d397ce2d645f087f31769010e2ce8093061e1bdc380816d073203b480a804287332324921437b816a) (ReplayFast.packedGroup 6 0xf600380d300460e54066873500920d6c01e821d1976167c2cb854b00821ae447688d5099e0224113826919d10106024859f0b2e152c15484e9044e1e3c476403d800e034c0118395019a1cd42ce825b04be1bf43aa87010dee0c0c336838518c600f4113828d0f1e35a201ec35b00924c84155823304d209ac28785df011201cc46b83c8800f008c2ce80390006096c12f87b90f76001c1ad86fd0eaa00d437b8303248616041c285430a920a3428882ab00fa46a2003c7bb0f72167429a8313059e001a011c4a709520f9c06b80d90072000c12d803d0f721084029876b246a137c1e485750b521764020859100620374119832706b61574088802308810106386870324ca00aa01ec4a709520f9c06b80d90072000c12d803d18060f1c1e485750bc601042cc93470a9604ec274866706660d6c40640418792169c1e3857518060f9c2c88031008232bc00387ba8083137c91d80dd008100f61f380530b5a492c3dd81d105a6039c1e288010bc6001c38140398006035401c822725d100e600180d5094e02ec1a180770006035425385770176096c12f803d2256490c978866d0b3a165c3c7888501621bec37a87010a9608ac01c93e300ae0b942d683cb22d2199a02bc13b0f0a015c0ed83bb01160f447c691612091022e823905509fe3e3a02bc057212a068483b405789a6015c08d83f3211500e6213861d01b60674649803922aa11ec3c2808b03aa134c0ee8e728117256491e8a1680af134c83f403d80060354253857725e2097c12d800301aa129c01e80570aee490c058818d0429015e5048a3b144607140608836807b000c06a92f70006035412d866d110a022c03b84a70176097c2a58581198218cc32581990b3a015c06d8d3110d20c0c37e819d007a045c30a85fb073602b41b4896b06924bec2b9856b13d902b651c8a170d3a28ca02bc0b1033219b4066800b04aa185408b819d0dfa1aac35488f1022a015c51c8101021e28ea02bc66d04fe02b402b81df01fe13dc81a40ad83d2256c0ed8f5d03023b2a045c25f04b6000c9ff807701aa129c2bb80bb24864bc433688850b2e1e3c2a78551044208ac151808b019a318c0058199015a033c058c0b11469033e06781e901fe134c0c240ffa1163c4c23e907e819f3cb405e90ef09f63e9205ec4f709f23efa058c18d13dd015e336909b20f2427427b80568117000c06a84a701761e3c11582210c6615dc2cb85510a9e4bc412f825b27fe325c06d80ff28160aec9918d15004602b40cd811102363bfc04580b10b6a07ac847907900be4272058c1e903ce256c70b81811c55022e5048a3b0c360c6203bc00301aa02ec32484ce80db127408d4043a0e6421c2268ed0802b06440c58aae8013064406a40078e021efc4984003802a02f41ad8077001212a41ca804304b6097c7c0830f0cda0e140bd817901c602c40be85490006087c116813d18de18c403e88e68007096c0048077002a010c05e830f02f202c40be855f0a92151c048817b04be12a47c0838500da022c1a4835b000e036c0018201067e0ccc31987930e4610d444d861710de19ec3418495018d02c625485770176173c9219154802b022c03680bd06b601dc00484a90086096c12f830104ce05e408e81bf0266036c0a380bf002a1e3c3198227054a1a6490388930f56033a045c0bd06b601dc00484a90b3a010c12d808b0aee02ec3c785cf2486089c01c830f02f24554133815f0549022e05e835b00ee002425483950086096c12f817d0a92022c058821f045a3e04187866d02f605e43188815037e04b2045c25b00ee0024254804301b60aec0be85490a8e022c03680bd06b6097c7c0830f02f605e40018201002a0e1419f83330c6605fc0c6822e802b02f4187825b00ee0024254804301b60aec003873904ce00540db83cc82fb02f400480770952001c021825b24860c3c048817902fa036c00a91551c7a0f320bec04300ee02f400484a904be0c3c0bc817b01c6096c2cb86270aa24bc41ad8395043e08b40df813d0c6204b61c2807d18de239a036c08b0012097c03680b6811702f41ad8077001212a41ca80070086096c2bc87511366490c336808b0b8e087c11689431175022e4d984a901b6005415d83cd2762191a036c0bd06b601dc00484a90b3a001c0218f81061e05ec048817901c604b42cb92430a9e15440368267011606fc0db8201002a0b5419f83cd0f1e089c9cf815f8df634c2096c04300ee02f41878179023a05ec078800909523e0412d825f0abe15dc086810102be029406d80bf016a04b489d8be682bf04341aa81830f3e1ea489c889f186a04b20a3c4a901b6005415d83b50b4e17640a3410d94f623bc0708aae817b01dc00484a90b3a001c12d825f1f021d6c08685810e72490c97b855f017a0d9c0af81c7069207bc0bacdcb0311057e2af815f02ea22a43be818d077e1da20bacbc302fd057e1a481ef02be0bdc1d892fb0c6e2f0c60c415f831a0d7205ec0b7020202f413d815f038a08c417782651102224a05eca7b16b62d0c05e8b4c821b002403b84a91f02096c12f80ed0202002412f8077095216743ad80ed016e3e04003825b021a057c11888932272238c312812c82bf252c5a180e117190436086800904be01dc254859d0eb603b405b8f81072a001c05d878f233a18cc1d5810f172e)) (q (ReplayFast.packedGroup 6 0x16140e08c850cc610fc25b81a90dbe20c408d84cd1faa042438485db00de09bc1028499095611fa037c06f00e104fe41880bb80060982055c93f0eaa1b7c93780b10a7e459446440918a5a046a01dc4a9012605e417f8007086a10842e54037801e0014001809307d2050c32983a30156187c01d803701ae006c04883cd107502ae09f820b058a10c201dc0050006003c1d18653012600ec74e80bb03ce055480c403b800a000c00783a30ca6024c01d8eb5214a079c0aa902c8077187c00280030746194c007809307d2050c37a86fb015605541548525021248cc1e6803b00be057c83d403b9c923ac401d83a71cfd057e0f081e700be3f4c9198ffe82ab000c0488f86806f3bac7618e191dc23b4416281ed1dae3b8c01b86fb074e3b9a0a9c5db191d02f605e8fb309fe445a0a8cfa521c613ec87740b18b0202c203fc61300fe16048d0414d82f61eec06a414b8eb600120a3c14702c6053c71c41479f6e052c74f40df83e2037a07ec44f198501a66018069079102de5958743165d016e0108179023a05ec078805b094e488c2ce8f81163a1d6c067924f25fe004c05f88a50ae6036c3d0929c80b705e408e805b0ea21d6c3a1859d0952046c086811116262c7458a8b170ae21c44101405b82f204740bd80e300b6160c2ff87550a7e4cd414a811b0a86157c07e8141261e4db40098b13162a2c5c387820280b705e40bd80b70236051c3b087750842016c7748216828f4bfc0a38012816f1e9c05b92ff028f00bc1268b1c816b050c05a413d80f60b82096c29b2739020e041811a824b0be465a40078866001a091c0431d9a112c7674117875a046a089c5830eb217c2088c75b0622217400693650006018c35786210b45040e1e28fc90205043e0c58ab2821b1d6c3588e090bd64f440e5859c82071abc16c40ff8b0200f445c4007800e046a07bc1c505de4b5a07ac0c104790226257924f019e2294453869b0ef611ca02bc3af067500e61a483532779001e00380570072022474340f38c7624f2073c14b1c5903960c5832281bb15e400240cfa276493a05dc6530746424205ac0f701ea2a32058d27b0b3102b60568fa320ee054474340ad815a3e4c0a98e66815b05540b38e328047008c336408980ae0fd474d407380024e948f68e5680af001c01c840b07e63a2201cc40f081a0f02003c3a1207610441fd90dc8007001c001825f0999001e12d825f0072001c0c5865f032229ea003c0070a7e00e408d80070b061d542f8859d04b6097c24780150322062c0818a7a804732b429f92b0800f001c01c80230a9a1604039800304be0054020805680e7129c13b405784be096c0c8818b156629ec0908b648083063c24a8191155d008e12d866d000e00e40118041217e036402b40418046096c33680070072010402bce8102c6431a020c48f0046096c336800700ae046c02090b307e6431a02bc0cd01a6008c12d866d000e00e41ca90c70e6a056c0a780891ed6038c7cf40419df6434420590c68047008c06c825b0072000c12f859d25ee1d6c039402384b619b40038023091e010402b811b0b3a1c0421a40418082015e1ff84031d3d010601c8123091e001c001825b023614ac02093ff00f6474c2174041824601040ab81611eca40fc0718113022a06d40ee8fe68083048c72f8e7102b238bc0718113022a06d40ed8e4a8047096c33680390082008c079812307d2015c77480ad1ce2059474f40ad82c20fc483e404184b600e433680411d2e058c87d404184b619b400380390952010408d80570e020e7202bc1251d3e102488a40418236020c05d40239d2e058484440078072000c12d825f0046167401e80070082165c97b86550af2108405182c524260454072835b054a02b418188f900ad02b60118f808083001c02980230b3a00e4001825b04be153c2a885830b02189c02080b10b420a3c06780ad0169033e001813b00ea0b2c11440b5816a02ee71c814f1d3d02d60a581631f0607ac3808fb28163010412d86270b02160c00380230072097c0588053000604ec05180752476138c06d835b04ce0894152404184b6189c2c08583000e00e412f8889008202c603b80ad8322040203bc0ad00ed0106011859d0dee0102056c165029a3eda03bd093029e3e5a020c0d30082133c11582210b02095412d86270b0615442a7800700a6008c01e859d0006097c37e8701051e0cfc34b83850592185405a4057814e002405883d28083008c2ce875b04b600e4001825f00e500f62a18f4e800f001c02b803d0bb21ff41e185c325ed00f602b825b004616743aa866d0eb600f429a800701a60e540668735009200e4001825f00820c4c37b80ad1f9618a420d80890c2a09c405380b5001201da05ac643099d02c608080b5021902b602480ad0a8615d42bb91c701120f1a056c0490b2e152c27491c701120f1c045d307099d01063848cf70082056c0ac81931fc1015e011859d0eb600e4001825b04be015c039407783160432039c18f001204340534057800e008c02485e30b3e490c12a859d0df61bbc12d87550cda034c00184cf110a015c1fc81ad200a185202bc22b0442001c0668023007a14d402485e30b3e490c00585970a96167437d86fd04b61d6c06983950e6a00e446a86c1011216cc34880ef195e01040ad8159032501060f981651e95) (ReplayFast.packedGroup 6 0x1e9c12e8003009a2e0457a8a89021a003404b8743125a2dd434c8b4b16f62d542b680fb0b8212bc0f1878109b50136038803700121e9c12e804d05862a1c3a1892d06ee2a0c02a8a7880e300dc00487a704ba000c579810d0e8624b41bb8aed15de2b9402ac64f0f1a196c2e081c8809b00dc12e8009009a015491184a716dd01563d387432446129c088818e809b00243d38761088618ec03680a926ae00243d3876100060134329810d012e1d0c4968111022a035409d8edf01b21ee2026c25d0cb619b4772403780121d8412e80030e3601342c080650be2194c14f866d225a196c026806504ba00243b085810be2488c00180d70e36194c14f866d225a031c9a387a716ea2bd45448ce126b602a45a580371dc5013612e804d00aa28340c58a8280ab000c12e804d15de00243d3876124460c4406c84a70eea05ec5b5869906362a0a026c71b00121e9c3b0825d00060134911831101b2129c3ba817b02f2194c14f842123b21e348728e8b050242c2026c0090f4e0974001804d13ee035422b86390226278450985730cb6193c8a0404d80121e9c12e811b009a015404d80090f4e020c038409b8b2a062c540407180121e9c67080710ec20974001809b16ea2d2c0d8859d082e0364722409b80121e9c67080710c721c6c3b0825d000619b432d912d1b4244a2038c0090ec209740018aed0b2a167457a848f07f9015612e8533031629da026c0090f4e1d844998037027633840908fc0808b488c004403986a606c417d80f90d3a0a2c057403784ba0024156927706ae000c3b087a7012e0c341cb8da106560ef409693670d721bc4310859d27b6181406c814d016240bc01b8b7916e6170423d4037853e1492013c5810aea166425893c709ce178c37e86ef029a1b9401340338536408c01987e4804f0f243378045029900663eb881d0915003e468883a8013009c004800507b90026007803900120c04013804d003212fc002800300aa0ba41d18071006e015e44d886f027d0156013838701750026013804d0011009e026800300ae0e7c9de8055062a03840134057809a001402b83930026257401340578006013400283a3001e00e400c856b06a61c8c44d87cb013608d499d8057060a062415f821905d9026e001804d000a0e8c00c856b06a61c8c44d881b004e0cec02b81648073013400280030746027c04d8019097e00e4009833b0ad60d4c391889b10de039417582f501ea00dc036897281eb0de4002801300ca0b049a182f081cb001400c809b000601341d186530072004c2b5809f06a61c8c449913906f20cec25f80e501aa047c07a806526820b0207ac45b02763ed201cc09b00060134002801900720e4c1ba819705e6039602680050006194c1d18019097e003c18790a50ec6019401b9369022e41ca01cc4bf000a063401c82f30701027e04d804d003212fc0028003277a015418f82f30071026e0018005009a027c013809b073e038418a409b804e00640018005009a0e8c04f856b06a6026a04fc027062e25741c9404d801e000c026809f004e001418b81f50b36244c14e409f800a0f8c026c00f0006039431c816d02de0a1c5e188ab0f6622a43ea865d009a4ef407a81c3038a0c7c04f82de82df000c02680e50c720a5c9de40e5809a05b4001806f003215ac3918893227203949de8bc3052e0a1a072c16d000601bc00c856b0137026c391404d8006039431c816d070e000c03780190ad61c8c449804d074905b60b68369004e000c03780190ad6003c26683a5031a18e41688723079e081444d82eb10de0bcc1c082671a5220544b2813e82db009c1638019000601bc9de82f110a622743bf84cd113621bc31c856b001e04fc0b6818301e225920b6c205001e02942e780c5102a259209fc64f12e503960c6802080df0d541a98020803305b4007859b004e003c1868357000a000c1b9813f0d7220440b781af054a098c00c829d050e01bc1764019803203941c1401984220d4c00c413f800a0d8c183835f027e0c120c4c7570c1905be0b7802107060bb43e3887682df03941f7821082db003c001816d02de0d920b6c16d02df2044266416d831a0b6a0a5c37f04f902f61888050809301241e385752265014602880bd02961e42031c2f90de60b6403186510b721bb205ec05106120c3c0c98085012606240b6816f05d6004c06c859d007a1bdc38086fd12aa011c670819b0332405405e4199972209940cc419b854e25345dc4199956637ac5f4419382da014404980d9026b160401e81350731062602884a70b3a4bdc2a5808d012615dc0b786fd09d2034c045c08b02e10616253859d25ee152c2bb8171099e1c9c68c411b8a4e046a0c0c3f7023505fe208811a82a3102c08d40bd817a05420bec34b124d05c6253834282cf02d44a241658ade0a420b0c36702e1037606e8336812f025c002415f80220f920aac5b10b4e000c32840ab8bb20d42032c0ab00c900e601c836922d601c209fc56b0ae60b6a032c065001d01c662d83a30da60dba032c0ab00ca0c3c09f40658156019409f406f86aa1c3c3db885280cb20c4032846701750196055883100de11940aa806500e206341688895023a007c00187b100421f541db4071800a0d6416382f101821be40384155815604fe41884cc80e3000c9de406f827e3214127813f0156))) (q (q (ReplayFast.packedGroup 6 0x33ac0b48d24801b035400b830102f205348a98133025e003401d923313e220540848003000e086c303820901ba00fc00780428077053400180090952476410d8097007e010a006c301001205e4099915300020034254936923b2026411b814b01750036180814d0212454c000800d000e02ec1bf884300ce08da006c30102f204bc0a681090266454c001800d107601ac1e6400d8006003200ec02f0085005e01d80d5002e007400484a9248615e42ce803d0126000c329803f00921c0421a829b0049009e00080ba803b002400b8743002e00ec00480d5000201440138047046e1c0400e80b0808f002402380278b02009c9a384b102d623e2023c00100a2000c329805701ea011a02bc00100a2000c32983c7078a00442d391b5007e018a024c581147e22e415940178076035402b8017001201b402486eb0006194c06c8001061e0fac017805f00c73384041405f8e021bfc05585eb10010126001806d0ca6000406c830f07d600bc02387012776012200bc0570012005c011c10d0205005e004800301aa00ec02b806d01b202143a885790eb6018c04e801700be02a4011817f283642b2011c0231d0d02a61eb853127aa39ea02fc0a900be3a6c6528e7c80bf017c9eb90c2815342bc87182811d11027637f88af0c4205543964017802e43bc746941b21690216187810d04b1020e753911307aa43aa006c3e10bf60032036c0090b3a02f4036870101be001c15b83c880af00ec00480d5000612a404980830b4e021402b842c810b020c2d380090952024c00185d900ae001a041c001001212a4049859d00da000c0de830f0eb61c0432983eb086600bc51f802480db067c46c870101bd01ae2d38057a342222c00640498006194c07a8eb521e64f5c86b4047808e3a7473f81291d4d011e02390c502fe433a023d41b0502444a021c76b00863a2c74e8ca51cfd010e02190c507aa42c2021c28127ae439201fc00301e900ee00480d5000600fc3a180430952024c44a82ff007603fc0a980458006194c02340438012160400080bb008649142ce803d01e6011437a801d0a2101160a6876b01bd010e00487430b02000405d80d902f2053409880430486092c51f8045048a22e42d985a708c6181c38485550aae0a4c3604043801203640a680030e86194c0218153008f03d4292404381b2000c32980f6807f0354001803f01a602740bc403f8006035400480f90ca6000405d80fb019a036404980871f0200f41ca84d1008e015c0059015007e01ac024802f0106010c0a881492189012632980c70106010c0a881e92121010e024826c807f000c00480d91f02015c049859d01f2194c01f8043010a0aa437d80c703a5010e001805701b203340008013005e010a02bcf0722da04948af40438ca6002c02182a90df6074a021c20700ae502201fc093000202ec066800901b20e54268820f010e00f402380030ca603c414481050dba03b40058013005e079401f806d00860bbc05440fb81aa03e400080090176000c0bc814d033e038c0a0891d00f6036c25480fd0eaa044c08b88911f0e03ec042939f0bd9045e38482f9037a34c2089c14d0df60a8469840fd801203540bc819f000202ec0a680e3123a036c25480fc82230c948be825681fb000c0a68775054205e4071814100f606ca07dc0030ca600bc29240f980121d6c04b859d0c5a0364086817904460532041d0f922060f5c86f40498106433a023c047030e012207bc20b01eb031c01740f380120e5406680d301260234268884f0269031e0c680c681cf05e40a680df01c6135a021c04301fa048a05bc0010006194c06b80b7019a036400a818b0002029c2b7819101ca01b42618f2681cb000c00080a700de002429f80e194862ae206bc191005d031e0798020805f0004001802f002502de05b8157028a38da05bc0e71e8d02be1a38345004102a676e90bd022e0ac204fc18b03222ac204dcf7302b24242041c129194a43aa03cc079147606344fa407981aa0cbc253859d0ec20cba038c4a726e901560b381151ead0016002875b13d20352026c279072213ec27b8fa0806f00dc02684fb09fe3c72026c5ef1de1011616e8422806f3c8479884f91de900ae5588117155d008e73b81291d1100669e3938d12a9005e00b83d7194a434a00bd11727aa432a006c01b01b50006004876113d200243d38037001a000432e8045091e33841d9400d8012117412e85ff0b060df43a6859b0ec2000c0118cad03761e4401540018002000c32980090f4e00dc12e81fd001a19b4327910701a21a1a006c65f006d0006001803700121e9c972874304ba19b404b885d0c6604344968001001a006438d865f0c9e03040268055077e394429e9123016e33840e284a7002e413c303910480ab197c132836d104a20ac3f487d901ed01362e084af024e1e343b38c888033006458287f315fd0066327865f076e1f444358ce10cf9003632f800d170e2bdc060864f0f1a00641db400d8c9e03040068b0d19c21e3433e8177091500360fa83b70fa646340be400180060024006912f25ca09743368037009a197c5858b850c9e03040d88f0501a20002026c055009a1fcc5d24055984607dc59c404d8cba472403c8b32806f00dc004825d0006013408992e50bfe16542cd8af3150e2dbc5a98b7304262d22026c0370012) (ReplayFast.packedGroup 6 0x13c400b8021003a007c30280de803b0024253801700420014216811b0039008600b800901a605c200bc4f1000a005c0ae80210c16007a010c01700120014278800b02ba007c001809707da169c253800d028600f426780b901660f2c1ed802d0a1e00840518023828e006600c800480431eec01a80ee803f050c8d08dbb00fa1ee200ec00b001a025c00281210002029c0c8818b013e022455c40178012002c006809709e200140a18001002e04ec2d6803523ee1eec06984cf0c660b9c77b8341014e06440c5809f0ad6038200bc009094e1674005800d012e000c00984cf244e003e00786f7000a064400b8076801f00340028121001e00660c8801680270024253859d000a032c069800718121c04026803708fa02b2007cfa71f6e13dc7e3400d8012160c3aa85f1001613c40028143001217fc09d800d012e048400080030ca6004c017853f031602dc015876b1f39002e0018001000a003c053800b032200640108a8d00722ac200cc18b0009002e0028191001a0004002800f014e0484278800b002f0014000818b0255002e0018417001a01bc00280010316008455c82070c720ddc31280cf0e2e228400a80bf0c2e3384247800b0569003e004875b002e382400c862d001d00660388008802f004c004875b0af200140008003243e00642908017171d006605a8143022a3d440c58206802f00242bc875b0006487c0098001000a050c58a81b100a9004e0c8800480233fe41ef8006801f0024001810d0ca500362ca8008800b003c00680090022003c000801913ce00140098573000627e400b8095142d001600780048033003c004800d0022005c00782af031a278a00bc017001e0004001801913f2025c00f4019801e005c0c68003004218e404b89f2802f00240068cf3000202ec0078003002e279c0578021001200342538079012e27cc4f3857709ba4cdc32d864f12ae1c5c2709243071e185c2b58c67077227b200bc097031a000400780132812224c89c8017249e01e200bc00919e60032008ccf300f1003e004800d094e000c679859d072a003c00e80230032029406580b30022009c019830f012e05e40bd840101e2205403e807b000e185c37d8c9d273e095c32b802906ee2ba445288a9115a1e8443787fb002e19ec0018021006200940578782806318e455440298a4a000c012818d004218e4571402580120004001805b003f18e400940178002000c97f818d030615cc00940118012129c679859d003a008c00c8c6b01be175400186fb0482185c31980cb014a15dc921830f012e005c0bc939f193a46049f1840104ae0044454886f0c9e1a0a008c00102f2047400180250f56007c0084025800205840bc811d00061f1400880c1003e4d24004800100060094010818d00b500460ba8ae700b20042012d23717ba040200cc01d0046000400c40238012129c1ca857701a6024c0468028803b000c40840198176002425380db040a0314064401197722fd458b813716b9003e006800f01260024253859d0aee490c00b83b90012003c97b854f0aa2024c2bb84a72486057c00080bb000616743ad83610022173c00b922b072a49c467980190802007438080a102f500760768001001216743ad80130126000c00392330a1a01f48f1814101c60bfc1758073004a19cc31c8677162e2c1c58e905b224e0ae4040401982f205cc3808309261e001c51f91f900e60094339867704e9005e216883b086a01f438081788023091c128891d067e1e5c0748172801f003c0088009094e0e542ce8577000202ec11b82050e0205e40bd801708020c2c029846e802f003c0088009094e1674380817902f6038c2bb924301da00043ad80130006016c37d80bb072a00cc0a080c500f64c3c06d880308d618e429240118012129c2ce8001019a034c05e808d010e02ec04583350dea1bec1858195030e0062007c009094e4bdc2a8854f0002000c00780cd01a6182405e808d010e02ec0458335041e06540c380e9030a0d848dd864f11e1003e0048577094e490c076859d19e6000400180df000e1e7492a91d90bf605e406d82eb08d6003c05d80310eb6004c31c8b17160e2be41c68b1c801f001c92a8024801b000400480d5002e0034007801d0952036406880bb0cb203b4008802300764954018403b8132300c0314023800202ec004802f0ea200ec3de8023013100ee1bf803101320f24088806880634af468791d92019004600883e10132014c184814c803b00242ce8395001e000400183090eb602ec1b0837f003a00c406680c3018a0ca4073403186fe036c2688093041e00c416b401d8012000c06580d30036039c0038179029a061c32a850d00fe31e2007c0090002000c8f4800f0b3a02ec1bf801d01a60c2437a875b0cb237e40bc814d050a0d8432980ed00960464017865500ba153c16a8044803b000400780bb06fe00241ca859d06121bd493c8df9050a00ec06d8659029a007448e8053107500ee06682fc803b000c004859d0eb6194c184837f0dea0a1406d8659029a156c48e80ed02160072007c0090002000c25480d901a208dc05d837f0bfe196418480611d8205e46fc8257039e4f8c31085d705b20d84017803100ba0b52006c01701aa003404380d901a603340048003007a0e54007820f102a0762007c30104ce46f4268832d064a)) (q (ReplayFast.packedGroup 4 0x48bc075801301be3b1415489550589004e20c883a800f050c09d8267006a16b404b8653085a001c2ec8f87079a02ec35c837f055248bc03d82e10dea36a485240118012003425480030016025c0078005024213c40a18011002e16b401a8013085a001c2ec8f87079a1ae4154807501b5004e278800b000a048404b800f0026005a008c003012e194c00280110026035c7da4013828600d403e922f0f75004600484a90b3a025c0028143000610b400385d9009e3e1c37d8701079a0aa40838017003604e2006c00f0016001409084f10286002408d8013001a001c008813b006a099c00e82410b3a1eec37d86f5245e4e7c09e401d801e13c400281210016046c009800d000e050c00885ad23d6000c04b86530002114400a400d8016003400780970033123c00280010006029c00a801900de219a00bc0030ca600fc7da4013812e075a008cfa31f56060471a400f8026001400b800900161ae400e83b9034e129c006809709e2050c001859d099e0fb491383df00223fbc0074011802e002400586b9003a0ee42788003012e004c26783ed094e0042009c005002e002400586b9003a0ee40d384a7001a13c40a180d306e2007c0098007027600d403d824118120a6200fc0d3000a050c68782bd0045007600484a71005005e00484a7000a) (q (ReplayFast.packedGroup 3 0x43a001c0050286000400180090016003400885770aea164c329803f0082003c87c8163029e056c74a8faf1ede023c8fb4011801216042cb800d25ee019400c400f800a000400990f8801700242c0800b0be2003c2bc80090b3a0014000800909520044009c091013d00460018653007e446a007d26f001100363a1800880174d1c0044007801e002c04b800301ea002c0038003012e003c3298005024213c40068017006a222404d400d8016025c00780050236001400081910316029c00a856f01c9001e001800b012e003c3298005024213c40008009001a12a4008819102c600bc71b81430b5a00d4003807d057a) (ReplayFast.packedGroup 0 0x6001c00280010322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32407 : (runProg 6 (evenMask 217) (s32407,get4 s32407 0) p32407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h72 h78 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7535,(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z4960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5768,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z6686 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z141,Z3849,(R Z7704 u64 64),Z141⟩,⟨Z1323,(R Z5108 u78 78),Z1323,Z1323⟩,⟨(R u39 Z1990 39),Z6088,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6844,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z485,(R Z4156 u78 78),(R (R Z7802 u64 64) u108 108),Z485⟩,⟨Z1442,Z5438,Z1442,Z1442⟩,⟨(R Z2210 u47 47),Z6358,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3096 124),(R Z7088 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4532,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),Z5586,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),(R Z6542 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z7312,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z7552,(R u65 Z27 65)⟩,⟨(R u88 Z1125 88),Z4989,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1854,Z5841,Z1854,Z1854⟩,⟨(R (R Z2677 u84 84) u120 120),Z6750,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7723,(R u65 Z233 65)⟩,⟨Z1353,(R Z5129 u78 78),Z1353,Z1353⟩,⟨(R u56 Z2047 56),Z6146,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2969 u60 60),(R Z6866 u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u15 Z519 15),Z4326,Z7833,(R u15 Z519 15)⟩,⟨(R u93 Z1484 93),Z5466,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,Z6392,Z2246,Z2246⟩,⟨(R Z3181 u64 64),Z7143,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4595,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6578,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,Z7362,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R Z7587 u64 64),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),Z5015,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),Z5986,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6797,Z2769,Z2769⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4080,(R Z7747 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1382,(R Z5152 u78 78),Z1382,Z1382⟩,⟨Z2138,Z6194,Z2138,Z2138⟩,⟨Z2997,Z6951,Z2997,Z2997⟩⟩,⟨⟨(R Z564 u79 79),Z4415,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3246,(R Z7169 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z7387 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,Z7623,(R u1 Z99 1)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z5088 u78 78),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1956,Z6016,Z1956,Z1956⟩,⟨(R u39 Z2807 39),Z6815,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4131 u78 78),Z7774,(R u1 Z421 1)⟩,⟨Z1408,(R Z5186 u78 78),Z1408,Z1408⟩,⟨Z2180,Z6242,Z2180,Z2180⟩,⟨(R u124 Z3032 124),(R Z7017 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4490,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1552 u78 78),Z5540,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2330 45),(R Z6506 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3309 124),(R Z7241 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u20 Z997 20),(R Z4907 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1813 u103 103),Z5719,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3568,(R Z7515 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7539 u108 108),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),Z4968,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3856,Z7708,(R u72 Z174 72)⟩,⟨Z1330,(R Z5114 u78 78),Z1330,Z1330⟩,⟨(R (R u39 Z2001 39) u47 47),Z6102,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2901 49),Z6850,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z499,(R Z4165 u78 78),Z7809,Z499⟩,⟨(R u124 Z1449 124),Z5445,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2215 u47 47),Z6366,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7093,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4536,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u16 Z1618 16),Z5593,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨Z3359,(R Z7319 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7558,(R u65 Z31 65)⟩,⟨(R u88 Z1135 88),Z4996,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,Z5868,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6757 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z3884,(R Z7731 u64 64),Z267⟩,⟨Z1357,(R Z5136 u78 78),Z1357,Z1357⟩,⟨(R u72 Z2074 72),Z6154,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2975 124),Z6870,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z536,Z4345,(R Z7839 u64 64),Z536⟩,⟨(R u93 Z1488 93),Z5474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,Z6406,Z2253,Z2253⟩,⟨Z3199,Z7148,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6586,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z7368,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7603,(R u65 Z65 65)⟩,⟨(R u88 Z1178 88),Z5022,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z380 72),Z4094,(R Z7751 u108 108),(R u72 Z380 72)⟩,⟨Z1391,(R Z5159 u78 78),Z1391,Z1391⟩,⟨Z2145,(R Z6208 u108 108),Z2145,Z2145⟩,⟨Z3017,Z6963,Z3017,Z3017⟩⟩,⟨⟨Z569,Z4423,Z569,Z569⟩,⟨(R u29 Z1504 29),Z5519,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z7202,Z3260,Z3260⟩⟩,⟨⟨(R u20 Z943 20),Z4689,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1761,Z5691,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z6628 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3530,Z7490,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7631 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z5092 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6024,Z1967,Z1967⟩,⟨(R Z2835 u120 120),Z6831,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4138 u78 78),(R (R Z7781 u64 64) u108 108),(R u65 Z446 65)⟩,⟨Z1412,Z5421,Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R Z6266 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3042,Z7029,Z3042,Z3042⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5549,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2334 45),Z6514,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7250 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4911 u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨Z2574,Z6660,Z2574,Z2574⟩,⟨Z3575,Z7519,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7543,(R u65 Z19 65)⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨Z1838,Z5782,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,Z3868,(R Z7713 u108 108),Z182⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z6126,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2928 113),(R Z6856 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4171 u78 78),(R Z7816 u64 64),(R Z506 u78 78)⟩,⟨(R u124 Z1458 124),Z5454,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2236 u108 108),(R Z6374 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7124,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4549,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u88 Z1643 88),Z5602,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2469,Z6556,Z2469,Z2469⟩,⟨Z3412,Z7327,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7563 u64 64),(R u1 Z36 1)⟩,⟨Z1140,Z5003,Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z5962,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,Z6761,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z276 72),Z3970,Z7736,(R u72 Z276 72)⟩,⟨Z1368,(R Z5141 u78 78),Z1368,Z1368⟩,⟨(R u109 Z2110 109),(R Z6166 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),Z6875,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z547,Z4352,(R Z7847 u64 64),Z547⟩,⟨(R u93 Z1492 93),Z5480,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2263 u60 60),Z6414,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3207,(R Z7156 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u20 Z894 20),Z4620,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1734,Z5646,Z1734,Z1734⟩,⟨(R u113 Z2511 113),(R Z6598 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,Z7375,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7611 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1182 88),Z5028,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,(R Z6002 u108 108),Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6807,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4103,Z7755,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1395,(R Z5172 u78 78),Z1395,Z1395⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,⟨(R Z3022 u60 60),Z6987,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z573,Z4442,Z573,Z573⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R Z6446 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,(R Z7208 u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z983 u84 84),Z4703,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u39 Z1770 39),Z5701,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),(R Z6636 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3536,Z7495,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7691,(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R Z5097 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u56 Z2841 56),Z6835,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z459,(R Z4146 u78 78),Z7789,Z459⟩,⟨Z1416,Z5426,Z1416,Z1416⟩,⟨Z2189,Z6276,Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z7059,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4515,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),Z5558,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z6524,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z7272 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R Z4916 u78 78),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3594,(R Z7524 u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7547 u108 108),(R u65 Z23 65)⟩,⟨(R Z1119 u24 24),Z4981,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,Z5801,Z1847,Z1847⟩,⟨(R u56 (R u20 Z2641 20) 56),Z6726,(R u56 (R u20 Z2641 20) 56),(R u56 (R u20 Z2641 20) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,Z7718,(R u65 Z221 65)⟩,⟨Z1348,(R Z5125 u78 78),Z1348,Z1348⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6138,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,(R Z6862 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),(R Z4184 u78 78),(R Z7825 u108 108),(R Z510 u78 78)⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2240 u108 108),Z6382,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7136 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z790 16),Z4568,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1659,Z5610,Z1659,Z1659⟩,⟨(R (R Z2484 u80 80) u108 108),Z6572,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3422,(R Z7352 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7581 u108 108),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),Z5010,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5974,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),Z6775,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4070,(R Z7741 u108 108),(R u72 Z286 72)⟩,⟨Z1375,(R Z5147 u78 78),Z1375,Z1375⟩,⟨(R u109 Z2122 109),Z6180,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z6882 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4378,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1496 93),Z5493,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R Z6422 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7163,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4656,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z5657,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,(R (R Z7382 u64 64) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7618,(R u1 Z89 1)⟩,⟨(R u88 Z1229 88),Z5045,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1948,Z6008,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6811 u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4116,(R Z7765 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1403,(R Z5178 u78 78),Z1403,Z1403⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨(R u124 Z3028 124),(R Z7009 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4463,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1530 93),Z5533,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,Z7216,Z3300,Z3300⟩⟩,⟨⟨Z988,Z4708,Z988,Z988⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6644 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3543,(R Z7500 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,Z7699,(R u65 Z127 65)⟩,⟨Z1311,(R Z5103 u78 78),Z1311,Z1311⟩,⟨(R u39 Z1978 39),Z6078,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6840,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z475,(R Z4151 u78 78),(R Z7798 u108 108),Z475⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨Z2198,(R Z6290 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3087 124),Z7084,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4526,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z5575,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,Z7285,Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1051 29),Z4955,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,Z5746,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6678,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7531,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7536,(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),Z4961,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5769,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3852,(R Z7705 u108 108),(R u20 Z161 20)⟩,⟨Z1327,(R Z5109 u78 78),Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z6090,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6847 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z488,(R Z4162 u78 78),Z7803,Z488⟩,⟨(R u124 Z1443 124),Z5441,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2211 u47 47),Z6360,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7089,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4533,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1594 93),Z5587,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R Z6543 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z7313 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z7553,(R u65 Z28 65)⟩,⟨(R u88 Z1132 88),Z4991,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨Z2681,Z6751,Z2681,Z2681⟩⟩,⟨⟨Z244,Z3881,Z7725,Z244⟩,⟨Z1354,(R Z5131 u78 78),Z1354,Z1354⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R Z6867 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4334,Z7835,(R u15 Z524 15)⟩,⟨(R u93 Z1485 93),Z5467,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,Z6394,Z2247,Z2247⟩,⟨(R Z3182 u64 64),(R Z7145 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R Z7363 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z7589,(R u65 Z62 65)⟩,⟨Z1174,Z5016,Z1174,Z1174⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨Z2770,Z6798,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z329 72),Z4082,(R Z7748 u108 108),(R u72 Z329 72)⟩,⟨Z1383,(R Z5155 u78 78),Z1383,Z1383⟩,⟨Z2139,Z6198,Z2139,Z2139⟩,⟨Z2999,Z6954,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4418,Z565,Z565⟩,⟨(R u29 Z1501 29),Z5510,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,Z7174,Z3255,Z3255⟩⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,Z7390,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,Z7625,(R u1 Z100 1)⟩,⟨Z1254,(R Z5089 u78 78),Z1254,Z1254⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨Z2828,(R Z6817 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u78 78),(R Z7776 u108 108),(R u65 Z434 65)⟩,⟨Z1409,(R Z5192 u78 78),Z1409,Z1409⟩,⟨Z2182,Z6254,Z2182,Z2182⟩,⟨(R u124 Z3033 124),Z7022,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4492,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R Z6508 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3314 u120 120),Z7242,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4908 u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1814 u103 103),Z5720,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,Z7516,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7540,(R u1 Z12 1)⟩,⟨Z1091,Z4969,Z1091,Z1091⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z3857,Z7710,Z176⟩,⟨Z1333,(R Z5115 u78 78),Z1333,Z1333⟩,⟨(R (R u39 Z2002 39) u47 47),Z6106,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2907 49),Z6851,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z500,(R Z4166 u78 78),Z7810,Z500⟩,⟨Z1451,Z5447,Z1451,Z1451⟩,⟨Z2232,Z6368,Z2232,Z2232⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7094 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4546,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5598,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u16 Z2448 16),Z6550,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3373,Z7321,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7559,(R u65 Z32 65)⟩,⟨(R u88 Z1136 88),Z4997,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1865 u108 108),Z5954,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,Z7733,(R Z269 u8 8)⟩,⟨Z1358,(R Z5137 u78 78),Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),Z6156,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6871,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,Z4349,Z7844,Z541⟩,⟨(R u93 Z1489 93),Z5475,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,Z6408,Z2255,Z2255⟩,⟨Z3201,(R Z7151 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7370 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z7604 u64 64),(R u65 Z66 65)⟩,⟨(R u88 Z1179 88),Z5023,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨Z2780,Z6802,Z2780,Z2780⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4098,(R Z7752 u108 108),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1392,(R Z5160 u78 78),Z1392,Z1392⟩,⟨Z2146,Z6210,Z2146,Z2146⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z570 16),Z4425,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),Z5520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,Z7204,Z3261,Z3261⟩⟩,⟨⟨Z962,Z4691,Z962,Z962⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨(R u49 Z2527 49),(R Z6630 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,Z7688,(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z5093 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,(R Z6026 u64 64),Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6832 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4142 u78 78),Z7782,(R u65 Z447 65)⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6270,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,(R Z7030 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z594,Z4511,Z594,Z594⟩,⟨(R u29 Z1557 29),Z5553,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z6516,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,Z7253,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4912 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨Z2575,Z6662,Z2575,Z2575⟩,⟨Z3589,(R Z7521 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,Z7544,(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),Z4978,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,Z5788,Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3873,(R Z7714 u108 108),(R u72 Z185 72)⟩,⟨Z1343,(R Z5120 u78 78),Z1343,Z1343⟩,⟨(R u39 Z2032 39),Z6130,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),Z6857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4172 u78 78),(R Z7818 u108 108),(R Z507 u78 78)⟩,⟨(R Z1460 u84 84),Z5455,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2237 u108 108),(R Z6376 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7126,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4550,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u88 Z1647 88),Z5603,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2475,Z6558,Z2475,Z2475⟩,⟨Z3413,Z7344,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7565 u64 64),(R u1 Z37 1)⟩,⟨Z1146,Z5005,Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z5964,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z6770,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z277 72),(R Z4050 u78 78),Z7737,(R u72 Z277 72)⟩,⟨Z1369,(R Z5142 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2115 109),(R Z6168 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),Z6876,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z548,Z4362,(R Z7848 u64 64),Z548⟩,⟨(R u93 Z1493 93),Z5488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u60 60),Z6416,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3208,(R (R Z7157 u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z908,Z4649,Z908,Z908⟩,⟨Z1735,Z5653,Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z6600 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7377 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z7612 u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1184 88),Z5036,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,(R Z6003 u108 108),Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z6808,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4104,Z7757,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1396,(R Z5173 u78 78),Z1396,Z1396⟩,⟨Z2152,Z6218,Z2152,Z2152⟩,⟨(R Z3023 u60 60),(R Z6991 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z574,Z4446,Z574,Z574⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R Z6448 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3294,Z7211,Z3294,Z3294⟩⟩,⟨⟨(R Z984 u84 84),Z4704,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u39 Z1771 39),Z5708,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2532 49),(R Z6638 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3538,Z7496,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z7692,(R u65 Z118 65)⟩,⟨Z1304,(R Z5100 u78 78),Z1304,Z1304⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨(R u56 Z2843 56),Z6837,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z460,(R Z4147 u78 78),(R Z7790 u64 64),Z460⟩,⟨(R u20 Z1418 20),Z5429,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2191,Z6278,Z2191,Z2191⟩,⟨(R u124 Z3082 124),(R Z7061 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4518,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5570,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2339 45),Z6528,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,(R Z7273 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z1042,(R Z4919 u78 78),Z1042,Z1042⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R Z6672 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3596,Z7526,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7548 u108 108),(R u65 Z24 65)⟩,⟨(R Z1121 u24 24),Z4982,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z5809,Z1848,Z1848⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z6730 u64 64),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,Z7719,(R u65 Z226 65)⟩,⟨Z1349,(R Z5126 u78 78),Z1349,Z1349⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6140,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2952,(R Z6863 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z511 u78 78),(R Z4186 u78 78),(R (R Z7826 u64 64) u108 108),(R Z511 u78 78)⟩,⟨(R u29 Z1477 29),Z5462,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6384,Z2241,Z2241⟩,⟨Z3158,Z7137,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z793 16),Z4572,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5612,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6574 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3427,Z7356,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,Z7582,(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),Z5011,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5976,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),Z6793,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4075,Z7742,(R u72 Z289 72)⟩,⟨Z1376,(R Z5148 u78 78),Z1376,Z1376⟩,⟨(R u109 Z2128 109),Z6182,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,Z6887,Z2990,Z2990⟩⟩,⟨⟨(R Z561 u79 79),Z4402,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z6424 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7165,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4667,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z5658,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z6610,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z7383,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,Z7619,(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5049,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1949,Z6010,Z1949,Z1949⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6812,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4118,(R Z7769 u108 108),(R (R u72 Z401 72) u80 80)⟩,⟨Z1405,(R Z5181 u78 78),Z1405,Z1405⟩,⟨Z2159,Z6226,Z2159,Z2159⟩,⟨(R u124 Z3029 124),Z7010,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4466,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3302 124),(R Z7220 u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u20 Z991 20),Z4731,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1801,Z5715,Z1801,Z1801⟩,⟨(R u113 Z2552 113),(R Z6648 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,Z7700,(R u65 Z128 65)⟩,⟨Z1316,(R Z5104 u78 78),Z1316,Z1316⟩,⟨(R u39 Z1983 39),Z6080,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6841 u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z478,(R Z4152 u78 78),(R Z7799 u108 108),Z478⟩,⟨(R u20 Z1427 20),Z5434,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2199,(R Z6292 u64 64),Z2199,Z2199⟩,⟨(R u124 Z3089 124),Z7085,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4527,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),Z5576,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z6534,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R Z7286 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1056 29),Z4956,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,Z5752,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7532 u108 108),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7537,(R u1 Z7 1)⟩,⟨(R u93 Z1082 93),Z4964,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6690,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3854,Z7706,(R Z163 u8 8)⟩,⟨Z1328,(R Z5110 u78 78),Z1328,Z1328⟩,⟨(R (R u39 Z1998 39) u47 47),Z6094,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2893,Z6848,Z2893,Z2893⟩⟩,⟨⟨Z489,(R Z4163 u78 78),Z7804,Z489⟩,⟨Z1445,Z5442,Z1445,Z1445⟩,⟨(R Z2212 u47 47),Z6362,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3100 124),Z7091,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4534,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1604 u79 79),Z5591,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2420 109),(R Z6544 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,Z7316,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7554,(R u65 Z29 65)⟩,⟨(R u88 Z1133 88),Z4992,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,Z5845,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6753,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3882,(R Z7726 u64 64),Z247⟩,⟨Z1355,(R Z5132 u78 78),Z1355,Z1355⟩,⟨(R u72 Z2069 72),Z6150,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2972 u60 60),(R (R Z6868 u64 64) u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u15 Z529 15),Z4336,(R Z7836 u64 64),(R u15 Z529 15)⟩,⟨(R u93 Z1486 93),Z5468,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,(R Z6398 u64 64),Z2249,Z2249⟩,⟨Z3183,Z7146,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z7364,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3730,(R Z7596 u64 64),(R u65 Z63 65)⟩,⟨(R u88 Z1175 88),Z5019,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1928,Z5990,Z1928,Z1928⟩,⟨Z2777,(R Z6799 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z332 72),Z4084,(R Z7749 u108 108),(R u72 Z332 72)⟩,⟨Z1388,(R Z5156 u78 78),Z1388,Z1388⟩,⟨Z2140,Z6204,Z2140,Z2140⟩,⟨Z3012,Z6955,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z566 16),Z4419,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,(R Z7181 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u20 Z941 20),Z4687,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1759,Z5670,Z1759,Z1759⟩,⟨Z2522,Z6624,Z2522,Z2522⟩,⟨Z3527,(R Z7391 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7626 u64 64),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R Z5090 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6020,Z1962,Z1962⟩,⟨Z2831,Z6829,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u78 78),(R Z7777 u108 108),(R u65 Z440 65)⟩,⟨Z1410,Z5419,Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6258,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3034 124),Z7027,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4496,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),Z5542,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6510,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z999 20),(R Z4909 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3570,Z7517,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7541,(R u1 Z14 1)⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1836,Z5778,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6700 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3861,(R Z7711 u64 64),(R u72 Z178 72)⟩,⟨Z1335,(R Z5116 u78 78),Z1335,Z1335⟩,⟨(R (R u39 Z2003 39) u47 47),Z6114,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2921 113),Z6854,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R Z4167 u78 78),(R Z7811 u64 64),Z501⟩,⟨(R u124 Z1452 124),Z5448,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7106 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4547,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u88 Z1637 88),Z5599,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u16 Z2453 16),Z6552,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3375,Z7323,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7560 u64 64),(R u65 Z34 65)⟩,⟨(R u88 Z1137 88),Z5000,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1866 u108 108),Z5956,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),Z6759,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z7734 u108 108),(R Z270 u8 8)⟩,⟨Z1359,(R Z5138 u78 78),Z1359,Z1359⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨Z2979,(R Z6873 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z542,Z4350,(R Z7845 u64 64),Z542⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2257,Z6410,Z2257,Z2257⟩,⟨Z3205,(R Z7152 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5641,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z7371,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7606,(R u65 Z67 65)⟩,⟨(R u88 Z1180 88),Z5024,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z6803,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4100,(R (R Z7753 u64 64) u108 108),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1393,(R Z5163 u78 78),Z1393,Z1393⟩,⟨Z2148,Z6212,Z2148,Z2148⟩,⟨(R Z3020 u60 60),Z6982,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4426,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7206,Z3263,Z3263⟩⟩,⟨⟨Z979,Z4692,Z979,Z979⟩,⟨Z1763,Z5697,Z1763,Z1763⟩,⟨(R u49 Z2528 49),(R Z6632 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,Z7493,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,Z7689,(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R Z5095 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,(R Z6028 u64 64),Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u120 120),Z6833,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4143 u78 78),Z7783,(R u65 Z452 65)⟩,⟨Z1414,Z5424,Z1414,Z1414⟩,⟨Z2187,Z6272,Z2187,Z2187⟩,⟨Z3051,Z7039,Z3051,Z3051⟩⟩,⟨⟨Z599,Z4513,Z599,Z599⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z6518,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3323,Z7260,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4914 u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7522,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R Z7545 u64 64),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1843,Z5797,Z1843,Z1843⟩,⟨Z2626,(R Z6724 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),Z3874,(R Z7716 u108 108),(R Z191 u84 84)⟩,⟨Z1344,(R Z5121 u78 78),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6132,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2939 113),Z6858,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4182 u78 78),(R Z7819 u108 108),(R Z508 u78 78)⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2238 u108 108),Z6378,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7127 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4551,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u88 Z1650 88),Z5606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2482 u108 108),Z6562,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3417,(R Z7346 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7579,(R u1 Z38 1)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z5966,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2736 56),(R Z6772 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z283,(R Z4051 u78 78),Z7739,Z283⟩,⟨Z1370,(R Z5143 u78 78),Z1370,Z1370⟩,⟨(R u109 Z2116 109),Z6170,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R Z6877 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z554,Z4364,(R Z7850 u64 64),Z554⟩,⟨(R u93 Z1494 93),Z5489,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u60 60),Z6418,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3209,Z7159,Z3209,Z3209⟩⟩,⟨⟨Z926,Z4652,Z926,Z926⟩,⟨Z1736,Z5654,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z6604 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z7378 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7616 u108 108),(R u65 Z71 65)⟩,⟨Z1193,Z5040,Z1193,Z1193⟩,⟨Z1946,(R Z6004 u108 108),Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6809,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4114,Z7761,(R u72 Z392 72)⟩,⟨Z1400,(R Z5176 u78 78),Z1400,Z1400⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨(R Z3024 u60 60),(R Z6994 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z575,Z4450,Z575,Z575⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z7212,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4706,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5710,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6640 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,Z7497,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R Z7696 u64 64),(R u65 Z125 65)⟩,⟨Z1307,(R Z5101 u78 78),Z1307,Z1307⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨(R u56 Z2846 56),(R Z6838 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z471,(R Z4148 u78 78),(R Z7795 u64 64),Z471⟩,⟨(R u20 Z1421 20),Z5430,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2192,Z6282,Z2192,Z2192⟩,⟨(R u124 Z3083 124),Z7066,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4519,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z5571,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),(R Z6530 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7274 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4920 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5742,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z6674,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,Z7527,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7550 u108 108),(R u65 Z25 65)⟩,⟨(R u88 Z1122 88),Z4985,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,Z5810,Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z6747 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,Z7721,(R u65 Z227 65)⟩,⟨Z1350,(R Z5127 u78 78),Z1350,Z1350⟩,⟨(R u56 Z2042 56),(R Z6142 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,(R Z6864 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4187 u78 78),(R (R Z7829 u64 64) u108 108),Z512⟩,⟨(R u29 Z1481 29),Z5463,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨(R Z3179 u64 64),(R Z7138 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4583,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6575 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3430,Z7357,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7583,(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),Z5012,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6795,Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),Z4078,Z7743,(R Z298 u78 78)⟩,⟨Z1380,(R Z5150 u78 78),Z1380,Z1380⟩,⟨Z2133,Z6190,Z2133,Z2133⟩,⟨Z2991,Z6896,Z2991,Z2991⟩⟩,⟨⟨Z562,Z4403,Z562,Z562⟩,⟨(R u93 Z1498 93),Z5501,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2309 45),Z6426,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7166 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4668,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6611,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7384,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7620,(R u1 Z91 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5050,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨(R u56 Z2796 56),Z6813,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z406,Z4119,Z7770,Z406⟩,⟨Z1406,(R Z5182 u78 78),Z1406,Z1406⟩,⟨Z2161,(R Z6232 u64 64),Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z7011,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z580,Z4470,Z580,Z580⟩,⟨(R u93 Z1533 93),Z5536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z6502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3303 124),Z7221,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u20 Z992 20),Z4732,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1811,Z5716,Z1811,Z1811⟩,⟨(R u113 Z2553 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,Z7701,(R u65 Z129 65)⟩,⟨Z1321,(R Z5105 u78 78),Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6842,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z481,(R Z4154 u78 78),(R Z7800 u108 108),Z481⟩,⟨(R u20 Z1430 20),Z5436,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2203,Z6350,Z2203,Z2203⟩,⟨(R u124 Z3091 124),Z7086,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4530,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z5579,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z6536,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z7307,Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1057 29),Z4957,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5754,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6682,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7538 u64 64),(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),Z4965,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3855,Z7707,(R u72 Z172 72)⟩,⟨Z1329,(R Z5113 u78 78),Z1329,Z1329⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6100 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),(R Z6849 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R Z4164 u78 78),Z7808,Z495⟩,⟨(R u124 Z1446 124),Z5443,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2214 u47 47),Z6364,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7092,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4535,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨(R (R Z2433 u79 79) u103 103),Z6546,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3355,Z7318,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7556 u64 64),(R u65 Z30 65)⟩,⟨(R u88 Z1134 88),Z4995,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,Z5846,Z1860,Z1860⟩,⟨(R u49 Z2687 49),Z6754,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z264,Z3883,(R Z7729 u64 64),Z264⟩,⟨Z1356,(R Z5133 u78 78),Z1356,Z1356⟩,⟨(R u72 Z2071 72),Z6152,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2973 124),Z6869,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4342,Z7838,(R u15 Z531 15)⟩,⟨(R u93 Z1487 93),Z5471,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,(R Z6400 u64 64),Z2251,Z2251⟩,⟨Z3195,Z7147,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5633,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6584,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z7366,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R Z7598 u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1177 88),Z5020,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨Z2778,Z6800,Z2778,Z2778⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4088,(R Z7750 u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1390,(R Z5158 u78 78),Z1390,Z1390⟩,⟨Z2144,(R Z6206 u108 108),Z2144,Z2144⟩,⟨Z3015,(R Z6958 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,Z7183,Z3259,Z3259⟩⟩,⟨⟨(R u20 Z942 20),Z4688,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1760,Z5675,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z6626 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7393,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R Z7629 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R Z5091 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z6830,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4135 u78 78),(R Z7778 u108 108),(R u65 Z441 65)⟩,⟨Z1411,Z5420,Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z6264,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3035 124),Z7028,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z585,Z4507,Z585,Z585⟩,⟨(R u29 Z1555 29),Z5546,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z6512,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,(R Z7247 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4910 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1817 u103 103),Z5724,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7542,(R u1 Z18 1)⟩,⟨Z1105,Z4974,Z1105,Z1105⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3866,(R Z7712 u108 108),(R u72 Z180 72)⟩,⟨Z1336,(R Z5117 u78 78),Z1336,Z1336⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6855 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,(R Z4170 u78 78),(R Z7814 u64 64),Z505⟩,⟨(R u124 Z1455 124),Z5449,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2235,Z6372,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7121 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4548,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u88 Z1641 88),Z5601,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6554,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3376,(R Z7325 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7562,Z35⟩,⟨Z1138,Z5002,Z1138,Z1138⟩,⟨Z1867,Z5958,Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z6760,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3950,Z7735,(R Z273 u8 8)⟩,⟨Z1360,(R Z5139 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z6874,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z546,Z4351,Z7846,Z546⟩,⟨(R u93 Z1491 93),Z5479,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2260,Z6412,Z2260,Z2260⟩,⟨Z3206,(R Z7154 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z883,Z4619,Z883,Z883⟩,⟨Z1733,Z5645,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6594,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,Z7372,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7608,(R u65 Z68 65)⟩,⟨(R u88 Z1181 88),Z5027,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z6805 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4102,Z7754,(R u72 Z386 72)⟩,⟨Z1394,(R Z5164 u78 78),Z1394,Z1394⟩,⟨Z2150,Z6214,Z2150,Z2150⟩,⟨(R Z3021 u60 60),Z6984,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4430,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),Z7207,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z980,Z4702,Z980,Z980⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z6634 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3534,(R Z7494 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z7690 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R Z5096 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z6034,Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u120 120),Z6834,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R Z4145 u78 78),Z7785,Z455⟩,⟨(R u20 Z1415 20),Z5425,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2188 u108 108),Z6274,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3079 124),Z7054,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z605,Z4514,Z605,Z605⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5557,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2337 45),Z6520,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z7267,Z3324,Z3324⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),(R Z4915 u78 78),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6666,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3593,Z7523,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7546 u108 108),(R u65 Z22 65)⟩,⟨(R Z1118 u24 24),Z4980,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨Z2628,Z6725,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z7717 u64 64) u108 108),(R u1 Z195 1)⟩,⟨Z1347,(R Z5122 u78 78),Z1347,Z1347⟩,⟨(R u39 Z2035 39),Z6134,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2942,Z6859,Z2942,Z2942⟩⟩,⟨⟨Z509,(R Z4183 u78 78),(R Z7821 u108 108),Z509⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2239 u108 108),Z6380,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7133,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z789 16),Z4566,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),Z5607,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6568 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3420,Z7349,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7580,(R u1 Z39 1)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u56 Z2748 56),Z6774,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4052 u78 78),(R Z7740 u64 64),(R u72 Z285 72)⟩,⟨Z1374,(R Z5146 u78 78),Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z6880 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4370,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1495 93),Z5492,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u60 60),Z6420,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3211,(R Z7162 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z927,Z4655,Z927,Z927⟩,⟨Z1737,Z5656,Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6606,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7379 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7617 u64 64) u108 108),Z88⟩,⟨Z1200,Z5042,Z1200,Z1200⟩,⟨Z1947,Z6006,Z1947,Z1947⟩,⟨Z2787,Z6810,Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4115,(R Z7762 u64 64),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1401,(R Z5177 u78 78),Z1401,Z1401⟩,⟨Z2157,Z6222,Z2157,Z2157⟩,⟨(R u124 Z3026 124),Z6996,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4452,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1527 93),Z5532,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6496,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3297 124),(R Z7214 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4707,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6642 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3542,Z7498,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7698 u108 108),(R u65 Z126 65)⟩,⟨Z1309,(R Z5102 u78 78),Z1309,Z1309⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨(R u56 Z2852 56),Z6839,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,(R Z4150 u78 78),(R Z7797 u108 108),Z472⟩,⟨(R u20 Z1424 20),Z5431,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2197,Z6286,Z2197,Z2197⟩,⟨(R u124 Z3085 124),Z7082,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4520,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5572,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2357 109),(R Z6531 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7279,Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1050 29),Z4952,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5745,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,(R Z7530 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R (R Z7551 u64 64) u108 108),(R u65 Z26 65)⟩,⟨(R u88 Z1124 88),Z4986,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1851,Z5816,Z1851,Z1851⟩,⟨(R u124 Z2668 124),Z6748,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z7722 u64 64),(R u65 Z232 65)⟩,⟨Z1352,(R Z5128 u78 78),Z1352,Z1352⟩,⟨(R u56 Z2044 56),(R Z6144 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2967 u60 60),(R Z6865 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4188 u78 78),(R (R Z7831 u64 64) u108 108),(R u15 Z518 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5464,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2244,Z6387,Z2244,Z2244⟩,⟨(R Z3180 u64 64),Z7139,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4587,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6576 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3451,Z7358,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,Z7584,(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z5014,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),Z5980,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6796,Z2768,Z2768⟩⟩,⟨⟨Z300,Z4079,Z7744,Z300⟩,⟨Z1381,(R Z5151 u78 78),Z1381,Z1381⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z2992,Z6950,Z2992,Z2992⟩⟩,⟨⟨(R Z563 u79 79),Z4404,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),Z5502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6428,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R Z3237 u47 47),Z7167,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z933 u84 84),Z4671,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,Z5662,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7386,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7622 u64 64),(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5056,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1953,Z6014,Z1953,Z1953⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6814,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4130 u78 78),Z7771,(R u1 Z408 1)⟩,⟨Z1407,(R Z5185 u78 78),Z1407,Z1407⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,⟨(R u124 Z3031 124),(R Z7015 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z581,Z4471,Z581,Z581⟩,⟨(R u93 Z1535 93),Z5537,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨Z3306,Z7224,Z3306,Z3306⟩⟩,⟨⟨(R u20 Z993 20),(R Z4906 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1812 u103 103),Z5718,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,Z7514,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,Z7703,(R u65 Z130 65)⟩,⟨Z1322,(R Z5106 u78 78),Z1322,Z1322⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6843,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z483,(R Z4155 u78 78),(R Z7801 u108 108),Z483⟩,⟨Z1440,Z5437,Z1440,Z1440⟩,⟨Z2209,Z6352,Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z7087,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4531,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5580,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z7311,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1070 93),Z4959,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5759,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z7534,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32407 ok32407)
