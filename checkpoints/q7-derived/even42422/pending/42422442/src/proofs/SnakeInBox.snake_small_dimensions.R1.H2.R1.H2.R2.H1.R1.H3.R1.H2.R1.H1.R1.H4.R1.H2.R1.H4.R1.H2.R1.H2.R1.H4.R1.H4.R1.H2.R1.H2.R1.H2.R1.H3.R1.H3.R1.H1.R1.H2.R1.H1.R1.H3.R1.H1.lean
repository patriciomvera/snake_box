import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 11006574628) (lf 57349)) (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 8265096195010743402526) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 1130493676490096662) (lf 7852630117) (lf 7852630117))) (node (node (lf 11208417415) (lf 954870333050617872) (lf 1044925280483328036) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 9371720687753653223440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 7896026213243641315372) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 828753601303609382) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 878301993499017246) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 7895981166252251250712) (lf 131404458746023) (lf 131404458746023)) (node (lf 117112149942421) (lf 117659958689846) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001657) (lf 1130531063778312272) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525703317) (lf 900827139535339566) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 100066027552796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 1130493675819008012) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 9395814412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3309929) (lf 135252279214136) (lf 1138823)) (node (lf 10478164998020038606868) (lf 1144037463741677664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 954858784151683112) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 1130538756467507222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499205) (lf 878300893584719896) (lf 1153029269094957112) (lf 110510650499205)) (node (lf 31338833174537) (lf 7822239221555506102288) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 7896161321232462676012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 94568939094056) (lf 1140973581) (lf 1140973581)) (node (lf 4362461201) (lf 1143997876692058136) (lf 4362461201) (lf 4362461201)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711431637323710524) (lf 1130538761970434152) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 47830836387863) (lf 963869282075697204) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 101165002326036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 13959364688) (lf 2483134469)) (node (lf 855771350710796430) (lf 6715317483540607893520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1144014369366392872) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 15570526312) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 140753058463814) (lf 11476787339)) (node (lf 11745468587) (lf 139647641436176) (lf 11745468587) (lf 11745468587)) (node (lf 130855844003982) (lf 1144009971319963694) (lf 130855844003982) (lf 130855844003982)) (node (lf 16443547861) (lf 1130538758749208632) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941237388) (lf 1335336) (lf 114358941237388) (lf 114358941237388)) (node (lf 12282405043) (lf 774704900767809564) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 10402988040) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834823) (lf 963877534855512118) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 8264916051025648255006) (lf 35737953542185) (lf 35737953542185)) (node (lf 140752589668560) (lf 1130511268139532302) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 140747421040660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 17181802604) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 774698303698042896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 1008923970718318632) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 882795697320525860) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 7379409281792660979736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 963869282075672628) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 138002668585030) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 94568939257900) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 94568469331996) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 1044920334828765192) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 1153029265873731592) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 117660831105088) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 882790749048438804) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 738672806958759958) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 135250937036836) (lf 90119)) (node (lf 84122707067016) (lf 17046986878) (lf 84122707067016) (lf 84122707067016)) (node (lf 499765) (lf 9371954882630858309662) (lf 499765) (lf 499765)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 1062939679261392932) (lf 40133852274697)) (node (lf 819750800901554310) (lf 95667175669776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 954857684640202796) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718383) (lf 91269867552806) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671497359) (lf 10603749406) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664260774) (lf 9371729699350954491928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 13422362688) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443580601) (lf 127553751547992) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 10469507100) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 882790748511567884) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 140746884317196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3228021) (lf 13154058308) (lf 1204363)) (node (lf 846763051944411276) (lf 6346364587667236257808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 98960341893160) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 16845684774) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379382255801213173892) (lf 89620398735384) (lf 140749837107256) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 9664200720) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249731208) (lf 98967723868206) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16309182643) (lf 882806692436803640) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957263) (lf 107214061027368) (lf 5435957263) (lf 5435957263)) (node (lf 3020234769) (lf 139648178307096) (lf 3020234769) (lf 3020234769)) (node (lf 122060220809366) (lf 117661971955796) (lf 122060220809366) (lf 122060220809366)) (node (lf 1720444884563509310) (lf 1130538762373087342) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30238650327047) (lf 1144013272338382900) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925158) (lf 810734797835272222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297)) (node (lf 3309875) (lf 9932832788) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 135253889826896) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 7822122127965194256400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 123151745286184) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 16846274670) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559947) (lf 734173611149213724) (lf 1044949469739286608) (lf 15944059559947)) (node (lf 15772016811) (lf 5829873772398985314328) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 117659421818926) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 936856485035114564) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 117658683621416) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 85766202261532) (lf 16308953267) (lf 16308953267)) (node (lf 12691760790363645214744) (lf 747682759421771784) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 9127526408) (lf 3285391) (lf 3285391))) (node (node (lf 118208171532435) (lf 1144021519950659638) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 95668115193886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 827459) (lf 137998239465486) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 1153055654958497812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 783705503086960656) (lf 17181868148) (lf 4764803079)) (node (lf 125906229502117) (lf 79169132494864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 783720897457799212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 892973) (lf 90170356072484) (lf 892973) (lf 892973))) (node (node (lf 774704907278172292) (lf 954870333855924252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 8264852997332330070040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 7822320306140008218676) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 138004279394374) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 954857684640038947) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859493557) (lf 9371720694350722990108) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728667) (lf 1130534357481406472) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 936823495189987336) (lf 3211535) (lf 3211535))) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 900806791725056030) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 3277139) (lf 747680006213517334) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3162467) (lf 127554489745446) (lf 286739)) (node (lf 101165338624136) (lf 963886874261880899) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058221) (lf 900814488306286632) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 85222218203158) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 734173610880778264) (lf 8560118003799113007142) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 810727102059282448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 109962706092076) (lf 48933166948361) (lf 48933166948361)) (node (lf 909421) (lf 137999850078246) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 963859941058854942) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 819738699360550936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 14362001472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306679992) (lf 138004682096728) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822122132367603810436) (lf 98966985769012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 109961632350236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 936833944040112140) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 17181032462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3252619) (lf 17181474884) (lf 1597587)) (node (lf 8117414155484147122316) (lf 684626312492679184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 963869282075574312) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 16845930564) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803498022609028) (lf 10939990040) (lf 8560226106682844512324) (lf 900803498022609028)) (node (lf 57727112224777) (lf 109960827043856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7822239238048180518958) (lf 1663051) (lf 1663051)) (node (lf 7852679221) (lf 101165472350264) (lf 7852679221) (lf 7852679221))) (node (node (lf 5435957257) (lf 107214463729704) (lf 5435957257) (lf 5435957257)) (node (lf 368657) (lf 6420178592157042720796) (lf 368657) (lf 368657)) (node (lf 1108007568553951382) (lf 9371909876321398472788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 78074452492296) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546404981246148614) (lf 107214598045750) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 10603528222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348696) (lf 10403037198) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178809) (lf 135249863294996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 15972810840) (lf 13221568645)) (node (lf 417827) (lf 6641539514444890226704) (lf 417827) (lf 417827)) (node (lf 11953868501719538221060) (lf 963880277192015912) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742795) (lf 16846340214) (lf 7315742795) (lf 7315742795))) (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 1099008059235991640) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 6715317487938654404632) (lf 3020201997) (lf 3020201997)) (node (lf 15101206729) (lf 9371900848231422787630) (lf 15101206729) (lf 15101206729)) (node (lf 69826975162455) (lf 1044942876092203076) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12013723795) (lf 139648916504616) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 963856087935942684) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765570287955020955674) (lf 882790748243132424) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3449251) (lf 17180983304) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 1335360) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 9371729702649489375262) (lf 12416639129) (lf 12416639129)) (node (lf 876611) (lf 1130485979774369812) (lf 876611) (lf 876611)) (node (lf 3260741) (lf 10067050518) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 819744752043212816) (lf 9002758795676143108132) (lf 2617434119)) (node (lf 1026919682631049378) (lf 963849490866176016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 9371729710346070769708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 1130533259848810532) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17043571204103) (lf 1144021518205829148) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154468879) (lf 83567179005976) (lf 3154468879) (lf 3154468879)) (node (lf 48933972369429) (lf 8265105214304626065460) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310421687) (lf 134150821412934) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86321931657363) (lf 1144008874291871788) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 7822203199355556839452) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 1107960283043397640) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 1144024267454660680) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 1144001175226941470) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (node (lf 3490135) (lf 1153035863883120662) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 12348751928) (lf 1138821)) (node (lf 1302683) (lf 1144030864524427348) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 819750793317302312) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130533258909286422) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 774708756306296856) (lf 1071947978161979430) (lf 84122371432583)) (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 893033) (lf 1130533259983028262) (lf 893033) (lf 893033))) (node (node (lf 11745353871) (lf 1144003926154002462) (lf 11745353871) (lf 11745353871)) (node (lf 385069) (lf 900803493190172696) (lf 385069) (lf 385069)) (node (lf 65426915254343) (lf 1008922871206674496) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 1130533264412213352) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 82473304375316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 15838576710) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 9371630615761105649680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 900819985864507432) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 13959913552) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 954846689523949592) (lf 1153051260133146692) (lf 2885804043)) (node (lf 57728185999369) (lf 9371846788543219826704) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040730827) (lf 11677466670) (lf 16040730827) (lf 16040730827)) (node (lf 13724904574675183108148) (lf 1130533261190987832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 10939269160) (lf 114908697043081) (lf 114908697043081)) (node (lf 532497) (lf 86871887822876) (lf 532497) (lf 532497)) (node (lf 53332287348809) (lf 698139315229851656) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067233) (lf 675614715594063880) (lf 17249067233) (lf 17249067233))) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1144001175226744862) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345490641) (lf 747682759824424974) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 9002749779680795328532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 734170311808974864) (lf 129757942218856) (lf 11074183301)) (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 14362001448) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 747687708499165220) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 878301993364799516) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 9371648634557661675544) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329702032) (lf 7379517383576880857140) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086116386258998) (lf 1098986071620747332) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 6641602571436743295004) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 936833943771676680) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 1153022668803866632) (lf 3211529) (lf 3211529))) (node (node (lf 7896026205551489900690) (lf 116559171977280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11584834534455200006170) (lf 8264952079822667284510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 135249997512726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 882795691616272420) (lf 10134560903)) (node (lf 30239724216359) (lf 774698305040252944) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 878297595452440606) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 1008889885857480728) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1008906378532094006) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 17181139014) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670547) (lf 878301994572759086) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7379508363183486566428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761941) (lf 698139315498287116) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 1153051256106614792) (lf 3375389) (lf 3375389))) (node (node (lf 10330573011789929414664) (lf 14227767363) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150015983770) (lf 117658348077086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437)) (node (lf 3293529) (lf 101166076067876) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 127554355527716) (lf 90117)) (node (lf 101715094462601) (lf 15033720928) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 9371900839435329765406) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637))) (node (node (lf 747680011046158471) (lf 963859940119330832) (lf 1107975676206039076) (lf 747680011046158471)) (node (lf 88859811120685952352403462) (lf 6641611572038928285712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 8264961094718503436332) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 1130504672680280102) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387271) (lf 86865915412510) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 783709902341521432) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 139650191573046) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577798329) (lf 1130533262801600592) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516071190661) (lf 11677319203) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 9395961868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204359) (lf 3285391) (lf 17181376568) (lf 1204359)) (node (lf 10478164998020038606860) (lf 5756068777307456864272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 963865983540641832) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 11007123492) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 819744752580083736) (lf 140749836959800) (lf 110511187370117)) (node (lf 57728185999399) (lf 7896026197850478526480) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 9371900847131911159852) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 107213926793256) (lf 44531361898509) (lf 44531361898509)) (node (lf 532527) (lf 7822320290746845429784) (lf 532527) (lf 532527)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 140754334580840) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 963877534721294388) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 9371954881531346681884) (lf 100617327796375) (lf 100617327796375)) (node (lf 2089183) (lf 1098963530625744908) (lf 2089183) (lf 2089183)) (node (lf 3162411) (lf 107762072190996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 127557308317776) (lf 4630618117)) (node (lf 999886538786652302) (lf 702640711002193936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 109955995140136) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 16846225512) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 1144003925751349272) (lf 140753326932038) (lf 13624270987)) (node (lf 11611234443) (lf 8265096187314162008080) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159822) (lf 109962840309806) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443547829) (lf 140754334187576) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358941237384) (lf 1597480) (lf 114358941237384) (lf 114358941237384)) (node (lf 12148170899) (lf 783712100156768284) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 16845438984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 101164197019656) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879239) (lf 1008906383028650038) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 9371720695450234617886) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589652176) (lf 85221681184782) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 936830092259754004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 79169333821456) (lf 135255903092846) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 783705503087001616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 1144031961552699432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 1130511269615927332) (lf 893035) (lf 893035))) (node (node (lf 702640716170477700) (lf 10469531676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 86871619387416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 1008905279020466228) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 10402594886) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 94562496806956) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 1130531058946473992) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 74772696842248) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 139646432993344) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 7896026205547059920926) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351)) (node (lf 3244363) (lf 738672808166719510) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 17181212708) (lf 155655)) (node (lf 101165338640532) (lf 17046683715) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094009373) (lf 783720896249823272) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 85222218055702) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926082057) (lf 1144003925214478352) (lf 1107975676206186532) (lf 40134926082057)) (node (lf 1035927981531652258) (lf 7822203192758487072784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 963864884029161516) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 137999849930790) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745239183) (lf 13087522846) (lf 11745239183) (lf 11745239183)) (node (lf 1071952929991475342) (lf 810731500105793560) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990909030104334484) (lf 954873077803057216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248886969) (lf 138004279394392) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670533) (lf 1144021519413788718) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 954848888547180572) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 1130511268005314572) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 90169483231246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3277173) (lf 127556503011396) (lf 1335435)) (node (lf 990878240020267148) (lf 6420151563962208682000) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 900818886352863272) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 12349300792) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 83567380529176) (lf 1153051259327840312) (lf 900799099506311300)) (node (lf 7046766629) (lf 954842291477413904) (lf 7046766629) (lf 7046766629)) (node (lf 127556839309448) (lf 8264952088618760306734) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224480056519836713138) (lf 1130511270958104632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 98959536488483) (lf 1140957193) (lf 1140957193)) (node (lf 368681) (lf 7896161310237346398232) (lf 368681) (lf 368681)) (node (lf 1108007568553951382) (lf 139652204838996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884026638398) (lf 140753998405750) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447049751) (lf 1144013269854871604) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 819741997224230942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 140747891376140) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 127553281785876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 17181573200) (lf 9463472261)) (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 139646432968744) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 16375832692) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957888523) (lf 878288799225069596) (lf 140751447720016) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 702645107438092312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223433) (lf 123156980039726) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 1130517868833275972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 117660831105064) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 900805692213231644) (lf 16308920467) (lf 16308920467)) (node (lf 12691792317210304249880) (lf 1130494775062216712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 127552476479496) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 109955995164736) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710483300376) (lf 7822203200455068467230) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 942183) (lf 1044920335231418382) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 90170020102166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 878297594512916496) (lf 17181884534) (lf 1543626759)) (node (lf 125905692565637) (lf 900799095143464976) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 95669054717996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693613) (lf 137999715860516) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907479523460) (lf 963877533110681628) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763625100) (lf 9371657641756916432920) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 7896107282434980642868) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 138004547862598) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509573) (lf 954857689941966892) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 6715398554930970476572) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1098963530357309448) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 8560226073697495678984) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 954873085252239432) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 10603724830) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 85222083985428) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 1153012774138593302) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3195235) (lf 135251071254566) (lf 548883)) (node (lf 237595) (lf 963886881576763476) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 11543085096) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 137998776336406) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 711652308504789016) (lf 9002839861568947552294) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 98965710602256) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 7822320301741961707564) (lf 57729259970569) (lf 57729259970569)) (node (lf 909417) (lf 1044926383417786406) (lf 909417) (lf 909417))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485289) (lf 100065759117336) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269653250196) (lf 15033172032) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999036600) (lf 138005084799064) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7822230220957885309074) (lf 107214463828020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 7822320292945868685340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523603999) (lf 85221547114508) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 6125057700878335901710) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 13959299142) (lf 7158066364012550996100)) (node (lf 1302559) (lf 7379382255796850196496) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1008905279020367912) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 573467) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 10201096216) (lf 1044942872669519940) (lf 1138699)) (node (lf 3825541129) (lf 7822320286348798918672) (lf 3825541129) (lf 3825541129)) (node (lf 1486246156182241290) (lf 7896026214343152943150) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7852564565) (lf 138001058037816) (lf 7852564565) (lf 7852564565))) (node (node (lf 79724190736521) (lf 100059182333987) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362412049) (lf 6715326497336932417564) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099733975230) (lf 81372987424776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84023517546408279781031942) (lf 900819985864613942) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 954849988058611742) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348688) (lf 16845488142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211577) (lf 17181081620) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 16375513176) (lf 10000375941)) (node (lf 1351843) (lf 6715326490739862650896) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 1008916274136809512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 2097179) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652990688889487364) (lf 878297595318222876) (lf 140753326932056) (lf 9887652990688889487364)) (node (lf 7315234853) (lf 702645109048705048) (lf 7315234853) (lf 7315234853)) (node (lf 14027399313) (lf 8265105211006091182126) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 1130531062973005892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 139651063988264) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 1008892084880736284) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 1130511267736879112) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1153011673687425032) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 548928) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 6715425577628246376478) (lf 12416622745) (lf 12416622745)) (node (lf 942147) (lf 10403086356) (lf 942147) (lf 942147)) (node (lf 3293509) (lf 127553416003606) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 819734301515366416) (lf 1153012775078117412) (lf 4764917767)) (node (lf 1026915284114751620) (lf 1143993478645350416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 810742495222071340) (lf 1646665) (lf 1646665)) (node (lf 15906717868) (lf 1071946881670430756) (lf 15906717868) (lf 15906717868))) (node (node (lf 25840603766799) (lf 89620801191966) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 900803493189976088) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610181) (lf 12214337590) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323383) (lf 138005084799046) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 7895990175650529263644) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321749) (lf 140747891343368) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 140746615881736) (lf 3326231) (lf 3326231))) (node (node (lf 48932092846101) (lf 1144024264971190339) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 1130533258775068692) (lf 1990819) (lf 1990819)) (node (lf 3178841) (lf 140747555405846) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 127555697705016) (lf 1204357)) (node (lf 1269907) (lf 1144031964036055126) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 95661806960680) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 774702703288090648) (lf 140748629147686) (lf 110510650499207)) (node (lf 3825541159) (lf 819734301314039824) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745161) (lf 117659287601196) (lf 57730333745161) (lf 57730333745161)) (node (lf 893009) (lf 1071947981182058534) (lf 893009) (lf 893009))) (node (node (lf 6420178585566483398790) (lf 1144001175226966046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461225) (lf 10201071640) (lf 4362461225) (lf 4362461225)) (node (lf 48934106488855) (lf 1144030862041055296) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 1071984265065775208) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 139648446742556) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321375) (lf 1062934733606715404) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 6124994653782087483412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 16375513158) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 5829873768000938803216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019320927797406) (lf 12214255656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638257831) (lf 16846028880) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 954870333587488792) (lf 129749620555846) (lf 5033287691)) (node (lf 3154485291) (lf 116557896908816) (lf 3154485291) (lf 3154485291)) (node (lf 16040730767) (lf 954858784151830574) (lf 16040730767) (lf 16040730767)) (node (lf 16443662549) (lf 1071957876786708536) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724123619464) (lf 13086752808) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 7822131141761518780444) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1130484879457419272) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249059040) (lf 675614716802023432) (lf 17249059040) (lf 17249059040))) (node (node (lf 87421443301511) (lf 954863187500105782) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 6420241643651337650206) (lf 35737953558569) (lf 35737953558569)) (node (lf 141302345474257) (lf 828747553117241358) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506491) (lf 6789149498030877360148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 135255500439656) (lf 13221666949)) (node (lf 1351717) (lf 7822131135164449013776) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 15033172008) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 1130494776941264932) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 89620667170844) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 711652306692849688) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 100067638165556) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 1130537660042870852) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15944596496403) (lf 819749701120606252) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 6715389547731715719196) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 1130517864806744072) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 7674728314962298044424) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 116553870237760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 17181098006) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 882795692824231972) (lf 11208302727)) (node (lf 30239724199943) (lf 7379472327789397770256) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 819749694476828716) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 1107975678689460260) (lf 8523735087) (lf 8523735087))) (node (node (lf 87420906365067) (lf 810737553727979550) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 1143997876691861528) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 1144014369366474806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896681) (lf 114359611883600) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136283283) (lf 95661806960675) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820701) (lf 698140415009931276) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 1153055654153191432) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 123155906297886) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 10403102742) (lf 7852597349) (lf 7852597349)) (node (lf 3359067) (lf 107763145932836) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 129753378816036) (lf 155653)) (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 1130494776001740822) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 963849490866397200) (lf 140748494782500) (lf 1122313)) (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 9371765739143089799212) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 882796796832153638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731956871) (lf 107212987432990) (lf 9731956871) (lf 9731956871)) (node (lf 131404458745999) (lf 95667712540696) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330671253) (lf 7896161326730020814902) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985321) (lf 1098992668690514000) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108257235077) (lf 11677491246) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796951) (lf 8264961085922410414108) (lf 31339772796951) (lf 31339772796951)) (node (lf 123160135106716) (lf 1130494775330652172) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408159) (lf 135249326424076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3178869) (lf 13153910852) (lf 1335431)) (node (lf 103914386137229) (lf 5829855753602429288464) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 1008901980485435432) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 16845668388) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187435657) (lf 819738699561877528) (lf 936849883469054008) (lf 110511187435657)) (node (lf 57727112241161) (lf 9371765723749927010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557309112516) (lf 8265105209906579554348) (lf 127557309112516) (lf 127557309112516)) (node (lf 16443662515) (lf 140748629696550) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 95660598951971) (lf 1140973577) (lf 1140973577)) (node (lf 385041) (lf 7896107267041817853976) (lf 385041) (lf 385041)) (node (lf 135804116164759) (lf 139651399532616) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640414) (lf 1130534364192292972) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30238650327059) (lf 1008905283517022260) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 774706000279437342) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826975) (lf 1130537656284774412) (lf 1826975) (lf 1826975)) (node (lf 3309867) (lf 9932685332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 129756331606096) (lf 2483200005)) (node (lf 999903581552459926) (lf 7379400270195359711248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 524328) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 15838961772) (lf 7047028777) (lf 7047028777))) (node (node (lf 7453250302387237781643) (lf 1143997876692082712) (lf 140753863868486) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 9371900831738748370960) (lf 15772000427) (lf 15772000427)) (node (lf 130856783577230) (lf 7822320302841473335342) (lf 130856783577230) (lf 130856783577230)) (node (lf 16443416757) (lf 107762541969476) (lf 16443416757) (lf 16443416757))) (node (node (lf 114358941221000) (lf 116559171977256) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308936883) (lf 810733698323644444) (lf 16308936883) (lf 16308936883)) (node (lf 53332287234073) (lf 738675560167014408) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 1008913531129298998) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 6715398556030482104350) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 137998239318030) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 140747421188116) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 107212047712272) (lf 17181818990) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 810727101253877776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 1144037459110920232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742765) (lf 90170355925028) (lf 7315742765) (lf 7315742765))) (node (node (lf 774698310208405636) (lf 13087506460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1144013269854847028) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 16845045830) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1062924286098456584) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301653) (lf 139651063988288) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 85222083837972) (lf 1990887) (lf 1990887)) (node (lf 3293515) (lf 8560027923010472411158) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 101166210285606) (lf 548871)) (node (lf 828746454143238280) (lf 17047249022) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 810742494416699432) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 137998776188950) (lf 15906709733) (lf 15906709733))) (node (node (lf 79790579942186610048679940) (lf 1144021517400522768) (lf 140748494929956) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 9371729694952907980816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1008900880973955116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976937) (lf 936839992360697894) (lf 7449976937) (lf 7449976937))) (node (node (lf 96217938911371) (lf 954852741804097566) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 7379508360984463310872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 963880277192015936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999134952) (lf 138004547862616) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 963856087936139292) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 85221546967052) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 9530179598) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3162487) (lf 134153572876356) (lf 1597579)) (node (lf 990895282651873428) (lf 6641512492847125954576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 12080021544) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 16845832248) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 107212584779800) (lf 140750642266180) (lf 900803497552822404)) (node (lf 31338833158153) (lf 1008885487811166224) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112456) (lf 819750793988456494) (lf 127557309112456) (lf 127557309112456)) (node (lf 2007157) (lf 101165472202808) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 98966985670696) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362444817) (lf 711654505716105244) (lf 4362444817) (lf 4362444817)) (node (lf 135254360342678) (lf 123159664394326) (lf 135254360342678) (lf 135254360342678)) (node (lf 14093884494345342271550) (lf 140754334695542) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47832446984199) (lf 100059853537315) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076626847213796245654) (lf 86865713889310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517712) (lf 698140415144149006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 129752305074196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 15570108504) (lf 10000343173)) (node (lf 319523) (lf 711647908646338576) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 13422362664) (lf 1728707) (lf 1728707)) (node (lf 128108541542600) (lf 16846323828) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740957921293) (lf 107212853018652) (lf 1062977062656868440) (lf 24740957921293)) (node (lf 1417261) (lf 6420169582758764707864) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 139649654702126) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975260727) (lf 107762542116932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12013707411) (lf 123156241842216) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 10469310492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 129751499767816) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488007) (lf 109964249595968) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 7895990176750040891422) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 1071941932995690510) (lf 843843) (lf 843843)) (node (lf 3195205) (lf 101165136543766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 810737552788455440) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 125906229436549) (lf 9664004112) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664485213765386246) (lf 7822203208151649861676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906717924) (lf 1044925283906158628) (lf 15906717924) (lf 15906717924))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 783709901133512728) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 117659824472116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 130852286480454) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 954857684640227372) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 783712101364776988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 1130537656016338952) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1044909887320686600) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846103) (lf 963880284506996808) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 954849988058808350) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 137998642118676) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 1153029266813255702) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 17181229094) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1008922875703066708) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1008900880973791272) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869320014209030) (lf 89620398538776) (lf 1153022670817132582) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333810761) (lf 7896107278036934131756) (lf 57730333810761) (lf 57730333810761)) (node (lf 909393) (lf 1130531060959739942) (lf 909393) (lf 909393))) (node (node (lf 10671480967) (lf 963877533244899358) (lf 10671480967) (lf 10671480967)) (node (lf 4362461229) (lf 7896026202248525037592) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 17046683712) (lf 1761367) (lf 1761367)) (node (lf 140753864818872) (lf 138005219033176) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 116558702215196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101321431) (lf 137998105247756) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 738668410120208398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3309943) (lf 720966) (lf 1089541)) (node (lf 10551816850382935736334) (lf 83572547584016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 1144013269854748712) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1269830) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 13087473688) (lf 140750642413636) (lf 1006739467)) (node (lf 7046897705) (lf 7896107262643771342864) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 8264961095818015064110) (lf 1925323) (lf 1925323)) (node (lf 7852564533) (lf 1044936279022436408) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697059469) (lf 100066497314856) (lf 114908697059469) (lf 114908697059469)) (node (lf 532521) (lf 711654507326717980) (lf 532521) (lf 532521)) (node (lf 48934106603593) (lf 698134917183275016) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099197104318) (lf 1153002877594271752) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87421443301523) (lf 900827140072210486) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 963857187447570462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457315920) (lf 738675560569667598) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277113) (lf 6125057704176870785044) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 16509747288) (lf 11074117765)) (node (lf 1368227) (lf 711647910256951312) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1144024264971190312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 2097307) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 140753863868504) (lf 86321394720907)) (node (lf 7315234829) (lf 7379400274593406222360) (lf 7315234829) (lf 7315234829)) (node (lf 15101206673) (lf 9371909855430677545006) (lf 15101206673) (lf 15101206673)) (node (lf 65427854778423) (lf 1130533261996294212) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14161436819) (lf 783720904101576748) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 1144000075715117084) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 85221278531592) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 747672309632122888) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 1597504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 810734798640676894) (lf 101717040857240) (lf 101717040857240)) (node (lf 548899) (lf 16845537300) (lf 548899) (lf 548899)) (node (lf 3342661) (lf 129752439291926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 878301992559493136) (lf 828752497295687716) (lf 4765048839)) (node (lf 1026919682161262724) (lf 6420241635954756255760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 98967589650476) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1130534359360454692) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750411) (lf 774708756708950046) (lf 25840603750411) (lf 25840603750411)) (node (lf 7449468967) (lf 10200875032) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 954863182198341686) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 135250333057094) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108257235091) (lf 878300895061114926) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 794717) (lf 140754333794312) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 8707908112678497615880) (lf 3408153) (lf 3408153))) (node (node (lf 48932092846089) (lf 1144024269602144328) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056363) (lf 7896107270340352737310) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 1071941933398343700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211609) (lf 1153049058022850582) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 129754720993336) (lf 1335429)) (node (lf 1269899) (lf 1144031961552699459) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 900815587817930792) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1098963531296833558) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 878297595049787416) (lf 1153049059096592422) (lf 110511187370119)) (node (lf 2751782921) (lf 7379517363785671557136) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035269) (lf 123156845821996) (lf 128107132035269) (lf 128107132035269)) (node (lf 860241) (lf 1130534359494672422) (lf 860241) (lf 860241))) (node (node (lf 1187857) (lf 1144021518340046878) (lf 1187857) (lf 1187857)) (node (lf 3154452497) (lf 954846689523925016) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254295) (lf 1144031961552699456) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994659388) (lf 1130534363923857512) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 17044108140563) (lf 954862087988478004) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 3227943) (lf 90169885884436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 16509747270) (lf 4630585349)) (node (lf 105014031999119) (lf 6420169578360718196752) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 963870381587218472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1269848) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 963853888912908312) (lf 17180590150) (lf 9597722763)) (node (lf 7181033515) (lf 117657408552976) (lf 7181033515) (lf 7181033515)) (node (lf 130856783577290) (lf 963865983540789294) (lf 130856783577290) (lf 130856783577290)) (node (lf 16443662517) (lf 1130534360702631992) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 109962102112296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691421747) (lf 8264852999531353325596) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 698140414741495816) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 1153003977105915912) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 954863182198366262) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 94568603549726) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958095056) (lf 1130504671069667342) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522875) (lf 9002758786880050085908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 734172510832263184) (lf 17181769832) (lf 13221798021)) (node (lf 29140078370853) (lf 8264852992934283558928) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 17046683688) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 828752501791981604) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 107212853215260) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 6420178589958019465240) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086115580952630) (lf 1130538759554515012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 29139004465171) (lf 878301994438541356) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 774704902110019612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 85221278679048) (lf 1827027) (lf 1827027)) (node (lf 3260681) (lf 882780299661443080) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 116561319460928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 819741997895434270) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 6125057705276382412822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 1153029267752779812) (lf 10134610055)) (node (lf 56628540203047) (lf 94567664025616) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 100067101294636) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718443) (lf 1130538757407031332) (lf 17114718443) (lf 17114718443))) (node (node (lf 96216999387275) (lf 810734798842003486) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 774702703086764056) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 7896107283534492270646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896633) (lf 138002668650576) (lf 16577896633) (lf 16577896633))) (node (node (lf 86321931657349) (lf 95668450885678) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 9371756723147742019612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761885) (lf 10403020812) (lf 761885) (lf 761885)) (node (lf 3440925) (lf 78074720927756) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832560988168) (lf 14362632278) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 139648580960286) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 11006427172) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 134151425392676) (lf 548869)) (node (lf 828746454143238280) (lf 15033983072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 9371909846634584522782) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549))) (node (node (lf 22541666230281) (lf 963877532305375248) (lf 1044925280483475492) (lf 22541666230281)) (node (lf 127005875364007) (lf 783705504295010320) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 11543248940) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 1130511269750145062) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 900827138461597726) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 7822203197156533583896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 9371954895824997842998) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985273) (lf 1130537660848177232) (lf 17248985273) (lf 17248985273))) (node (node (lf 117110136316053) (lf 963865983540813870) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 9371765730346996776988) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 828747552983023628) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 17181016076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597575) (lf 3195253) (lf 114362363281476) (lf 1597575)) (node (lf 121506572181645) (lf 684626310882066448) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 1144009971319816232) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 11141341222) (lf 7047274567) (lf 7047274567))) (node (node (lf 684626317392527492) (lf 878301993096364056) (lf 1062950674377670712) (lf 684626317392527492)) (node (lf 3825541157) (lf 900799095143661584) (lf 3825541157) (lf 3825541157)) (node (lf 114362699776136) (lf 9371909854331165917228) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577880243) (lf 140754334040102) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 95668450738216) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362444841) (lf 117657945423896) (lf 4362444841) (lf 4362444841)) (node (lf 135254830145746) (lf 7896161336625625464904) (lf 135254830145746) (lf 135254830145746)) (node (lf 1720444884563640382) (lf 1130537662727225452) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830836371475) (lf 1008913530995081268) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 783713199668396062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587295) (lf 1107970729880502284) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 114359142055956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 134154378182736) (lf 4630683653)) (node (lf 999903581552459918) (lf 85771570872336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 117653516058664) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 15973179502) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 140753998102598) (lf 1155085)) (node (lf 11745452171) (lf 9371954874934276915216) (lf 11745452171) (lf 11745452171)) (node (lf 130856783528078) (lf 116559910174766) (lf 130856783528078) (lf 130856783528078)) (node (lf 1103514964915290292) (lf 138001863196740) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 116561319460904) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 819740897712603164) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 1130493675550572552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260675) (lf 9127378952) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 1144014371850010678) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953443865) (lf 783713200876404766) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 936833944174329870) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 9003056024455457079316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 774708755769425936) (lf 135256305746036) (lf 2617319431)) (node (lf 99517413499013) (lf 819734300642836496) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 6715398563727063498796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893029) (lf 137999715713060) (lf 893029) (lf 893029))) (node (node (lf 774704907479523466) (lf 954852741669879836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 7895918115857467949080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 109963242962996) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 127553751547974) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 1071941932593037320) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 140746615734280) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 13422362659) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 9371765731446508404766) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 137998641971220) (lf 1892547) (lf 1892547)) (node (lf 3342667) (lf 9076536757075279380502) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 11140792358) (lf 548875)) (node (lf 101165338640520) (lf 963886879429279828) (lf 101165338640520) (lf 101165338640520)) (node (lf 499741) (lf 94562295316520) (lf 499741) (lf 499741)) (node (lf 16443580645) (lf 936833944711200790) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760533807327459983364) (lf 734172511369134104) (lf 1153049058962374692) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 6715425569931664982032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 1144008871808335916) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976913) (lf 91269867700262) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671480971) (lf 954849988058832926) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664227982) (lf 98966247473176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 14227767360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134904) (lf 130852286480472) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 6641530511650192507012) (lf 878301994975412276) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 1144000075715313692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604055) (lf 137998105100300) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 135249460641806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3211639) (lf 135253084520516) (lf 1335443)) (node (lf 990895282651873420) (lf 6715299469142098378768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 954862082686615592) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 13154607172) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803498022609030) (lf 900827138058944536) (lf 936856480538820676) (lf 900803498022609030)) (node (lf 57728185999397) (lf 1143993478645547024) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249731208) (lf 100067235512366) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852679253) (lf 138001057890360) (lf 7852679253) (lf 7852679253))) (node (node (lf 5435957261) (lf 98960543219752) (lf 5435957261) (lf 5435957261)) (node (lf 532525) (lf 6346391615862070296604) (lf 532525) (lf 532525)) (node (lf 135254830145686) (lf 139652339056726) (lf 135254830145686) (lf 135254830145686)) (node (lf 141304358953199) (lf 76974940848136) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84023517438318590189256710) (lf 100060054945846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 900806791724859422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517712) (lf 1130485979371716622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 134150351650836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 15838576728) (lf 11074084997)) (node (lf 352291) (lf 6420178585559972954128) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 954873077803057192) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 16510050422) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888517) (lf 774708756574732316) (lf 140753058463832) (lf 24740957888517)) (node (lf 59926403964941) (lf 6641530511643681980440) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223377) (lf 7896161322331974303790) (lf 6510223377) (lf 6510223377)) (node (lf 65428660084791) (lf 138001863344196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14161191059) (lf 123158389325864) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 954848888546983964) (lf 1482805) (lf 1482805)) (node (lf 778323) (lf 1130504670667014152) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 135249057988616) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532423) (lf 524323) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 8264925058224903012382) (lf 12416639157) (lf 12416639157)) (node (lf 843811) (lf 1130534357884059662) (lf 843811) (lf 843811)) (node (lf 3227973) (lf 10066903062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 810727102260609040) (lf 747687704002871332) (lf 4764852231)) (node (lf 810742502000967812) (lf 954842291477217296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736542807803314182) (lf 7895990184446622285868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307833233580) (lf 1062939682415673380) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17043571204107) (lf 1144003926019784732) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154468903) (lf 810731499300388888) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 139650057355316) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 138004682096710) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 963864884029186092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 1107970729612066824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 1062924286098604040) (lf 3162391) (lf 3162391))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 963857187447767070) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 140747555258390) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 12348604472) (lf 1106053)) (node (lf 1286299) (lf 1008922877850550356) (lf 1286299) (lf 1286299)) (node (lf 103915929829532) (lf 1144008871808172072) (lf 103915929829532) (lf 103915929829532)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209028) (lf 107212584583192) (lf 1153029267886997542) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 9371846803936382615596) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726417) (lf 1062940781927301158) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745222791) (lf 1008913529518686238) (lf 11745222791) (lf 11745222791)) (node (lf 3154485265) (lf 9371765728147973521432) (lf 3154485265) (lf 3154485265)) (node (lf 48934106587159) (lf 963886874261880896) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 17181139032) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 140747018534926) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3342711) (lf 15570108486) (lf 872488965)) (node (lf 10551960965571011592206) (lf 7822104113566684741648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 100059853537320) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 2056262) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 954852741401444376) (lf 1153049061109858372) (lf 2885787659)) (node (lf 7046766601) (lf 8265042144118633463824) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 7852433461) (lf 1130531062167699512) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059465) (lf 107214597963816) (lf 114908697059465) (lf 114908697059465)) (node (lf 335889) (lf 7379409283991684235292) (lf 335889) (lf 335889)) (node (lf 48934106603545) (lf 698136016694919176) (lf 48934106603545) (lf 48934106603545)) (node (lf 9408965512754617893054) (lf 6124994647185017716744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 1008893184392364062) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401323098192) (lf 1130493675953225742) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 738671708655091732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 1597475) (lf 2097240) (lf 13221601413)) (node (lf 1400995) (lf 7379409277394614468624) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 14227767336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 2097403) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 819744752848519196) (lf 140753998102616) (lf 95117487743115)) (node (lf 59926403915789) (lf 85772107743256) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 819754092523339828) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386390102) (lf 1071964473856475204) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7748434236364146507923) (lf 810742494416699427) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 6420241642551826022428) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 137997836664840) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 1153012773199069192) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 116553870213155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 98966650126366) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 134150485868566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 89619861864464) (lf 1153022670682914852) (lf 9597689991)) (node (lf 1368103) (lf 6715389541134645952528) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7822230229749414133804) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906668716) (lf 1098968479434702884) (lf 15906668716) (lf 15906668716))) (node (node (lf 81604190059559036492267526) (lf 783713199668355102) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7449468943) (lf 963853888912687128) (lf 7449468943) (lf 7449468943)) (node (lf 64327403610133) (lf 963870381587300406) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372058511608756486326) (lf 138005219033158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 9371729701549977747484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321693) (lf 698136016963354636) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 1153049057083326472) (lf 3424537) (lf 3424537))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056347) (lf 116558836432926) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 91270471270436) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 130854232637496) (lf 1597573)) (node (lf 1286173) (lf 1144037461594194016) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 11677319208) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 810737553325326360) (lf 1153055656166457382) (lf 84122371432581)) (node (lf 7046766631) (lf 100065222246416) (lf 7046766631) (lf 7046766631)) (node (lf 114912455598217) (lf 139649520484396) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986913395) (lf 1098969578946330662) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 94560953106467) (lf 9346855575561) (lf 9346855575561)) (node (lf 385065) (lf 963853888912883736) (lf 385065) (lf 385065)) (node (lf 65426781003799) (lf 116561655005256) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914457788476) (lf 1130537662458789992) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 30238650343447) (lf 963869287243235380) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 9371900838335818137628) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 91269397528596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 2097222) (lf 1409392645)) (node (lf 122606218043535) (lf 6641530507245635469328) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 1008906378532012072) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 2056280) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 963877532842246168) (lf 1062977062656868422) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122059750981774) (lf 1008901980485582894) (lf 122059750981774) (lf 122059750981774)) (node (lf 134706483601589) (lf 1130537659237564472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936828446616682632) (lf 109964249595944) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 9371657643955939688476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 1130485978969063432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 90169080578056) (lf 3187075) (lf 3187075))) (node (node (lf 118208171548823) (lf 954870335600754742) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 7822194193255813709854) (lf 31339772715033) (lf 31339772715033)) (node (lf 140752589668572) (lf 882790748645785614) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 878287698908119056) (lf 135255768875116) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 9371657637358869921808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182341) (lf 1144030862041055272) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 900827138327379996) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 711652308303462424) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438002440724053245970) (lf 12080119860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783987) (lf 114359611818054) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190509587) (lf 94562295316515) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 7379472334386467536924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 137997836812296) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 8560172030501967134728) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 117653516083264) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1130504671472320532) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 6789140491931134230550) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 954852740864573456) (lf 90165859631140) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 7822194185559232315408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 7822239236948668891180) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485231) (lf 140748495478820) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956875) (lf 819744752982736926) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 94568200896536) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 116560447045686) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001705) (lf 1044949473161969744) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339658901) (lf 107214061174830) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 819740898383806492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 738675560435449868) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 90169349013516) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 14362001475) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 7896161313535881281566) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3490139) (lf 114360215797796) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p30810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25e12680968a971f3427a883d0fea152a921c36f032549062f385e90065486e90d87dea47f18b4237523d838a083a91dc06908dd48e60349220a46f17148d35235907a204c2eb51c184aa0a3a416c83b105918ce3ec91bc812f18cc8e04095812a000404b5233873e0a3a8b0c20122c148c631a91a6a45f1dec3c251ab85920fe236ed1ab0f991b6636e85cb0db148b601e852ea457093431a8280a45318ec281522785e609fa912c76124471efc3f091bca443110c318851908e1487e21c85a7048948764108646a437200c3cf45eb8bd61a2a2fcc5f90c8d48663239217a332206a90ac2f504fd14be220860709e61152296c52d0aba14ba909c4e10a554846350861b0be9483e27a8454a41b110403984790a42483490781b0a1eb112487a5201871a4802907d1ff0fb94836318852108e1482e8f7806924132084903c0930ebf200c3af43af80f202b21d6c3ad07ca0eba8c5c24b2315480612692008f3b1e743b5c8310ed5481600d801703a9480e00b81d6a40318a40388280a3ff208c3b8438189aa46321bec38107ba0df28fec2150b1610b439490e3047147ee2ce8526a3f316542de51f7837e168429551f58302160c2865137886e44da7d0c02101c907760ee8fa103e240620eec1ef03ea3ea20ecc1dd004607628f9d06920160d6c7d946778296063a339c57f0b79176e33b85db0ce547c626284bd0186046a8f7c6270c8d47b6280856ea3d7043c01951e9885e0e9a8f3c14b03ad47962ec85db0d15478e2b084bea3c3185c893473f8c5201d432382d78e7e206a130c24b00820b5c13051df831a0dea8eec0bd0235476e2ce856ea3b302f407251d784aa0a4632082908b87154c2e151d58b2e16f42e1c557097911a6224857f08d117062e185530b811ef642a83d90f921ef28e9c39323a321443d7c8390f5d473e17182eb0586038a123c435048d08be10b822ea39b166c2de51cb817a038a8e4c21d042e038a8e3c4e30d55209e41e8826a38b095c1618032a3871cbc34551a780d2469a8e0c38905011f5e3ab873f8e7e1f5c23751bf804a17d28dec63508df110c23751bb888601d4238482b904620aa8dcc34107f146de1f083f305c146d612a863f0be946ce8788756a363165c25f51af8c7e01ec14651ad81221e3e3c791ab907a1d628d4d0f11035469e221846f012246963eb883b0ead468e75f83551bed1fae41c87ea9083092c89782648e9f21043a788070b614686200843c88a71104229519f8c4a4676221846aa3371e348ccc83b0fad465e8cb90110526400a8cbc2ab053e3fda8cac3891871464e1258260a32301dc25f46a38e321a8a8c7c4410bfa122c229518d8b2e16f2351c6a30add462e1aa85ff008a098a8c4c5fd091e191a3d8c24d00e20e1c13f879987921e6441d87b0a30f0b04060811aa30b052c0c840eb8b4e10e439a40e781ce006407550f7886243da8c1c215084a067c11c5181901620343e24245843209128bfc2c1061945f629187510f0d066610985b109ee08820c9c19300360662058c253009e18741b68274815f02c400b80aea2f701e4057474380b6118a3a0c0150e861d028bcc0bf01c945de2d991758e5645ce42588048eef20e43bb512b801a00048955171886e1cda8b7c61108c145b6309864ca2d717fc130516984aa0a32281c255073a0a3a27fc4ff0a0615ba8b3c2550c760a328a6c00d000245328b2c34907f1458e36287108fef0d041d447b3a2a21eca3a4c7490fee15228b0c14b03b51cde38b8736a2bf208c3da428984aa0a228aec44908d1456e224825300ba00ca8acc4ef0a91455e30b8460a2ab185c2344dcf9b9e37342b751538c3e017423247d390061f4a8a8c83d0f1d453e27a8b22829b05341fc479780b20dd40ca474d8e9a1e5a062c21d018945362fe864722521152895c5492256115289fc8230fed1a961b2861d0d4a1b1a3aac78b0b661d544074783a27e1e0a8a5c6790619452640285b2a28f1904147514584aa0a420a8c15103a9450e0a581d4a1b7160486d5141882a08b289fc84d100944f60c58179006506160ba8185006508b62c1822ca27712ec81951398fe216ca123c5a50432046412351378e2e168c3448734a26b1f3c3b2c8310ec91db6411876ca26720f43e647ed909a1fb2898c77b100d1fc687488068fdf20343f847518ea21fba897c7d310061e52896c54922571f3441e87f4a2531f3441e881ca24f195c33751258f5620e4422512385820c22890c753108d447e06386612229442e205910aa23b212c41f511b876244661f68310a22f095c12c83f8a22b0b04173436184120d8410750fd883643f2889d103087944463e1877b90861dea3d1c73f0f460afa887c44b089a15ba886c4dd0a45442e2be86690e3d44261a09107858210441fc5105842615f41105103a1d21f0a880c41302fe436287fc22f0456104c0ca50fd867a0e4a87dc57d0e3943e60c38210a1ef08640de8244a1eb186c23350f38f1a43c641d87988f8f1d543e348118e7e20442eb50ef829600ca876c219048d43ae270850ca1d3210c42050e78f8243964268782a1c7214c3c4c80d0f11212e426884aa1c3031c17350df88220b8a86ec84b109a1f0286dc415045d1d4e3a9877e845b085c0c0822ca1b3085c11645b7842615dc20082208b6b08542c6841f047115362db854d0b69) (ReplayFast.packedGroup 6 0x4a2431f91c107060e647e5815721fa3ff495a8fb7210e422c906907a9fcb3fe47e58ffd2002146c62882b5200520e67c5883b156e3ffc41c8ff71fca489c843829f1f25489e28d919718a13f960368fe11fca0a7c91352bf8862090295ec38724454aee1a18156a547012c055483b9ffe4a8c41d52b980f602aa958c61108c94a9694487090a191d163b58744956b3ffc95292b110762ad2841c51b0a3a420a95bc46508c6186c28652b58a36314419a8d0ca567166c12152b19ffe4a949518ab582822adc55a92af9ffa400428d8fcaa1eb141c87a52ad8b4e0922951d2a30c22200c26052ab9cca399c2b752a3a5463ffa88dc42f22354aa62d28242a54f1d2c3cf4ab7956e4a9a8bdc60d0c99208e03c8822956f4aa48bd804d0096014455b8ffea55345ec028883b1ffd4a9e03c917b0036208a55bc09f156e4a967c581231efd2ade55a9287251220642858ab7156614cc800526b80da0bcc314827ea2f749ac03c917b1ff14a8e801849520014a8638a86a10e2549ae03c8fff015a07fc95084c1250e49ac94486370c9a3e7480083b30c22183c7fd850b06fa401c27a835919d14a867ff869d20053e561b985089f273e4c7ca922720dd4a7e27a8450a53b01bc913484d909a46f294dc61708c94a660a58822a51315742b284bea4d7400423e8ffca4cb03540195227a37a18d4179884ca423213c874910aa417166c87651af8e7217028b5c3830ded43fe2c0822a8f3b03e43ce827ea1fb4a1c2248033096e119423184bf0c3642062ae850ca0f346f431a82f3053621363f087a104fd210e31f9168907720ec83f847520f520ee244847d20f120e634e90809067169421c90ec90631db400a482383ae076c21885a521d920668c68597235d1dbe0f3876e833315dc0cc4817890e482a40ac21721fd025e31480968713019c1c4480d89064992405c06324d5200e31b864c9003019c91347ff889248423fec24b22d508861098220846b085411a423b842a08ea132c24b04c9097e125825e84c7092c13142238426088a228c44108a1115e22084568ff70ed487e4239842a08e211bc215046d0a0e126828288e3110c238427f849a09fa3e4c48f25111e2e3e4878a8f031f243c047b9901a1ee23dfc80d10151d1e3df87468ec31efc3b047a590061e923a5c8030e951f7e40187de8f5720e43d547a990861ea21ecc84307b11f8e42687e28f5b21343d644df9046137a3f4c82310651e9e41887a68e7b20ec39e45d79032175a3f3c8170bad1f9640a85d68aa320042a847e38ff615423dcc7ff0aa11ea63fe855089bf1fa426f44b38fce12ca3d3c7e309651e963f284b287b31ee41ec433f8f520cfa15fc7a5057d1d1e3d382be802b1d1c00a47458e8a005239ec73d00291d2e3a58014a497085c925523f80de48fa8e6c581239948ae03a922aa473121491c51c78e32471a130c60504c146f603a91bca3170abc8c5474388921d0a8abc44922ad45562249154a2df11248b745038102140a94bc63b22d9436e10b90da82af086c0ab46ab8e321aaa165c25705951cc638b87308e671c5c39947358e2e1cd2145c255051508a610b82288457085c1154231842e08c213ac25304e909c6129827084e7094c13944638892118a32fc71b0cbd0d3612c834c89db1134276426f84a609ba121c2190485092610c82488483086412050fb881e43ea232c44908c911862248460a28f02048a351778b4645da914c081245103ae38b80eaa2a711248a94f9380de01d47c9529587da0f9c1d4428d8066179c146446b8c4e110c90c846aa52713842935291836a00ca947c0fb006549f6247927ca51b01e48bdc20301590bae101917a85cb0b941ef82eaa5170564105520f891e483a944c047241d4a1e2a991af8aae12fa884c61724891eee21791088eff1dfc1ec880d0f750a3e03d8255235e18fc17e8301051d4a161a78194a50701ec91947a18f7e1e82940c5550a4d0a3e147927f87320fe2906c149241945c62cf9170a4fb011c8c49129241d49ee03d80ac812f0a8c04b9279a352191a8a3c255074a451a93bc59d0a5549d612a839f0c820a2a919c2552465483e22085fd241d49b628c8c50a3db110c93645058a0a47b222ac44108a90a061268280a4e7047c0484291810209541d28290a4e3189c237526f822200ca936c51b08e148561269214a4d718a49135269817e15ba933c12b012149962fd91eea467190491952638cb215ba929c6570cd945de3449170907b1b740494813840a494a3b9c421098b162c8bb40118c56193c36d882f106e20f43df88130ee6175c00881b0898313042af84c487130a841c48799012d1d9e41d8766a4c302cc07c47b7909a1edc1ec47b5a4c21ed23b8c77124c3208c3ae525f8292079c92ec4f5008e05ba913c24d053a489a92dc7bf0ee549663069126a4af1d843df87e108db110c23647cd888207cc3e65255809a02a2911c075244648aa3fcc6ef0759144e0ff80ac8a1f143c2aa85128f9b13d402385490fea1fe441e88030f9a20d422a85c70db5486e03a921aa447488c3d05253809a02b2928c6ef0a59119e2248466a49f11bc926c0f90ed61f6a925c583045549262b2855f0a4d18ce3e6883d00ea18ca3b7c04709ea052422a81b10f9620ec3b752478aca149a922c44900ae119290dd2212436025a912d2250125)) (q (ReplayFast.packedGroup 6 0x60428553c98386083a9e3c58122014f16320828a908b13a40ab44fd89fa21129e1c67b277d4f060e283aaa77f10b42c9872aa77b16642df53bb896e03129dcc17f04514dce0ac93728bd717942f553b78b020e029dac39d0102450a8a5c0ed22954ece3748732a76315fc9aa53af8b321ce42df53ad867a1adc1af44fd8fd613f29c9c4b727254eae14291e8a7531d2c2eb53a78d5a43ea9d2c4210e514e8e0858306a743102435b871ca73f1fbc291539d882a037c114817102fa02648e2937ca737066c945539581ba4e529ccc2c102161a2421b830ca72f19ec395539581ae00ca9c9c0ff01894e461a0837aa71f1ee4423538d8d92066c1d651d187264744394538b830e14329c4c58121b6436402980d902e200ca1afc40906be1c729c3c7af0f0d4e1630d8464a70718fc1455381882a4e02272c4e502ad4e062c0934ea6fb037c114937d05cd4dfe9bd82e0a6cb16049b2537d85c205f49bdc61904e94de6207857d0cc21c7a9bbc17f06f54dd62708528a6e71ab41bd537181be08a29b7c4d50b814db60ac837ca6d7061c1bd53698afe0e029b3c07f00654cde2769336a6cb165c2df53638b3643da9a9c43526a54d86216872921c608ea892c16304410d7e892835ea6bf0fb4171535d89c214229adc18d21b14d663dc8852a6af1b4c39453558b2a16fa9a9c10724154d462bf85bea69b4d340fb47ef8fde214a9a7c0df045d4d363bd8774a697016c94d534980b209ba9a3c19b1fd31b241d54f558c2609c279cc581045d3cde7f48f3900ea01cc79b4f399fd23d540388f389fd3019403380691fd1469603384850c6a024c8d28470a68b182c97a534383fe479a9a0c2a7267144b60f984f5008e44b422a533f8c26013c13947b3a5fe0d5c3d9533d80c60494046533b83de4bcc3c78094a673012497f912f0a5d4cde0298197042e089c2b750ef80fa43ba99ac63504fd4cce97a812b23594cc63af8094a41b01fc906532f807604ac8d69316a65b04ac04a532b8c6e45b241ec03d03ea20f42974b2589f22c9255ac07f15694ca63148646a64f015413953258c3a09c2991c35504bd4c3630f930ca6430aa4304835b011a4c7e3c78262a607016498152858c164a1298ed1690f76470298dc0590c3a0dd413a531980ae118a180c125234d0bf618082fca62f17fc97a53158c3e4c4e02e915c8cbb00dc8d342cb8cba0b2a939c03700c649ca988c14b06d60652987c36d04e94c3602e8466a43b1d7c90e530b8c16464c16691d8a613184424e9244a60f017496850f580b643d2982c03d234d48563179214a607184c980c36b04e94bfe1ab860904c54bf63058452a5f70d041d547b38f660f22969c4f525a54be604092d0a5ef1cf43b180d2a5eb01041689192a5e7011c978c35504c54bbe30e8274a5bf012423c92df04c54a7e94f881ca5db0d0421783aaa5d7154c29552e988224452973c1b902ad4b96027807b25a14b8e3098272a5c30a7c7ee91a923114b7e8a8881d23dd476e27091daa4ef138493b52dd8aba16f296dc0490c164b641aa874d8faa1d3413152d989ea115296bc83b0f194b560ff80a6a5a7182c8c9912f08a94b4631d8613259f47048b482750f7609ca966c61f04e94b2e1f382e6a593128c32652c780a2127c05552c58c3e09ca961c1e72583463c28d87498e921f7295ac0790406029a952c0510155497e0238441029220c492f529fa2a2098a947c051094202aa942c04908aa098c2779284a44f18a4152827ea43718d403a82f510994866023929ea41b0c0c31f9144a3db052c94791e6956b0c0c42148399072146c55a4fe39fc646728c7c07323d93e2e34f852f0db61fa43e8414182823e2a89ac5b10f52201a87ec06f247e0bdc926508b86820dda843c349238d0bf617e83f8a1070b242fa507982ae00ca803c5630ada12fa0a0c14120013ff630692529ff7141c8ae4141828204a47ff41418282401c7fe8ffb089e129403d863b23820e0c8b482ed08e6402c83c86ff201141e60378631244214643ec87db0fba44cc3b587e901f21b6c00185c708a53fee83c81411ff61284801507b8bc619b27f0d0831fc141e634e8ffea00f401c7c550758536486a803cff71ffe04a47fe814108e641d42508ffb200201bc8de82f30fb61dac07c80030fb244cc297929d05363fe43849006a0eb05042398ffd253a0a7c801506f8c0602d402182d501a644d42294fe78aba142a7f2c43307f13f8e89f87dc9f971dec2db4cfd87be08ba5fac36f0a11152e2a587c897bf16a439d4b1583da0e2c28e8b14907746648de43998c4e11bc2fe9218828320ec03d8399015e02b4025814095c317ec3234ab78086463a41dcf8b1fee3ff41cc8ab710763f2c8de87e10f4218d40378ae125522f7c1c18bf4964b181c22a4ae1964a2b840d58bf585e60a0a5efcbdf17ea067c67e4bdf834606845ef4fdf8086114a570d2a915c12ebe5798c5103422eba7eec2f304fd3ede8af80148e8b1d1407c4f9380a24ac21cccf8b07323e4c31d8fff0c9a1a6c30690049f272adc41d83991f2608147fe8fcb2002146c94392a51a4e1c247ce84f7200d3e4e7fe8fb720ea41bc14d8f929f6f3ff47db851b18a23fdc14d8ff89f6f01bc7ef90791fb92ad6290908a90733f8c28c8fe6873320e455b883b00f62ad47f29283040a095402581e10982) (ReplayFast.packedGroup 6 0x493a69ec2ab262d0dbe10d821d06de34f469a8d5122b63514155931722a2207410e821b22b6351415585ff23de355269ece2f056e00241f9821b07c2085c10e915b05c234f46bf85ff0076368c40e882122a21d7c131940d069e07840f581f11af635e402d86769b47087410d915b1afe17fc8f78d8c9a7b185c69e821d0436456c30b8693224e39ca69ec2b7265e1a4c03486710cae3bb21bac06908e10dbe69e82b706de1d643af913310423bc48c4436f9a7a0adc1ba85fd06de44cc40e869323123c148f786291d5a36347768ef51d1249cc1cf920d1b850dbe15b803d0bfa1f2422a852f09de38ac1b7812b265a02440f08da300ce085c74f92431bb5368e70e836f842e35e46d1836f03260784100809300ca35ea70ec217043204ac996809103c207ac0348de5276a064c1b78e1c9a7b0dd469a8d4d00863d54155829f1a8a352469e87c90a5e34e498d8d6a9a7b48cc6b786250f9646643498d670c7e140c69e918f1aa93d567aa86250c5235bc9198d489eab010c2fe821b042e191c93e881d1a7244cc8a884550a5e4d142778d6b1a8a0dbc02c819686eb17f410d8217056a4904323927d103a208489991510ebe3d5469a8d3900864d1422a852f1a8a13bc6b5805906ea065a920c2b50c4e49043ac8f551aa949068998ef09eab00f40fa932d28193bc631386251de13be632b91b49de3355477a8ef9245a1be47784f1789a605125fac21b042e156c2b4819117ea063a782c6250c8d3ac627989fa9cf701a41568e7a9d530a8473dc1f5012539be10d821d248135662f1867492cb18ec32642719082114a0adc2b7282d0026722896507c20fcc173800902b609c46ac80a105aa29f419b8c129ab315a42ad8051009a142c0ad82d51cde326473d8deb1ab2379273dc4f51c7939be0288e2e9b7702d409080d29ab311dc648427192ca39bc00483e107e60b9c0ad827105aa12ec69b8121027629f2138c2d507c20fcc1738d59025e09c26cdce3508f239020adcd3500a2013c0268d9b0d32365c0ad87051b55056e6bc8d7f1b120f842ad83ef0ad2368c1bf8511284500260048d7c81a304c425d8d90801339bc4b280091b7639ec06886990976372a068c069088604ac16a8035016a1a647548ed100ba016c7368def04960aa4130878d0f221e5439e87650ebe03440ad808c9d5304ac23d906e9cf71a647734de989323b9a6ddc12b05aa02141f083f305ce09c60a28a7c80130b544b2803507c20fcc17383ef04e2096c30282a91b763aa40048069266611ec2408ec91e0a016c1bf8de906b631d2004cdbb006a39ec154860525ea1e443b2812b05aa4ccc00480d29d5309c4154860525ea1e543af8e6f12ca00d4754933324e601a425d8dc29d5336ec154860525ea1e543af812b006a39ec034847b090a0234766805b1bd63c5c0f7870b1d6139ee1f082d507e60b9c778825b07c2156c1f785691dc61244762805b06fe3794286835b09ee31da6ddc2a90c0a4bd43ca875f0f221d9409582d5006a034c0049333011a1c143848f17090a07d47564b0180b614348b7427196020b5404283e107e60b9c1389415182509c616a896507c20fcc173821b0ab615a410e915b00b2184c6dd8e7b04e21444609829d1d0a376c74f84f9193139ee16a8e81053a304a6ddc2d51b752c0616a83e107e60b9c5808dbb8566304a580ce6f0c6e04ac16a83e107e60b9c10d821d156a4704580915b1eaa4a5c1e784731b7641bc7544b018c6e47041f083f305ce158c2b48e5d245248cc6ff8e7b1cd214ac28e81eb07a22c02a11c4f906b631daa10c04f1c45507e1ce9204a83b16349f2541980ce4852a08c21d04325062737c6911c8d0a3612a828c9b3739bca088d9a9cdf0b4416a8e6ea827504c17b82f31d35504e2b685630ab615a46dc82f51b9d3a5e10d821d2839259674b83e107e60b9ca09941f12ca360c149829f1afe4b8c6cb541fa83e259616a8964a83f507c6bf82d312c9507e10d821d04a6250c019541d84e6094c2ef8032a837107c21e4965843608744b2896700655056a0a829305523522a0ace59053a3512a07d40f05560a7c72c540f9cda0a4c7494e9787c20fcc1739413043608746cd8e97281e00cc1298e6f05a20a4c490540f87c20fcc1738d9b281e50547375419826e046aa09c21b043a095401985df2826366ca0a82731cdd505e31391a6a82b0b444b35413a8260b4c4b354138bbe504c16a8966a82709cc6bf541185a635faa07c5df04e5503604980691b191d2628c8749244109c61b68270a817185c30a8508a81315d4889871ea80f168437781d10a55501638d865b0add500e12b8255060d50062c180c3017a15bc1f1822ea7ff15dc89253fd8392073c01953fb8b16084c2bb87a8a7f310c42d081d104894fde2c4858b1a394fd621881bd04814fce2d081bf04854fc62d081bf04894fbe21881cd04814fb62bb93dca7d715dc9ee91310b614fa62bb93dd226216ca9f3c5650abe14aa9f2c23b27c71e0c2d853e19096439421693bf047619e407684c6a7bf13842ce91fb0a521b240cd91fca7bb102c0668222a7b7162c2c68bf0a7b31ba421985a30e654f5e2ce84c6a7ab10dc187c6e70b3e1cca185c30f07ce0c2a9e9c59d037214aa9e8c18124954ee620993b8a79f1b9c8bb53cd8d121cea9c7d38f0e3d4f0637a93c0a797))) (q (q (ReplayFast.packedGroup 6 0x1c46fd8d4500e20a9c6b98d4c9bf70aa472e870b1cfd35ce3858d729adf185c2248e69093609542b6821b0ac6156c2b4821d00b600cc95580810c4e37fc0f5851b231e1f7489f915922b93566029813c93cf01c46a048438c320b7c139407193ce389c03d80710012210c6b749e780e20a6c71544a9894a02aa038c4a903c208141018d5900e2095491989e71d1e366c6fd8e351c7a374c7178e4f00e6508a747c63b07a247026edc6fd0a5501c675a8d591bb638e403884a89c7304cc00440718e06080c10281e1251e37ec7138e351c7a374c7178e4f00e211dca114ddb9ab215b42b18eb5097e128c8d980089ab301dc03d8eb50ac615b46ed44a98ada158c2548d5900ee01ec03c8e03053e38e26acc4a9043608646fd81d703aa0e846ac484385be210a71cce151bb735542634d598ac615a429344a989522fd600b804b0011144610d821d1c7112a62888b2b0a22029c2548133200d2cae2b68563232114465fa81390012026c03d8b2b0c3209d41b58510965746dc75a860d1ab21932288cbf50272002403d81371bea156c2b48619016209d4288800900c2066c2b185690a52376c1268e3d069e2cac6e18ec51bca363405a925e9657374c5958e2e97eb37d40cd85630ab615a405780a7094601ec2948bf50a16376c14f8ed11bde3b9c5958f089bb715a42ad850b0ac6066c2948e8f1d123a146ed8b2b8a3613d40f38b2aa463200c263520f88f611ba8d9c139254546b6305804921fb46b48c9479da61e09d4317c36b0a190be617c862f0f3937a62c9823a890312046f44f8b8afa103c38f4ea5853a3a9275dd0e708793ad6720829f1c4d3a5e14e82b71d253a061598e809aab009401386371aa939be30688029cb30e346594831906205ba6f5c6e70a4d36c60f5851b2349032e0048d7d024204ac6d880771a81002600480cb095237d46f54d498092352271cc5df0bc200ca6fac61700a2127c2324deb9bd637d41298255281e25026fac0cb1c72013401a8df5284235f47178dd31a7a1e543e9920f1c7938e610e821b006638e40044d9b9b3638ba71cc5ed0bbe19b26face411bd712a406580090ada0fcc2b183e90c1a128c32686370c760c24a0884c6895312a474f8ab5200d36461e881c51ab935be71182a71c5535ae2b685630ab615a46c682d12555358674986931d35339e6e582f31d252e4672c940f24d639b24f3c21b043a11240288032895338d41f083f317220b8471c80cb001212a474f8ce71ac2279c23f84751da1279ea07812f13ce31340508a6c93cf503c4f34d61a81e01444f3ce2305a2279a673c0090cae0f841f98b9105c2490a254c56d0ac61a742548d969723032c10e821b04a6013c019915b1c5e156c2b489431c4e0a7c14d8e411c564c0c2858e3d1ba613d44fd49e78436087449089230065210e0278e968f9b0d5c60640d1853a48c2065c00901a21f34065860d24a63a7a254d259097911467398ebb260637d2065c21b042e087410c8d971ac23bfc77380371b221204221806919ce0b44736825322b612a47688b9113ce27a4065803300b237bc22887590122023c14e82b303c2078c74988431d691146899874102be1142673cd971ac23bfc7738d9100d2120401b821b042e08746b58e6d04a6456c2548ed1172232444f4803300b2099c6f78ce702c605b404786dd08a135ae0348481006e0aa491b93329a73123469c90fc9acf0b842ed4d5d8dde0eaa6aac60d07de15a432b85f50e121c0c3554d51812246cc90a4d49a68a34e689792fc9a6f04ec5314d3585663ad2421d41f1c291f360688e41108600241f983e10c1a4a5c1708deb1a6a35246aa8d670c5a087410d915b1aa2010c1f983e90c9a11cc70e8d5d1a6e4bd418491c107061f346b786ff1ae51f3632684730a323e2c6b58709263635343e68d389a93359c10e821b22b60fcc1f4863b0c7239bc6a4830900b20bd469c8d6f1aaa35442b1855b0ad23574293850b09ea14646674d839b063a6c7448e1d1b7137ae0048deb247711cc725c60d20f619326c4c037007a36226f5c21d04360f841f9929705c2456c4218e2f1c6a35f401e8069025648ec3ec87e122661d8404882b31c561c249818deb1c9548ee7238e350c5a48eaa11c4f50e915056717847b1c6950362b68563098d37ae592922d1bd54c5e31691a69cbb0aa41598e5ca5eb087410c84d302354a5e2ed8008a49f0c348b44f55879e0dea421c0090cae210c7aa92438c1a19ba920c03b006e35fa87ec2a926893d560688e409e1f14541ba4881910e14cc44048438012195c1f083f305c20dbe30c866c81a300241f9821b07c20874068836f1016456c17091e09017202c24984871d89202e6aa84791aa10dbe068836f0936202a1b7c6931acd0346068836f10171a4c787415b8d263bb2068cd412482056c068812b056e3d5425d8dc3016a018c939875721e21d9c40580f91d120bb44214f559a82056c068812b1ea9034610e821b22b636243498d9f007a03420adcd410d2643f46bf8d9f007603466c680d102b53bc68f08d8881a3034477850fd9a820adc01b812b21f9490634e8e38a1fb505c15b856d0ac6156c2b492ab265e1a4c03380631dda3a2455a8dc29b2304c40958d909eab00dc0ad4ef5812201a471a4ef1824a04ac6bb4e9f8ada158c25e4e1d816a048487e4da380de) (ReplayFast.packedGroup 6 0x1d7453547d79c060bcc6d6475d9b3637d41f7847f092a3b8a3a6c74100123914125ce6f04951d065fa87410155173e30585ce8e832fd41808b2a8903182c02484808ce301d43eb45cf8092202a240cb2506b61d32180c139239109de024860b2325092e2b6856300ee131a07bce4501ee092c239860d10063a7c7228277049603dc338941485bf4724065424b849638d2145c60d0cd9092e14583011b12490498a80f706020a2c01b80391af2364c0348071019649049818d8703ea02543ab91992442369c31c875d227e43c4722827705be002427785490a3635ec6d5807d0102092c4f34301851600ec71188431c890b7e01d803d042e08743388d8909023982145c06904ee03dc0388e45042e087414583010b9e19c48e4813501d2047416682df01221d5c8cc8d37235a36fc91f8ed68b9f0c0474f4451804e46fa145ce4501ee3ff40348071019602443ae915f0eae466487887590012110c13b8e4501ee18342b683f30ac60fa42ad8569109a0c344f3863b0102469c2e285cf0c5a367c6e78e1b266602d469b874104ea0524145834f08a20e0c0f483c893cf360ca099334909b01a406580910eae43c4004807f1c8e4854713480b88a644bc8c9424b8ada158c1258117097d19c624e929a84ef005c07b83f307d209dc31d83010ce2493a283c50703de481c3ca4671842e005c004805700a60c0472280f704ee19c440580e7059a015401a80711c7a374c71192d31c5d202e2b68563026a12f2338c63b08e645ea180ce451ffa03da13bc2771c8a03dc0388ffd002e002402b8e851d1211ec01a8e9b0ce218b41808db884ef391407b807124763ff413b47d78c6a213213bc277006a005c33887d71b86486c6e647d780ce0494048875721e2466490a91bd1dd919c61f983e90612002410e82191d3e04d408d465d83e2453a283c60b25e5056e0ad8a2d02ca28fa0adc16d02ce288a07bc0851c8a03dc0ad84732212202c720415b82b63902181c1250121056e07b80851c8a056c1818035007a00ec01c89e70a0e132410b821d01d20b7c73084ad2211141e0388e45042e087432e80e905be39846eb861722ba141c7348d6f1cee2e448d4880c8607085c10e83030ce2047407146718ce20c0c69a80711c8a085c10e8edf239204d40748dc3059a0b7c0318e6501221e3c3fe4671860601c409886710eb23bd2338c13100e239142b682170ac6156c2b4821d22a203a416682df0ffa34d495543039c8a195c3388055002e01c416680dd060645443fe8e2286070c0c3ec92711c690c0e10e821900d2019c0318e891b860c0c08d467180aa014c02b8071042e0864073811d0ce21d64048809500d2019c03281e11d8a37947328e891c1617f499d941f1d5919c60388e4522a21f5c6f08e610bfe098c338835b0c2a3b623ebd1331a6a37943e48ee282b703dc3eb811d00e2085c0ad80690c4e1a4c8e480e7006a01541668e730ffa466c23747d781ee1f5c0ad8d3580e2505a32ec217043a197407180e9026a0b7c7ff47d79c8a00d401d86930fad279e2b682170ac6156c2b4821d09024aaa3ebc217043a1204739465d842e08746da848185be03a207bc00901ee01fc2408d6100e2002407b807f0902391432e87d713ce00dc3498d9e93cf002403080cb00e202443ab90f1244e0bd403886290196469c77647d7801201840658d971d263c6c01b8d508cbb353432e8d451dcd197624387d6890303dc25d800901ee01fc06584810cba3b9c6cb8e93126700dc068465d80e2120472286570196197431391a71b12185c336465d8d3a3b7a240c4811dfe121c76f40f780120184065807101ee19747738dc31b1a02d43eb92730eae1d9c07c82f71dda24cc72247d788e6124c8a98ec48cbb002403080cb00e234d424386270cba189c24380711aee1f5c4f348018c6a200269ace451b96365c6a28e1d1e3603dc499c61924a5092e32b91c281ef002403080cb00e239141f983e9043246dc9208d4d01221d643ab9151233235542218d3505da0c1c142830d010203dc7368d971b963854125933305a202d43a085c5174a069c23840f78886032c004806100e2490404887570ece46648db862708e235ac6da8d7f1bfe02d407b81a7035624cc39e4d6b8196002403080710c4e391499793051de135567738d6b0ffa39926a6d1b71a8a3b9c2498ec523c2056a6a2c487090a3c2269bcdb5247e39ca69ac085019601c469b91b70196021409d831914c1279e9398d7c8ed344e438f475b8fe21c7a1f7ce8d05e6371a038ce4500e2279c3ad884300123a5c03f83ee8eb70adc1548e6c87df279c2b68563098e195c03883ef0ad23a5c31f8d350a060adc1548ee71b963854736844300d2049430c88430012365c0138017006e02d48da827506d60db46f786ab03c6052493a82ed01f21da43b587410fb61d6c2e7920f011e3b4423991529a6b0adc69a40718c1a494c6a28843001201c46a08d551a9a01fca064d558e0635cc0388d451086350400480811a9a3554004856d0ac601f42634d739ae601c46a0863b1a9a1c2c7524d739a8a210c00480170c1a09d40388d411ae61c2c6aa83cf1d4a0fcc1f4807f061a0a2a6b9c60d1a8a210c004801704ea009c0388d4104a60fcc1f483ef0ad20eac6a6807f05160c3432b85f50d7a1aaa6a6c29d1d01210e02a88429a8b)) (q (ReplayFast.packedGroup 6 0xfe29b3c1bd26ce202a9bbc15904194dce84a8f57055a41ca78dc5a5048a3c6c8765367875619048b4807f04814d863948d7d109d4d7e1a086e90751489e2079226a6b7012c170534785820c1c89180ed0cf24d1c6f4535784d21d729a7c07b2381438e8718e149dbf19ec76f9347a1c64efa51fc6e9147d4d1627b871ca687163c70a533b833e0e4a99ac59323054cce2708d60a65f4a2429453239ea60a647bb52e1868249043dd871925c14c8620d83bd08794c3e88290fb1d4b0564752530588061c7297ec6f50e6d4bd61f28343022a43b2979c19b0a594b861a087bb085e1c6c14352df837e082a96cc6c5030e0df2969c63d0ded3c6e0da811485930b2478d4efb9df614a2962c4bb20954afe74b8854a55b070c29652979afe4a468718238a50b35fc9a38238a4eb0964784523b884248ea8a5d3bf229637a2939c1bf1b4d49be890874ca4d743a43bd857d0e9a1c7c063866125d13e4e3448f92a44f43a43bd84110afa35f43a6871f07da489a92fc07f22d1493e2b89100a4871c6c16283f8a483104413486c306f13b7e2c98edea47720fc42492379ae63a5a919c1bb252148b603b80aaa44f031c33082e6a41f09a4361837ca3d71ba47564115822a47aa903c4e123e947862be871ea3bf0cec3db51c9885208ea8e1c11724dd441e10d8343220d46de2be840f236e0882089c64b0d861c42086c113021946fe133818306f93a2607984291d1146de89090faa35b099c8e551a98b4e43da8bec5850add45c60bb8189006545660de8da6a29f104c8ef5139883a107c5e751258c7e44360409168a10715c4887506f87da0f7c1bc410d821a00ca7fdc17300651c862bc87209fbb0d143554f93886e3ab416081191b4e451c1884f558dce45c278dc4b50cbd3c261a180329dff27141dd894e9d4b1ab41bf46f38de63a9277dc56509793bd686c8ee7045d3bc688b908307f13bb620f841b17c93b9e02980e49dc708bc86c805323b13b7e079823a9db30fe488b82c50be93b5e75d91829da3015c8ae4ec98052076a762c339066e312275ac07b05113ab62d384390e6d3aa634285f49d4b1bc42fa4d938b06364a74fc6e922ed3a6e20d91129d2f1f1c21e4e93a1f63a3e0ac86ad0a1d3a3622c86209d13164411d4e8588620fe2740c19b041536b62098dac9cff06ac73dc591047139de0c3850e9ce7442c2be912127b90a1e2fa86ed050e0ea2736c6af24691bb637186ed0be939a620990d89ccb16742614e619aa24e7272ec0452641391e31492e0872f11e41cb465d89221972722c2172801390620194089c73019c7544e2b890a39ea713c2ab265d388e30592de8a97123c2a5439988f20e620c6c6c50319386e30d84609c2b10ac9cb4d618b063582538c58914e134e601d8d389c1f10cc9e04e0b89d24f4a701c4e1279537fe090906e9bf7164c9b04def88264dda6f2c4072249378602293229baf010497e4dd3808e4b626e7c06d1fb9137e22384de867f094419f42bf849e0afa3a3c24f0e8d1e8e12787a28f4f11143d344b3888a12ca3d2c4450f4935fe2c98d7e9af3109c6bc474d881e1d32398c5a30e61373602492fc9b9701d499a4dc78af24e826e1c49124592c960238b249b7f08049da4db980f24d0a6dac415269d36b62c1935a9b570a7c9354da78b4a35ba07bc61b01ed367e02e92c49b3712847c94d97885a439442585931afe08e4364819b0a5536568a9910905c1364e86c822f017a44f26c6c18b046106361a0818d1ea9362620185750e3a361e2c9883f21ca212c11d8d8385ee4efa6bfc42d0e5135f6207857d0ef643a4110937321f535ee2bc8165081e08826bcc58f26ad35de2cc84330e6535ce2c990e5109608e41c587289adf10d408c82489ad7162c2d84d61831a1b142864d55882a4e226a8c0df277135360cf85b49a8b1ba41d54d418b1215dc2d84d379b2a364c2b74d3583a24afa673d17d0471308e209822c906302d401f883097eb16440d08238827b042409e4baf8b4a04248764b918b622cae8b9872894e314cc8864a3f8b4e10e439949e78aa61574426c6c52715205e8c085b2901706f421883a68faf0c2418680bd26cd1d76208935f06f11d362be82228e631a0c37287308adb01fc8eb444f8cfa17d21f7c43925590fa630a8ef8872f00f42fe88170c4e17f48f7803d103a206c899919908aa14dc1ba4395872e0f5c1ca4301807617fc40b42f980ce489a16fc61905ba09ca125d13322a24a1207bc05b1ff5032e03c814b03fe076a004c0f71a82032c004807180ee38e2004ce4505be11cc0048071089e092c6cd40719c8a15b42b180711d9a37d425f40719c8a032c16f800900f601e408e80711bea1d02038c5630ad214a41f483f3060e11cc0388e450e9a442417c8edf07de383c28d8c2285f3018423980711c8a11f424a8dc31b1a3a2477380b51cde0be4776400988e62fd4004830122121d363a68ee31dbe1224762474d8e9a3b3423e8ec88e9b11dc23a8efa8e8338bc71e84771c690b7e0658bf500e20b7c0048301200d0b7e1f9856307d215a410c809b00f601e404c83070a5230745d787d681972fd406591c90011032e0658bf500e2158c2b4807b013a01dc03c852905be0fa41f983070432298c5138a4d14e206843eb40cb80e21d0400480cb07d201ec1f98077060e298c3a68e4519ce) (ReplayFast.packedGroup 6 0x3fec05654a1876610f2378c4330de25282797c12502423cbaa85c205040641e2091c123024e3cba3c1c78304714f8e2c693e304715426027922c9fcb1c5c1a08fe4aa0f16242d8550584120dac1075503830605cc08a5501868605cc0ab54ff837e14a29e9c07d00fe4f4aa76c6170ce90c4e5308312a133104c10b8f09a22e3c241fc4c0f8f7e16ca189d09929da0c4c607509998d2306c1948a8698170bdc179909894c3302c530431da9fe0c741908333174d53fe5278a550636293218ecbc7063a2eb2a7ec58d047553ee2c6841f29f316cc3c1823aa9ef2e9c1dd8bc4a9eb10a4a0e54f38b1a08da189c313062e29a25d2d4f3174e0c545d254f386360c9c5dd53e58b1a107c9f254f18aca131aa77c3c7077a299a53ac7bf0a9929865308a75064e298a605c32d06420ccc6054ab38a822aca764c0211d91298618a831b14c153b618e831314f1452e42590e5058210bc8a554eb8b0636d2a74c10927e5539e0118017032d516608493f48d771aeca2c54e588622ebaa71c421083e3022a70c1091065537e0c28210a9573b1455f51e1881e1dec874874d23c2031ca5554dda23a1c7a202c33d0809536e0e082850759534e0c08230a9731094a5c4e038b06380a283c03d0a0d50aea69942aa8bb517461f8c33076a3122a6cc0e129af05f41144a3f887228fc18781daa9ab013c05354d38052008c08d54d189761292a67c259005e00940eb83b0a99b186c36346a78d4e0d321c9c33d084a0e4aa65c2891d6a020410354c98426085459e54c78aaa47eaa62c6c526d5474e0d591d2a987070c03b820e9b1b160c20a80e11b1950e62139438a8df10bca3754c18b3a365aa5fc1bd0415369e0e88da6a97b32ac1da8cb4a977100c38f44e78dc2139c29351db8b06476aa0fc115283e00caa5cc7870f5e4cea202c2bb080a0f6299dc33d07724ceaa5bc01900520652a5ad0e728c1519e7fc9105a8ce4412a59c4bb106552c621985a3294e19f439b54af8dce484aa56c6e90e6d52ae33082e4a953101c0b1835d1bc9529e2d185f50de61a0c39b54a5a23e1f0aa51c6a909d20d32a22c42d288952861a483a8a93f10bc9a352bf88424afa355c4eb0d555276a49872aa9374394425914aa9331adc2bc816706bd525e26c84bea873163ca1c5469a20a43ec0ac9468a24351948908dc6a927103ca4954958786508c6f25493909e2154a48c2ff1d2d523e25d8240a91b012c071548b8bb21a2aa44c3470755521e41f8779080e44141a990fa8ff71b4c3fd52a788864a9aa42c6f522ed51fe872884b1bd24efc076947ea9070b3c3db54818b2234caa3fc67906214bf621992fca54f01d49538dcaa8d31ab4875542fa85e1df217fc40f28d1030617f80c0a3a7109c36991d31af151f633c86c90e4951ee170861928e151e61428306a8ef0b0488a82e300aa51d63098274a8e70d2435d91c6a8e3013c13a546fa1ca212c94283ed229551b60e29250a8d71a3c38f5277838a49daa34c77b21d244141ac90faa8cf0d6c87d5465880e15ec0b68220a8c71f0ca30c41b0879447e207857d0ef643a488f514b885a452aa2fc04d031d39fe2128e7ea23f1d3488f871ea70f18e437b52cd8ef608827ddc35b1f751eae02e92cc86bb1df43d5835c872706ac2c88393270e08e2a2ed45d19ba0f0467c545d876e0eec671545b8036008c05354598d8217d2a2bc5930471515622684490a11514e02a805306ed09f613e87c09d5319fc75454518cb2131aa27c01703215136010801701c9512e2c9842d047151262168d729bd310b46f4544784e6013c1bb4d5d83363572993c17f264e4ee2a22c43d21ce4cd27d0c04b1f4202aa9b6c6ad26d9510e309860f06f94cbe2ce932e84db0624136837ca883020418552bfa57e1caaa1fc2c7277550f612b8255061150ee25a91da84e70ddca168272a8731b4c396543786821b0c35e8286a3571c6c8d554358d021a1c2fa54338cf24efa0e6c1cd038e00caa09cf3f01020c1a79fd41306190b2e7a58f4105323cfa060c0c1059550c6274856ea85f1ddc0fd4a039406281c019539f8b1e1b4c6bc853709ba068c9cf5327a85a4c9c1bb52858b2610b4872884b25094ece21993b2a85b0ddc30e837aa75310c41d452f58b4a4bd2742c3411d09339e2c8853719cd09f64258d7e84f709f413d93a8a85701f40ea54298b420922881d10321f5509e2d290f6a84b1d4c42950918ace15642855051a0a242447a15423a22210f2a10c4d9209550562bd9414a397477400b91caa83f06ec95454178af61004a0ac1650441504e34391c1060d4eae0e093aa86cb0fb41b282e2a6b71044133935aa52f164c216834107524f4c364819b252d50462af940f81b20312848c2b7053a4242a06c6c522b9502608a92a8a803103c8824fdd89ce1b8435e8fdc99cf13746735291885a164c94893bea68f10b49a3526b881e49aa9e9c341074d4c3e207930ea783091403e90eca76b10440c480e104514e8602580a6a73b045412053979a9e0ad46b15187a30e477417353238b3a12f292fd3231ead3bee2ce8efa8e6b190492f4731909e35e2227c5a30e62113c39a538b8b2210b46bc81ab25213b7e2148edea7134e2415682a11fed4e267a082951e7d414682882a305423d2a828d01105723d02346d04f20a21a34826534d881e4d34882436386c6)))) (q (q (q (ReplayFast.packedGroup 6 0xa0aaadc51923394ffe2ba93fe8bf31c6c2fc86930cda3c9216bc06905ad4c4638c87170c820e9437b521580b24c4278ec71b0d3219b46b2412d9d2a019c78e92150f3e1f7c8de8ee8812300dc09680908ce31c6c38b868b05da19c29b9cf0b090e357a97fc6d31d823a8c1c38e20a4cf499c6af8ee508f63b3a933d2671aa61214763526788ee12446ab512fa25e3b3c2458efca3773acc2418eaea25f123c24a8ecaa1e71bac29350d59c6e120c71f50d3a1a611e42418ecea1a73b942478ec6a1a346f477b50c38e361c6412984490c3e17d285cc6270c523a2a85acf0d1bea3bf26d9ce291b5636ca855c5fd0bf63b6a13bc6350526373c8798276a14f0b4c8c950a38a3218c436d50a185960ac41528ff69ab301346ac50898cf6131283ec4cf01e63e5a806c40d0cd21da27cbc58d0aea53e27c4c7c30f8a3dee3bd90e90f7e3d4e0cc90fa904f0594a0091312ad50996022860904c9172e960851b0b96152435c88270fe9144e03c804d0a251e3e3c792fe950b0ce454247998f3248aa14ad37305420a547a94dcb88e6119249cc93512720ed44964c5b806e0a74933484183d6146c2a4479380ce0a7404844578c6a46ea1e5c6ff0e06408a138c3cb108209c430886130bee1c0c37d86ff2ab640c423b80492146431422b92fe8f23132c62d43cb87961bfc85e43cb8dfe18e437d87030c96184c306861104e2210466c90b51ef61e3487887910eca1e4c8af90d321aa42a4846847506ae012416990cb1f1202bc0f087b307960e0c191934f1b96426a7c4c139026e3e246dd8f969ef71bfc37d87030c2618343088841216a3dec84490a721a2012497f4f7ba11a3de6169827699b3184437f8cd9216a1bfc66c8f730dfe09c4aae8cd9908209c4308860d0c2617dc37d86ff19b23de424890b899b333642428491215933663348f531ef63d842798277009244ba420c6ff2abe336430886130dfe2104153907c908340343348cd904e21bec37f84770bee559c42090c4a01b09c4308860d0dfe42e423b90c299b309c437f870321521844850847721452d2e7fc900d052e3d0a3aec04904c9173e21c824484e3184430686130c9617dc38186fb0dfe1d746848b4b0b9e30ac13883bb19b1173e5a586ff0e06192c309860d0c223424ab78c39076a428485590770cd2173aab7c64b066a3422ab6c33518992d2e37d87030c96184c306875d1a122d2c19a8c2a9697192c37486ef0df61c0c309860d0eba34243648b4b066a31525a5cb4b06460cbc19a8c1d18221054a3b4b4b96960cd46284b4b8842163c9d2833529262d2a3aec75d1a1109c685090ab20ee19a40248270aad714cc6a0475d865e0cd43ae8c10aad31deca0055358b1654d49d255678c22184caad908caacb15fc284556382b2143a8b9c58d0b6645cc6bf44578f2a13cc3e984569657162c5954841809213cc1ab884108ad558626584cf1561557e3098703211a0a9c854544f8046513aaaec47b217944be8978456aab7421423b907caab3067c21293e2a9bf15fc875540b8032005c05194dea4c7502c336871b24c548bea00922f047150fe6f2922f17e950f6268918ca7ff162c20184210b662014403880f109643a43e393a50e3a10f436486ad07661c429b5c341079a4daa3dec2bb0f7a38529f0cdc70d6e13f29e5c40704414e3e03f9166a6bf20bc36d4e2b879e4d7a355c58327950c0615883008d0300ec715418d882606321f9c40727fd0f86088943e86970d2c35542c98d020b22004c3f3001219841f082e6a617012498547d7a87a1f5a9bec403271d47b62c993e09b1310549be4d0b80fa47b23b7c4410edd2c762158d888ed315d43b44b19963a342c2a08b18963b151429f8b1caaaf346c2a08b20aa971004aa54b51959614ec5a853578c1e4d5a6c3c41d1b0d45d62c591750b6154462ce95109edb108420e841b196d3d767ae848b1ed9555687a8376aaa7103438e55518816088a3adc75b0b615536aa689ed0a6627aaaa7c18304ce0dda96cc3d325b1553629c853f1425552ea118222aa9348bc2db434382e60d0aaa3c58b0b1a162460355458aea16c2aa1c61b22b953d607994f4aa83162c2c68a5eaa7f107c5fa50e19afa1d341f690e0a343107c8d051c981e64722a9ec59d0a5153c62ae94f08f071e0c2d9553b98f64e2c64555258b1a1de43bd90e5100e3cc611d81290b653cbe7978f3102563df2519d525146554e62b285570a1954de2058220aa6b303c4294b2b965616caa99c17f0421491e92384c681cb00a400d80e4829f053c0c8552984a654a28d6c41105c646b417355318a3211aaa97c5610ad612f2857c08903f91afe1a286be9d0b124c8574ab384323a12519cab314654e5e9cb82b3056e3adaa96c93b12520c8443243658822099c8df836506ed54ae2008222aa53095c17155278ae6343aa92c5450a7e28daa91c5411a3d54860348398aa3f28c42a08aaa868713a41a147718ee206ba18bc31716ba0c845ab4317865a0c5c5b6551d8aee15cc5ca436588220d92a8dca250a82296a5c8c58b17215466209927506f60de41299170aa2f100ca0d551583364f8a11bc58d0eaa08da973c465003a17d28e3c42918350d0e1a192e68d7f1afc8e355138032005c08d4ed988223b627fdc0531ff5544692384bcaa1f413431390349da3185c768550d809a) (ReplayFast.packedGroup 6 0x1471f83970ace1564284862700da0db427984f51ada37dc0d991891c3e206c8cc918e86db172c002806d0c4e45341cc400b86f60d6461740059c7e11440368719000a12ac0058ed31ac601a4338861d263642446f886c70cba07c427a836d041a1d2475b8f210542451c74a467188a2002c76980051ac600f471f806d1e3e13cc6e187cb0fa21f548cc913f0ec248e44208f211c2e451c74a8e391d6e1c04791400b800a002c15b8d52801711440028719272e002c30e931b06da4244363400b88a238fc00284ab00da1c642ac85670a12002c30c82b71ada13cc14f89eb1a963be4aae400b800a1a6415b8d64800b1144002931b0162390c338800b056a377a338c451000a02c46058e42801701b42288e3f000a02c472186270f921f2c8cc800b0ce21be47614671aab63b02005c06d08a238fc027800525de0d3c72187c90f9646643e8876d03e649740059270800b11440028e42836701e402783e30ab207fca6a9185027208ba002ce3f0ace1564284804f00da0fd41f586272156001476d81b3231e387c3388547053e3a82338c0050ce106ce03687d92266374c6fb81b30ce30ad475f41b38c5e0dac3da86190f324d22002c005036619c43fa8701053e3a9a3face3f00da189c14f8e831d0e13cc49f4671800a19c43f9ce29054638b2338c671053e3812338c04f00f2080c95a84d3015906ce00290ab1c7e159c2ac850900da06cc3f984f309ee3b747048de30ce2080c90a47f3800a06cc2b08e3f0ace149c2ac8509009e114403687111a0a1464693870d0fe638245d592b48fe714640368bff0fea1fcc89991990a5e00049104bff8ac2159c2938bff1839341614f8ea2983b013c0368d27183a15225ffc06100ee01e46d78e471c0906ce2b08e3f0ace149c31385590a12013c228806d07d60fc4129819b0a36463c1d887dd0fd206cc27992c1142634c4682819f004650245ff41b39dba3a1c34f838d2145001671f86270ace1564284845100da01ec00281b3231e1f743f48d3109e613dc76e8de30d3e428c1c1838b269e3aac2ec862e9a63146c2b085670a4e013c03692c11a4e3076698870c8367158471f85670ab2142485580050a4e01ec027845100da0fd41f581b30a8e3884704851909e6349c3868c1d1a6307845d580a6983b1464895874897571c5c26b873a8a8f01ec95a839d026e3cfc75a41b38ace1564284800508a21c42002c6271c7e01b49419147000a463c2a340058c824d3c1c185670ac238fc8a3852925061b24264806d0e2e1f643ee913323fe44fc5d58073181613cc29780050365302e15a8eaa9757451c9418547856a381a0d9c51b1a62151c0d9857522e524fe0f692c092770e0c28a80ca9253466438d8719127e17d432091bd1d0d18ce3198b24909b313c35b8c2a8f6b013c1b5820528b60652338ce871d56025e03a809686df1c6c1b7462f80b24c022e5c4511c85114e899845288a32134269884d0c5e1144309871b0e32094c32485f50ac2159c36485270b9614642908e130f6a0a741598e9124523aca2e5c94b066e221a228c84d0c5e184c036871b0e32094c32485f508a2007ca3a85cb1dba1c0c4948eaa8b970d3c01e86710df61c0c2e591470f6a24a414e8e828b97172c494c2b30f69172e75f8eb31c0e181c27981eb0b951ed64328339127519c61a780691e2a19c48e08383079e3b0415981f507921ed4049467187ea0fac751829d10ca19c419283091251213630988031c920fd4426861310060fac8b6863b061218bc0368e2905ea4e3c60e829d1c511ec617a8c1c8c5f184c3178bab0f6235925d5c6130ad61584251933f10061e64a8484c68f330fd41f187988f63354c30187b1175635c437f8d74975735b46a9861300da1c6c38c85610ab2159c12986c90a12357c29384f30a32349c50988298c9217d23d8cd5300da4c6c69d8d5f0e121bec6a78d710a3244b2317c71b0cd901b60368e371a86121471f406d809e01b4a3a87ab0c5e434c774479982720b9a317c06d0f56013ca3a862f08f2390a317d0d31da501b603680770ac215ac25f847307ea0f8c31780af027238dc60584791c62367c6fa82e68c5f01b403b8561004e1c6c2b5871904a61e643178ee90c2620a42fa462f80da01e4706807b1d1601dc6e2809903c20d3c2b083eb07e242e4317824907660a8c1c383a714ce2eac07987b08f3301b40f0834f00f201ec60584830c5e3a44709838705461e62317c4730ab2159c86991bb261a02c43174c0b9c8601b403b8473109b15ac2b08613246120a631b84c680db11cc03684490bbe179c869864d1e163ba423b8ed280db11cc02780ab07ea15ac036884d028f46cc09b80c480db013c23980ad03c202ac38d83f50ad61c641f1856107d615641f8856704a600cc0a3884d236604dc414834f2a1a055c10181b7288e50b479f82e70bea532c6fa90d300da3b947858d371d9e37247598e910c6e302c02180b505360934953406d9b163a2c6c78dc51d8e379c126806d088213d44184d8b88ee362c6e08e871bc63aac01f80b5049a0bcc14d92a6909b11cc02780ad0ab2159caaf87ab109a4c32ab3cee51e1611fc85a555faabe559c77284751df9559e24484771dc1557e7638ecb08fa3b3a414c3f507c609bc13a861905cd003e412882910221d9400780d2aabb1a4c6b442838f42)) (q (ReplayFast.packedGroup 6 0x1c2c60581d7075a1a6c827905f203a2c547ea4c0b889241048138eb1208d281e3ce88e48f3310d487647418f3a1d042c088e48e83463426889e90b7311243cc8a070e8216e2503ce3708f2230472145b9940e16e4460812c8b73112c22685b90b7615ba503c799103f40fc23b90568f331e64224881e8f3b1e7422488c1140e409481584832051281e3ce88c1140e11dc55bc4792099281e3ce88c1206e123c81a48c188e6179c2ef864c903f409423e90288feb093c12883d88fab10a483e47c9911a0c844f2479d93d21fd440f87d50f92281c50b879d110e2adc50b821f0062007c22484a7014a23040c881651f852ade3ea8ab7140f1f2440f87f5140e302c3ce89fa981741042dd9056940f207c503879d1c7e38f42cb910e940f27ec3e4c7c90faa281a5ffc44d1bd524ce26989328fab1fd42be87d5175716cc2c38c2e8fab207c22488070faa302a40fc7f513d2103c2be8213087e1e645d584d31176215c43e881f0b0e168c2ce85a517fe16cc3b48a0d1402242c40286670cc645cc216853309ba1b2c368941d0fc61f9407787a6903f1fd43cc88bb0afa087c2248c2f100e1dec874881f280243ec2c289fb09ee3072617c44d0b6616242c58a011bd6283260ececf1d9a443a5ffc4490b0e1fd42be8bff0b66201c605c81f13f52ffe5d587f50f322ade4f484d3110d1e6655b8799089216e42dd8e311c5e443a5d5c7f5156f112481347f58fea27a2499c44b0b4a231a494c77d0fd613ea463c109097d2226210843c8feb1fd444488bb043e00c400f87c9032211244fd88b502ca3e8c3ce8fa8917700c4013801f005a280a444c4c90892129c0528812910f3b14444481392860cdc43e47f58992112425388870fea201c3bd881f13f635ec40948878b0e113444085270b16132422484a5094e133c44380a50dce0f2c3778953118e0efc4e44887889a149c373888c910316242c685870992112c48a84bf0212133c44347f589921124253857d0b621fd441448419102284c2a084cf108222fa440c5330a7622ec2678841814a2202414ca010a76204e26788b5014a21f23fac7f5089a47ec3738a0c8feb1324224881313f61fd440fc77b21d23a4ca0048139026103c3bd90e91ea5204e26487f5909e112c22691fb28fa4c8a3eac77b21d2500427c90fa8f931124226857f0f92142c3e8c6ad02b246da3e4c449089a55923dad26f1f151e7627984f5236d1e6622490308d431a8414883a50dee1be489b439b873649fa3a4c16702c62d3a34bcc2f168a0594577467180f6204a2fcc0650bf1180e034803b21f917e601d81e9055a024a297cf49024a3e321ccc40d0cd215d438f436d8c063f7a096c12d209a410423f903486d70dac7e7851d20790dae28d85191fb10b5e16b8fa309e63eba16bc4f709ea40b2096c12d2086120c819412d892a11f481b411b8cae522c336406d80921152002c11b1c7600143d5806d0c3e0174a06406d800a01b430f862f0ab2159c286931280db001498a800521860dac320863d0ce2127424f806d272e0b5c0968d6285af0014338849f093a4e5c861836b0c8218f4311861f00da0db42fc881b21e20b5c74594191ddd0b5e00290c30c4601b416b436d8732355a1b5c0050ce21274297411b800a430c08d84c90f39046e08d836d06d6190c002852fa2c61eaa1c4c40f22263e2a08dc36d0236001430f85590ace02c43a4436da62a00121b5c11b000a19c42508e4282370dac264871b000a112438c861f06da0014861861f02363c7434a8d630c6e35a208dc11b00da04c434e86950a5e3c9474e8799108624cc1c4452f800a430c03686371e323a5442189331b310e666a58d69053e486a1c4d21b1b41046e1c483990a5e00146cf866107ea0f8c17384c90d2e001486187ab00ba11242b5856107e2159c12984bf0d0e01dc09980bd0236029c8ad95032466055a1ccc00509920e64861479d8c7a54ba3ccc29d1d390e2604284c9000a1eac1a790c322a64c543cc868f095a18dc31c863b1e523c4475e8e9d03ea0e223ccc0050c3e01742ac85670f391d26317850c8d2f1324a974671a2a600121b5c69b06d5172e2b58561232114be34b8d6286df01e496a4005800a38da1b5c36f1dd506ce29791292311046614f8e28800b0dac002871b0ad61c642b0871704a619c40d986130c6e17d400f92e30d1612fc55a811907d61c5c5069347121506ce1b781b309531a6c78c41b3800a0dbc33885cb00da197455a81b3156e1f2c8cc91bd0d2e3a620d9c1b3000a2ad43a480550f320adc2548d4a8f330a7c0d944a980ee04cc2544749853e36122e5c71b0b963b4c30987490cda3b523a4c0050d363b2a338c0052a5d19762b591e28b97001434e8eca88a301bc93843998c6e54ba1b6d1b52a5d0dae0028e3a836700144a1806d189a1c6c38c8253094a184c414400b8d3237ca002c06d1c7e00142e5862700164c6c718918924fa206c8cc918f1ba206cc6fc9147237a37720d9c6272ab5002e2e58627000a38fc228806d0e32156438b856704a61424855836d1db6191c40d881f21e246648af918f1c12002c27b8de3036612ac6a9884d24720dd41a7836b1dba145429b8eab12520f242ec916a80173b6c2b385590a1201b41f183f1189e12ac02781b31bc60e640058eaa87330fd41f58547256a04dc6d9436d8b96) (ReplayFast.packedGroup 6 0x1f82224c40b05aa088a21fc58b0b1a2472146c00507ea0f8c17140718cf201c42f685e70d16281c123828d162a214c3c487bf0e8222ec2c58449089a242c2168239033654f45008bf5116a1aac4fd857310d50a360388a0c812f160ca2a40718e82007c45d40318336089a00fc9d5003e538443e4027820e20ca00fc5f10062009c4098071003e0754298890b051a025c456428d8b46242c2c687170896239487287c1100a16bc25f810b087e0a344d8832312f110fe4c9832312e90a361dc89c107fa518204bc8a7114222fc1da83fd296a39fa00fc01f27b100b6a9f90e72835007e74f80971d3e17c40188027087e075c37488130e5e1e0c00f88af034227b200fc031004e007c01689010e160a341d6472f8b1a3a7c2d185f10062009c21f81d70e2e1cbc87288050f0623e42ba85b3105226e445748298992112441484a691f3384484185b08e5f16342da8239085225fa04bc8f906462412038c5f10e5e025c03888b4812f00c401383cf122e10fc0eb40718be2204c018802703aa14c42d18717089611243c1890709a6129c25f8071012e443a483c9b5120e26fc4f649018892227626984a48e5f17c444e83cf1202009c2f8803103aa14c439780270be200c40ea8fda920322b419a8896913b17c40188027120210cc21b81d5113a14c6226859f0dce14c24e0c90513c226c44dfc53b134f15d4aac4901861e44dc01385f10062075c48b889d913a1cbc018802703ae3f6a44ec8ad06462272397c72f1382068448048e5a306269c20f89b090af06ac7ed45af8992134c47285af10ae26e629d89ec934f460c5fa89c091cb15c44728217221d21f619c887c84e70d04139481f8892207c81848d38f3a234a465c79d1195173e51f85ce9347460421e499b82da251a4c7c439061d23962bb88e493170014967495d8d8a39da1afc35f10920f5c74b494f8d6e3eba4a5c19f1f31251e16b8fa8928710e49f84917868210cc6a248f188f63d2a476c5a129fd23ae052821091d3444411048df88064c8246cc42b22e9221e7a882972029220626785b28be317c44ea485f8f3a23c227ad057206213d47d947c9a7122d2a2f8c7c9133617c4201879d10be23341e09461087a506c46c8421119646a44784841900e43a46e345f188061f2442f88810aea17c4224844d0d560cd44a589470b12371c3f8884091031d044d3894f0782518421e941b138a108448b91a91441217e3e48741089211343e190e9140e217c4d386ab1b8e285a42fca070f8a1efc3e190e90f9217c42268575260a1ab48fa88410b12284c6e389a290831e0c42f84490b6216cc2648841094d1f262f8879d0e82112444088ed11d615d42c487c90f861f1487487bf260a16c435685331cee23a23e4c8810f3a233420187c907765182420c8412a9922062f883d3089a358444388df0d5a05fc2ba8449128625742c4888114260b5c2a649438806203c3e387c9128651824aec4490b620b5c4fd48878e821e0c4f78c1d110d237e2f884030aea4c1442388490f7e1f1c3e494610776252c4a3858910d714cc2d8485f93da5534a8347c987a61e744dc87c910be0cd4466485f86821d0400f8217082605fc6f7837704e652fc35680051aa21eec443831d2a5a2c74199886a8f930d043ce87830bce177c013801f0f92237c4fa8217082605fc38b8875259e0dda3e4c79d0f920294a9988e48f931e743e488cd0666217a3e4c3410bce177c013801f042e104c0bf827306ee001496787bb10ea1f244c54875886638aa2f8c4030f3a10fca3685f111b224dc4df8bff07820c9c199898f12ba354443a49bfa8da113422488d90d5626fc3a089c50f821f0c4e490e91b8e263a2f8d46d087e34142f88a0c9a0b100c3ce87410f06112422689ef11da1aac77f8a1728c21f0c8748dc7134e221c1e98c1d814a54ca2f8cc1d0be20ed41dd89308be3162c20185f0983b162c2ba843f08061e743a083d3183a4c14356894328c21f0442593a5189f1b24617c73b0e1d250e1dd8942983b51b421f883f10921f1c5ff89c90776254c20d884b089a162c6b993a50d92149c8fb85532202232a4e4c84b21ca51b421f83d311b227240bf858b274a4b7c3648901181714b40cd85b497ff518421e8421139117c6a3087c110964e9436485f09757162c9d24b15a77e242a2b1c5630b7d2ade25d85c092cf1e7446f49158cd2259a460c36b1fa1215e29c8545117d1e0e3c188c10906215c23985e70bbe1124326902a9183112481288578f0611dc24788c1206d181630290a69023154c86c47cb8e76415a3c1c5df08e6179c326844920522adc81a472f833e068c48a45f1889a47ea21fc59f17fd0db6814903508f63d22113c58d084a1e0a04bc5ed0bbe281c33687410e5e089c2c1855b0ab2154c23985e70bbe009c2f886c70df21c1c382888706da40d48279055203241343338669012e259c98e900e86db113429389fb0a662802113c72f0bda177c503866d0b0611cc21f8449162a40a481a904f20a6199c331885713f613e43578fa9044e3e0c1b687cb102218c4a8786ff20a92c562c185710e8200c4013801f089200b443e8a0313f6133c16b85411756089c45a8807277243a46e3899a8e5f17b42ef8a070cda160c2a985e70062009c224844d09a6170c94389330216129c252868b014a1cbc3828ab50a4e))) (q (q (ReplayFast.packedGroup 6 0x1e42b0871701561cec26a85bc8cbb1be478a43af80a20ebc0ff865c8fa71f4c48048dd9d660d5c78947d38fa638b23e6cef306ae3aba2e5c66918e90e3600283f107c60de47598f13055a237217ace43071a395c08c890b0e0a00141fa83e305ea184430682e30ace1564284800511ca172c47c87cd1cd639e47318491109923e62b385590a123afc48e884c8f9b1f341698f0d1daa3c9c24893408f9b304460683571db6124478945cb91ca00146a78d470b961f346b648e5800a23946a782a71a8d0bd617a85e90c990bd600f87190e361c142fa863b11f20bd2472c00505520acc72f42f590061c1438d92670cda0fd41f58309000a0f8c171890505ea239248eceb31d5612446a7490b800a0f8c1f8890a871b390c08c8e57000a0f8c1f8838d12171c141bc438d9cae04647218d9b0e0a0e342b385590a1238c47268e3f09e633a423b8e3685171c6c14544a9877a51121c6c34f0e0a1b7402685590ace1bfc1c681ff029606546cd8508871b1c141f585610ab21c5c1f883ab0e7616f43238005071a1f4c712438d8ace158429583f107d60eac7598e071d063b04254838d0a3a04dc67b833915451f4e1ab8e4c8dbb001436e8e5f1cf20d646ec46dda3460d5c1ad8dde8c8f18ec9a74547800a39f41aa8df889530fd41f583071d8236f47598e830a3a0bcc72c41478c361c42048cdd70dba024208cc7d30952228472b8701028e12a408c890a895312a42a3862521a613246fa8647122b1a64775464789061a6485a90d28a8f051c2548e5702321c1c38085fb0c8e206c8cc854721a23a8a2a3c5670ac2149c08c85470ace158429380050c8e207440d915121e224547338e8b1a7a36ac9008d8f1b8a383409c804b00ee080c0544915a4da20ec74845478a8e355c9368d5e921700147128e511c6e38fc2ff9239242e3c120a3ce570952051c2a387011a8622842b085670a4e314471f8e3700d200141cb85190a3639f476e8e211c4e140c6d485d9248918963128d569143126c2438ee48c4b120c6af4547800a0aac15b8d46828f1c040028671028e38947288e3f1baa38c4155862524f9051e00f867100f609541fa856b07d60fc42b38051258e151c0a390788fa7228472145fb800a17fc2fd8e788c8f4ca432386251d4519762ac8567256d172e0028d4705a63592254c8a10b9619743e984a91e011f4e32e869d0fa51ec6002890b0f6239c2485c2d305a236723e9c6991e051976310871b29d9188600283f507c60b8488485308b9722847218621000a1a747ff82ab1d96172c6ad865d0f2b0b342ed465d800a3ffc024871b0ffa1e5433687d30c2a3c1c6e18efc8b97197438d85cb120f1784336465d800a0fd41f18d668b97172c32e801f00960fc42b38133017a542c0544901800a3892310c8a10c423b4c8978ed3000a398c1558ed505a60fd41f182e3182118864508e570c421a6434d8f008c4300147818e711e320aac2458707003e3c64002871b0e32188479389010c4618a42fa82551d3124060028e71009206cc78648a18e16395a3d8c2d51b010bd648282f505a624043d88e9885eb159c2ac8509000a396c45082f5198924162b385590a12304464988a112030a4c1548d4a91f315642b3861116021192472c0051cea0b4c79248dd86ae30aa469c04d00f207fc05448bb87d60fc436483a9232922b620f84010aee54941114897878600b2446c01f085e0b041a087bb220e0874004945300664f4ca3c487d8c7233643264865803e036c932485f803e3564019885b81aa063a3a4c7490d2d1e7600f86191df1000e6d18003234d1d0600d92028be3134c25745ed8bda3d2c14e90108bdb0adc14f8f408b5f0f34976401f8be2007a225c521206910fe2648c0e812f041c9fa401f8e82007c21f887c80e31f04a0d401f88961e7445688dd0a76150400f89e113ba279499980970b16264c35684090aea1c7441f884721ca1efc03885b2889716bc4ea407180e2112c26484bd0b3a16942f645af8b5e10fc00f888d0666254a2d7c43f084216bc42d8575080635ac40787c7087a0f1c43245af8b5e0cb419989228b5f10fc19985af042e105442f952d101e1f1c40390e90842225c2ba84030e3e237c21e8661126e0f0c29887bb1261217e2ba8d6a903f15dc6b5918111951e0e267854c8d573f2c4034675820e10d48bf45df87fa177a2f6c8ad13ca241445a89e08bbf0f0c21e42f7a7ca0bdc8ba45b98b421e6221fc5b91176007c21f873b103d16e62dc843f8e8210fc4e68933003e2794482842d115a01c422584d3264613044f0857501da14eca0e443f8bda27a4038843f09a6170a21fc01f0b5210fc6da85de887f01c426984c1021603b421f885e8bdb16943c145df8bda177c33a873b0d551e0e10c801f00e21e6449989f5130210844b385750cf639248ba910f0b061e0a465c4011111141e156850690bf232c42f88d321c637a2466c58b1c2922fe21590889053037c17047838f0620a245ac42d17e922be92f829705624272443c88720151ef621587bc914f526c8a44295852a408a450c0051cd6398c2798e788a630fd429847418e8222ea435c57909ba059c9f0482993d6150445748138d6e3f222f3cf610bce3d9a3ccc1070f311cbea6e93be8d57245483045e788f23dda2d7c79d119914c600282e2889b02940a142838506) (ReplayFast.packedGroup 6 0x3640708032988701f49434c398cd229f2298c341111a1c64002853107d20de2615c021002e038a60ed42f2801304675d8238981f25748a992d8981b0d041e6837a97ff15e43d44bf58b321b9c94093ae9697100442788530ef61e2411181211bd12c760d0853b27c52c5608492a8960310d4083824093bb10d44ee4aa38b024eba51fd32f0982066c33c9290944314ec2d84a178b4a284e87693c10eb528362c4898092a713a40e4852a805300a40118952940f14ec6a04a018b1615cc3a78dc68f3b0b043ce49fb858245fc3cec307222a1e7417049f58582036408893ba93df0f4c10548e9880223a446549ed8ef643a4a3449eb82b255a24f4d0e50b69279621089e187fa15f4a4a428b800a14c4712828b0556390a4eec59b2416007c12249d589a217024e6c421172127262c093bc938b068467342dd8d0619f41f84091891a024216cc2d905ba0fe24e0c0a3013a00ca4dfd28923f526e60218454936b02f4029801e936343b42f2c3db045d178e2f183cf068217942ec82868d471ba46bb430380c60c0a27fc6a309fe1b1a4c9d0491f1e049c7a74651842a43943f187b7047602ec32887a5057d26062b985b090635004418874c92ff42049a849798b4612d433e84c2803f007c8774975803e502a4b3c01f25cd254e00f9518926f007c76c4933803e49d2498c01f2a05248e00f8f08923b007c84c4915803e3fea485c01f2a19241600f91708d77007c35d41cd803e0732480c01f283d23e600f923291cb007ca5348dd803e52c245dc01f2811228600f943690b7007ca1a484d803e3aa2227c01f089d1ffe00f939c8fe7007c78d47d7803e4bd23e6c01f2385045600f8114821b007c08647b1803e3bc23b8c01f25c11bce00f86f28eb7007c6c94735803e1f5a1f4c01f07d11bb600f8d54850f007c14346dd803e1bb232ec01f27f9061600f81848c4b007c89e45f5803e4e522a3c01f1cc112f600f8d0a87eb007c8e243f1803e17d2019c01f00650e5e31480670bfe0ab401d839705020fc404983b9253e4ca21f8c5ff24390e5e31485ff055a49e21c6c06503c605243b88060801f003c35c4387826e48b21bac3cf0fed0bd602c92d084c7098c7a384771e89098e2488485204904662ba858b0eb501b62bc93e0801701442314001800201b4005838d070e0bd432181191cae098c388856b0ac21c5c1cb8ab5097e4e5c03d8374872f15ac2b084c7097a01fc39a810b258e4e5a131c01f04aa190c002871b0ad61c641f185610e2e0fc430d90f5236a17d41bb86230d8e13bc1318081097a4e5c1bac05107e9098e002856b0ac215642b38263055e4aac49f8e0084c73abc70392c31bbd018601d80650125000600f806d00160e341c3825505ea190c08c80050e3615ac38c85610ab2159c00092ab0c4e098c1cb834f0a8e19042fa87ff0bee1b748f7805b103646648c7837508e238046a3806100de0a441d2814b03fe36dc08691428a8f159c2b580050ac2156495582631cbe1c64388861b21ea1b1c6ec84ef03e63f8c2a44397870e01b400085670ad600142b085592556098c08c82f500160e3432183e307e20e5c364852719d655543884397803e0e1c03680010ace15ac00285610ab24aac13182f5071a095438d87191cfa19042fa85f708d5098e00285150a32146c73e93111c01000608c800b071a00141f183f1000243d41bb8c2b003e0bd42ff8119070e0e3438c871b04aa002c000861b0bea43d4320806d04c654c475783551bcd098e2a38ec08003007c17a8119070e002c12a86430e361c6400086170bea1904388400182320bd42ff838700da0e3432183971d723bac793862723de0d5c40e881b22a246643888263231e000470c84710a2a4c421cbc00507e20f8c08c837905ea17fc1c3806d00160e341cb87cd0dba189c8f7805b103a206c410915123321d7c130918f1c5a007c12a83570d02369470f8d6d0102052c0ff803310b602a21cbc00507e20f8c08c8379071a30aa036c00b071a0bd408c800507c60fc47358eb30bfe0abc77291ef103a45448c58ded21ea0de446e8c2a80170e3417a811900163b3c0028e6b1d660abc2ff86251dc9002e1c682f50232395c48085ff00163aac76382af0c4e47bc40e881b104245448cc875f2316463c3408de31c12144c6a9400b9c5a17fc1579339001619741cb8ef30c4201b232ec5ff1aae18968f7881d0c4344cc6e6400b801638da036c81d1e0a1be477b400b855e4b6c99c85ff0e32189c71191ef069e207440d9133233201b48c784ef0c4237dc3638615001518866fe824b829607fc026824a871b0bd486982f5071a190c77293730d32559a1c6c49b090612546ab8ee11bea24521c3c2f5070e0e344508624871b0bd408c8005070e1fcc72b8e2d0c42357c7358e91071a22ec32e4621800a350c71281f5060238da1d7c3b528c10e1e17a81190fe60e1c31090d518220cbc62143878232395c17a83af0fe60e1c37c90d30e2e31541f583f1074e30e42b085670a564bfc628438782320fac1f88e5705ea0ebc1d380050fe60f8c2ac856706f214243d88c39109a3afc75083871c3d1ec686982f487eb02ac26a873a875f00143f983e307e2144c1bb83af07ea1b748698c2a87eb144c2b38559075e142c00283f107c60ddc1fa87190d8e185417188e500961ec460948e58ab2)) (q (ReplayFast.packedGroup 6 0x1ce416a82630e660d541b983b30dfa4d440c8837f0822100443f832f111e23d21b9c08b0e720d549b7823519ce1044433435581161ce42cc88e105aa098c01780252766077c38b8355046a0f4c2f485e10b82083c105837325921c521aad1170ab6158a131c23507b6098c1e9837684c71ce42e085ef0bd2178400e80250be6135426880a906aa259c131893c85ab022c39c80eb156e20ca045c66f046a022c1d982d519ce1044470887f078e2484196831510c2249c9a983bd11e621c449a487f91320c9c44a47d184aa095c43f93a310cd19be04582d511860f1c4a842d59412238404583b30fa2108411a825504b2094c1bb83db082219bc356837d02b250043bc8781109621247c589710752219c43f82d526a635e448849718bd217cc36486f70e524d8c2c789108cdf08d41bb841121f6211c3a9874d0bde1784129866f10ce21fc9a98cc511e91f4621083b3046a0094017823310e2077c10583b306ee0f6c2c9825504ae0564a008779109635cca3f8e1512ed0dde12c825306f21f441bb48718b2610842be840104aa096494b887107b61b249b0487184aa0964129897081172384438808a92e30eb41d4819b07b608e41bb878502b24b32438c23507a608d412988711411022e11a85e90be6022c37b83cf141208d4470825310e31084200857d1301022e11a897d11c221c4208823512e2222c461808b1435222e21089908117166c4e389510346256c9a68c1d010e022c29b888b13e211a450c495b84b2094c4ad497184b2094c46789911436271c461891903461644917895b82b205941bf86c5143121c611a802f004a25f40ed88e1080227f443889d9119e256c4b8832712a1256e21e87c1109635e4451802d11fd21c64fb8421080210f43e0884b1af2256c196887093ef25c4196888a93b3166c11a88e126a609147b683db14122646200825904a615f44738ea511d12606473936d11d125f612a83cf1aa60eb24b9c3b512ab100c74d871c929f163460843a78aea107c12a82590b624f8c403819b21d20e9ca5d83db0cc254a216ac66912b50b4e16a82d291ab106c20e88d506da25da169c2d31efd204e40983d72931252e2ba930491cf440c21e486d843221b246dc4012846505a46ac41f083623fa454c15929bd223ea0d87c30ef6505c4fb436d84aa095c21a836c90ef15044c0486d8e2e10e488b42cb90da0b2c45b486d9a8a21b44ce486790ee0ce4197886690ef21dc198896090ff21fc4aa832f12f921fe18c832312c121e62ba955290bb16348e445cf89c247ea234c4d70ce50db608383068597227c0b6888e846b0b2c62a823510ee4da445489910bc2007401785f30d8e06541b689d8846b08d462a8878846b315416585e1003a00bc2f9818f1aaa1b1c2e7885d08d223544ce8165046a4d4c191897288d311a40b3886d82c6239a234c025005e3ebc35b88db0e721a8c23481d51376252c486485d90da217443f8163129d355662a82cb0afe4ebc9b4886d10b221744f2888a9aa70954012802f04b2075c9d481da90f316041c0887886db059c4a7426384c60db26a3c5812879220e2f785e11105173e1658d47116d11a6012802f0b36173a1aac5e90bc2095400e802504a602ac3268296859731542344297a1420b2c808829720050bce805902306aa0bca6a7c77b21d20bfca334d3d876a34124e4c415110719b4a94446993a211a443c8883066a23ca441d353110524e64c688d7877624b2441c323066a249a234c8830806506c2348335125911a612a83b5078211a44a88939065e0c8c490949f124d11a62f0801d005e1ce42cc93af13921a8c9a884691376065c27a48838f821f0c872884b1106265c1da83c105fe34f4504873913921a8c46b4d3d87660954a258d7f03361b241d6893891071f0c874877b0f824394201825311063fe469e886d2046371c882873910fe217444581811d02512a69ec2531ff21f0c874877b0806165c26a8381132e19cc2c08dc7220a239a441c403110634f44cb4d4b8afe4eba69ec7c321d2371c9b489f691070f443e190e90f82439443688711cfe220c69e885d0b024d543838dc7240e21fa69ed0e90ef6519443f857f28d134c62bf84e11bb643aa682d1e128c505060a0820c91df43a43bd840905fe441483b48db91ce279450c48d18e72263a467c41f08422462464c25504b210c40e886ef0761204e6988dc685e70d5c8db423584aa351c11a873905e615ec890899111f626a420f859311d248bc1d98d05033606844c687f9133d0bce46a88db119223bc6e383fd078651141978323107e235c467914b11a108d66a385e10be613bc363802f003a063c11a881311a908d612a8025005e352c4c888fb282e107c3bc877b21ca1f0ca9f899f1a7a26340ea819f266a3e6c11a89a905e644dc4b94d3d883e1a8c69e89a90766232a6a5c6b70bc217cc27786c71f91351e44f9121111d35160b2816711a920e641c8fe120fd350e0e287f89a7b095435187f91352066ca2b4d3b880e525269bc5270a521b240cd91d09a6321243e385de9a17167ca574d059a0a0ee41da88a89a0b227c1de899099cf0074017825904a60de41bb86c50321336612a82590dde0ea250fc9190b6a287a08fc11f1ea1331616a82d12009315619b894087270ed41c9430d885e0b041868217082a0fe41a383490f3a) (q (ReplayFast.packedGroup 6 0xc8c40386a1183e447c5a647918dd225042d48791189a2374052864b0be311642f847d18f0a439487488050eeb52ec34d85b28d4715d435185b5044e1e143aed0e90d3652ea351c19b0356342c62c42638aea107c2c686a30eba16c4aac93e3100e203c61d877b0f8e177c61683410eea022c200826316991dd61d981e5229e16dc5a6475d883e15d458e8c590eba30b49998b4d08021dc4a0d81ed03e655242da477188021f043e190e50ef616d40f382208ebb107c2ba8b1d18b216341fe83c31822066c68593df18b91a8e35686c5185a177c3e190e926090dce1e783728d4335446c442d9800a0b62337c3fd112d0bd600282f48c831904350461380ce316a306c005260d17ce00292f88bdf0014968436f809a0dba2f4c5a112a500a600d80288bc315fc9ae4563879e245a228c47f08a10d6e305875c84cb0d6c1324417800a4b921d4c7390d4509ee3099470849b093413d4287885e0a1a1bfc40722090dce21788a086cb060c1b2436d886623921b4c3cf0ee10c26306935685df0f4ca6242d5884a4cea12cc2590fad098e622841f0bbe36b4616425789c254f211ad46f0f8107de3e085de82834b646cf895c8117268c2d8402f883e471a012c3db175d007600e837f04ae094c11a952905ca437c1fd841513a2265c06388e1011600bc20e80250426031c12a82530e9a1de43c0884921f60d441ab87b705de3fda017c08b11c2094c4c483d7028225da00ec9d106fe17bc2f0836906da00741d982d5132e0f041e18894803b0dcc00e83db083254a43308388803b0dcc0fb825704a615f400e86611f16211c3a9874d018e0b8420889971bca098a00ec25704aa0c2410f808b003a00bc12982e521be031c0c789970e9a1e0442490fb0d5a4f348f943738bde17841b6c9c911c107de12b8253074e2384129840103ee0cd41d4836d11e507de1298257074e0cd444a83bd078624d40fb892c86d30dfc20b836904a6095c1d388e0805710dc1fc4025803a0094017802b2a9615dc501436984a6095c20b83a706da0cd412a91e111060dcc3c283db08220c1c4cb80ed07ae158c46a83688ac70db412a825907a247a4479894d033653ca20bc335067221821ebc4011a790ea6a0d91e10f850e9e20a882886ff258419a892086ef360c6f4436991fe53f44e14367867a474a1aac1bf0a590c3e2679088859714cc9f142358bde241a0fbc411079e339a0c8c40f077610f20a0c8e10aee265c12a801d005e094c0fb814103c2058c69d818f1f3a3e7c20f829311e505060fb899703222384200825504a6050411a88cf061e350c4618d4f0f860b2a187c8cf09c2100400e802f07660f4421e88e7031e224446187c10d5a43ac2a98d96846b342c219819b038a336444883b3083e253a0a0c1f704aa09640a086e90866533c1e883a8828307dc470899701161004467823511860f440a0843d078225420a0c9192a8e233c2bb840104a61f043e187c521ca1dec87487bf143e08ec2db91050b66066c07681590992050211ac99711c207dc467808b04a60b2c3e1823507a21cec47742cba9262eac364840104aa10f41d982ff07820eb43c2819b0b6a23ca0fbc99711c20c3c21888c903ee08d416586c906aa230c210949317550d564f283f314360b3e3bd8807140d0b2e12a825907520ec41d9819b1196230c50d81630a7630720fbc30f119210c44cb88e104aa0964374886d07520ec420b83b303360b2c40781f7046b1f0c3bd83f3116107de2bb840104a610f41eb91e10eea08d40b18a07295207dc154894885971e041f98235866a22520c8c5e10be61b1c4708191005e00740cb8235133a0b3c165889f0b6e209c3bd899f0f86201c46f8877131a163446488fa859f100416788fb061e263420d83550b6e1dec3e188d708790d5616788fb061e263420d840106aa239c21e84f71f12207c2c489a91286267a1aac2cf11f60c3c49c42cf88020954129841f0b1a3e2421e83b3125a0a6c1538327077641c47da8959131a13dc1d34235805e00740cb9121046a0b3a187c25504b20f4440542cf8aee0b2c45b85b71a761dec20f841b100e24344dd8a071192283a11ad121046a25141e082cf0782094c1498ff8859f0954129906d1f76424a11ad1210aee1004109825307660f444dd841b28c20cf41c4954b0f821edc1678d0512d506462f085f30d8e00bc00e81970116238412a8253134a285435b816d1f723ef47e4894d07820a647df870b1f8d022e11a808b06e60d54673408b86e6022c47083670d9208d41e783691146106c11a83cf0766100400e802f0ac6239c0c886ad061d0da61b386c906e6022c4708235079e0ecc00e802f0ac6064418786ad06d246dc445837f12b50d9e1bb837301160d9c470437f804a00bc46881d50a590d9e11a83cf0766100400e802f0ac6064418786ad06d21c1c4738f2b1e5a106488b430f846a0964129837f07b60c3c1b382348ac708d42be8595080200942bf84e10d8a43ac4f6852b02b2450c3e188e911a251844e3455b8d5a22a21bbc3730116238411a86e70dfa0d9e1d9837706ce0cd44a843678766108444588cb11b610441b387c329be43a4885896a86ef230c445841110fd0dce11a83d311c208d41bb835587b610443e8430f8e720c3a16ac41106ed098e19c88588117022c2cc88e1003a00bc12c8253046a) (ReplayFast.packedGroup 6 0x18bc810828d1f0a00dc09591a6851b40f431380d108e60a347ec9055127e13bc98a428d856e000c4da80959f1e049482a903d0c4e0344239800303ea02543af80f704ef2084570906681a303441d98643000643d438840d1800640840688131201103468108261202609dc7a7829301a2000c02d9055051a3f646df850301020e742ec916108ce168428090f285270784180903c851b126c0f58af284ef000c33881f184c2404a068c00301a24084098900905620a647a78671202504c630f862e81a3000c02d82b9055e0a8c7a7900920260a3430f930d030e09d2033d1bd2025000e0018f8f00ce017682d869d20921a4c13b400380ce416c02e8003008b3d3c24f82928007017423980032012019c82d82ab1f62011418180d10eb2417c8a886170ffa0b34893827e81a3019c046c69920b50176001900900ce416c02e8f4f00c61a6482f91091f0a389c243903c80bb014434c929b20bd00e634c905e8007019c82d8fb10c3e000c01f80391f0a3d3c02e90131b561e7c3ef903d08a2412424f924480bb187c02e8e4f00f6210c4c5905f0c7e1a4483140038c3e017472780031e9e023403d898b207a18fc831915308e638747c28843015b1a4482f408d80063d3c033905b202636ac3cf87df207a1144824849f22a5000e30f805d00ce416c7d88125056e02340f781e320423f6400190131b561e7c3af8dcb0f25000e1ce80810512470481e82ed0c46121c001408da07a454c23982b7267a1d5c8cc806324e1019e81e8fb100ce4124984849d1f0a366c8a98f4f2012023482a406780ce3e3c03786111f6204a405688031c9e11cc2508f4f20aa00e406881f12026023c3ac875722a24664237846d0b8a0dac04092290c1a408480482a725e102b603384c90981019e7d8806700fa01dc03f8fd91e9e40f48098039053a0b4a033d055207a04c480480ad1e9e393c3069013053a3ec40f8803900ce121491240ad9c9e1834809805d094202b413d8387207a412423e83d3207a128430890210536486c401906282633ec40989049261212747c2903d20aa02347a78051070d02361688045055204ac0f880691cba0234833875922a23784384902082634154130901305d6179409892a51e9d04c61548131092e29aa2f2cfb1008a11cc2508f4f207a0aa40989317156a418a175c10b271d0b4e6d8905484c3098481e42938d3a412213fc69320c50986130827f1e9e121482a427f84c209fc817828188ee415213fcd9b0bfd09de25d906284c317fc31a80750526096c3028f4f0ca2412413b84a3050240bc6fa930920be0b947c282d304c229ec3c690f1064a09fa140c5ff0c0a3d3c3289049094609dc14985e505020bac810460580761c9482486051f0a04ac0684725807604c40684605807617fc1499309205e182c41d878d0c0a464c3ca905e8bff416c2ff848320a917fe2ff82930e7d1946328869d20b51946149929d1f1e01dc3288f85009620ec099878d26164a3c81746518526486c8318d49205e128496b80410c0a39bc82f42778c6a0a4c09c81371f0a3e3c16880411b9e09dc3cd902f22a2366c3fe905a85030a047d892db20a90a0631a807504961e6c3ec82811276115a2f2c29320aa14c6296836b18a1145e12182410aa61792186c06503d6482478242db892220f2167c01b002e076a146c04f24f5002610d85f500110a2e217940305820c1c142828b061a45fc2988679051a4d4c69a82db27ea145c32882cf15e22bbc1e48af88ca32d245a984210aea2d448ba42cf8afa0b3c6148c331862108429d9174859f15f44f28de518920b3c6234517986a2d546328c6315f60fa616783f2879310842c5949c85b7009c146c42f28060b0418382850d460a2c186917f0a6219e41468bad18522d249cc8c4b2522312c16d8af1085a164c0cd83ab0d921cb4427877b2516500216dc42d0b2615f40b1943f245e3574623428d85b64e64217940305820c1c142828b061a2d34217940305820c1c8bf8531050a1a8c33c828d083e0e0c94893bf250a214ca4987790f821e24495892f0e9a50044658de9016a052401f81e5079201ac7db428d8afa107c217940305820c1c14286a322fe14c461a91211a76317c57d8d9118c60a349b48c64851b16442be841f085e500c1608307050a1a8c145828d00120fe41fd82cd05da1f441f4939b04710fa62c8857d083e46dc91782210ef21dec3c087c3100e212421e8d411f160d4428b865085b710bca0182c1060e0a14145830d22fe14c459682c1175210bca018307050a1a8c8bf867927322ee421089e529262b6c3958d910b1e2ed2146c42f28060b0418382850d460a2c2fa821b07f20b6c06e80d7061a45fc2988679051a2ec40e683ef075609243648587169a4784427872518b90a36622841f185a2d342be91211a76315c57a8175036e082a145c3e305160f8c217871913f6031c146917f05820c1c1f48661000a0e9ca0185310fa61ed45a246a3885e0f741a383490bea27ea298c4110a611a8607684c9265d098e1318af50d4630ec1e886a118ba15d42c687d70d5a202c402883f0ee9202e62e85a91096313c5d547d7a60a20fc6c3946f183d1e4637792768d471a8462e938b27be3162350c26315ea15d42c6832f0672304c53686a3187610cc1e886e90fa216d40cd83ab07ba0fb41a487910b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe2c5806480d310ac1874067885615d41874065899e4032031c4111fc90186872884b28964e346bf40438d76010a02ecf91023e3e1a02ac50508be1442027c4e10b3a43ca024c5ed0e163d4414e9014808f100c254404598922eb41138c368087160c31290ea807b099c4994037829201ac39e401f80d602d43a24003800640bc00f905b006e123c82a40399022091201bc01f000600dc2558044806f007c82d80370c4e40f201bc03d000640bc00f905b0bfa00e401b8003205e007c82d85fd103a44cc22a84ef1036466401e9055207a06cc6e9918f20ce3ec47ec81ff0496052c3cb90088073000c817801f20b6010c7c28049007100f600f905b007a417c13f801f20b6393c72882b7053e0aac15a8f4f20264024810804f05be0a3a022c0451e9e011c00f82b720b5011e81e8003205e01147a7801f2a42416a022d055008a007c82d903d0c4e000c81785310a2649f47d84045803e416c02282ab201101160229013003e416c001804f056a408482a80b1251a19c41b5850f05ae14b46934045803e416c14f903d008a4a747c74045803e017201ec08d003f007c809813120aa00f47a7903d267e094c022801f2026000c81780551f624c0c98d804720ce1454296860709e6115c03c814b06de1f642fa913300c901560308045000640bc02a902120ce181c896851500c5015601e8f4f207a011400f9013000640bc058805480cb26e47c24063803e404c81e8045000640bc0238fb100c201563199066808f408400f9013007a3d3c81e8635267e09ec2088045000640bc728931b20ce13cc49f8fd9019636e494a8ab2808b000c817905508ee40f201ec045008e40f400f9013000640bc01e80550fc21d8413b4055803e019a023c00301ee40ba00fc0472012018c7a78003205e007c7d882a9207a11ec03485070902030c8104047808e018c7a78e4f025604947c28f8f00aa01fc2f7404780ca018c7a78003205e007c7d88047207a11ec034808f0eb244cc592809480cb018c7a7801f1f6207bc0f1902124523f62031c003205e007c7d880470c76393c20b900900c63e140328f8f010a3e3c7c29049000640bc1688dbb0eca1f3c6eb848920a90216251917b20be40f4001902f050237fa032c63b156a418c34a9049094645ec0564063800640bc72784172012182c03d91670c764d3c2178383003e3ec4025808500c62ad417d81330e6a4ae4053903d08e606dc82a8fd900e60192042c4a32365018e7c7904900c640f47ec806b000640bc72784172012182c31d934f0706007c7d8847520aa01961b5876e80c7000c8178e4f082e402400f8fb12452408481e847520aa0a9c96d401f8c7609540018e4f1ca2007c28a80d100c63d3c03d934f009a41548b3842f06d6052c0ff836f1b720e8c01984bd21da0b1c2ae85530abe0fe4062822510be3e548c2406381a24124001902f1c9e021401e848d00c63f64032809120124c0c17a931b204201fc83381e91326181c04784530eb102460318fd901a241240488045808a4082048c003205e123401e81eb0129018e06890490c760954001902f1c9e052c9148081221a408417a82ed0566402482a81f500c63e3c4da8d391f09018e001902f091a00f403181270122024c7c2875700a61d9c930803281a3007c001902f01a23d3c82a903d06d601a4914902105660b6c04a41eb8bf20ab43c740d1803e128c82a851306d5030e3849066803f007c022c70b20d5007e0618f8f008a007c7a790210566034481e40f789224152068c63b22f6417c001902f08f600f418187590eae45448cc8f79247e402499590628187011400f8f4f204218ec001902f1c9e01fc55a82f520c60acc804917b207a417c23d80690c5a3de48cd8470808b011481e4095a0ce0186382906a808b007c7a7806908e64084001902f20aa11b43ec87e122661d846e1868120ce4c6c804401f84aa01ec026916705da007c289814b06de11cc019811d01fa40f40598f8f00de4934236401f80f6459c31d934f085e393c20b90091fb24bb41d5801f08e640f40398003205e11b431087d8803f013412a807b0c764d3c1a3803322ce393c20b900920aa000c81792b901fa1a8c81e84770a5a3144675825d1929000e0018f4f003e366c82d4037a3de40f200fc0d1008a000e81e8003012a416c030900926064084727805b01ee3f642f990130542052c82a81f504a6394424281eb1f1e01f44da801f1f0a030c01b932d234a1d5c28a90f124560e0c0ef823f0a0a4c520f5c0612012025482d8e4f0006016c07b8fd90be6404c82a84852606408415081f510020494998879e81ef000c04a905b20aa01848049303204207d4042819b041e14b41b582b315ed01860f88003012a416c82a805b207a03dc833826120421844232847324523f641b582a903d601a492b806084c3182401d868106ae0ab498f4095800603442398261202640f431380f720ce415404a900905620c0440681f503d6206c8108fd9233202041ce8f0f22c1098604a813184c2402204ac0950262000a13bce3920a90256068847320420ae400180951f0a0a348098629072e184c804875f263609da146c0d108e640f40348e27051a402204ac0d108e602548109013072e00e6804884300710256810869320c60ae455a8094851b0adc81e862704aa034423980030c3e) (ReplayFast.packedGroup 6 0x10f4a95812f10e60eec43143738a06162c0068577088e11149fd88070b661324109884f135e109c1b985e513bd17f6281858b001a15dc223844527f6201c2d984c90bf21e0442785a5162a04245d784190e5619e426184b704a6027c09e80c701ba54acaa889628bf3003428185770426111c222858b0aa111063be87eb088117d637586e10129114e281800d0a82114a2f9c4e1298117be3568c0c8bc710040d58591182114060df8d0a87e3105406f82308123062c2f182ab061d0036048800d14090eae373852c801b003447142998756150414c43ab917214ec5084387aac216ca115d3e71cc907de4ed8541115500361c3822b001a07da14cc533117907de0fb88b30a8227e20fbc1f70756231445585a708720a6420a832f11350eae2a2853b0756169c21c8299082a0fc44ef832f12dd0fc62d386e725250eae4f980bf143907de6d68575088e11141d5891b118a278c4d582150b1a107c3f181f6875736b41af8575088e11141f882150b1a1f8c17a87c10f0a0eac45588bd0b6a39fc28e88a50dd2000a1f8c8930a76244a1d5c53b13be26841e1951686bf1b9c2e741b1880615d41af894a802716342ba841f1e6100361c3822b14160eac4fc853313fe274c29985750ba617344a186e700061b5c41b925b001a1634484400d880607844848013001a111c2228215083e1f8c1f887c103620e2c21e43ab93a608b41fd81810aea111c22283ab042a163420f83f10fc6066c3e094a1041511462c489fe875713bc19c8500845715d41c3858b045627fc29983ab06ee1144280c9f9121221ec012c02504590eae29d88b286ef111c222821526b20dda1b4c58b0e4615d41b480910e76394a1bbc42d0a0108ae115858b0aea111c2228377045a481c1ed83fb0d5a4fc438e883f0fc608544844377845627e41bb81bf27e210641d544438d6e25ca1d5c58b088e110c222852d0d921ca44278e3317fd0dde1bb91010aa61554484858b0e4615d42238445042a10b43d4884f0f0a1ca4364852b03360eaa1f1c2a704210dde2c5857507c6201441f85b31b8e13241bb88fc86d310841b445c582fe0d0c9dc828f03860264104422b8b1615d41c38447088a22cc2a28541045617bc4878215085a1f8c40285c48bdf15049fc89bd084e162c2ba85c507c620122e2c58b0aea111c22285b3099217143d4884f0bcb1ca439586c90cf254422e2c4431c650f8e2238443088a38cc3f1422b8b1615d422384450456085421687a9109e0f8a115c22b084e24249fc80bf136513fe19e8d368457162c11587c110960f8e2bd8728845736b42e280bf132a177c4e540bf8b4236b42708583042e179487590d90a1608ac36083db07c6116c27f8245017e03da2f2c5a109c2062c2f18e4501ee0c3a2f1c5a109c2160c10b824321da26c407b83eb24d1171647e85df120513ee20a937088831104223857309f515ee36485ce8abf106c045455ba76a0452289c51312261e0c40390e907320c844b78f93130d05de27481c902ee4aea289c58d0a25153e0db81c1051d145e28b8531820203ec0194513842a111422385752269090621a810d04810b7628884310b06090487681c70abe0a3c16e85068a2304049f745078196492a281c09114090e561e792fa84f309e41ca40918122274a186c49b061911be874877b2802156c87d436d8b2a484a048c46f276e13541c0855701220db2280c3f1097b14746bf4481800215ba238c439036511be19c887a88cf1f1c46542a3882a436c06c90d901c20a8a22bc19b16290e8e0b8825486e7111c222858f26b235e21b6c90906da107c10a83a306e6282a1d1c3230e720e8a22ac2ab21b1114e22084470af60594494941688a30ce44e9444f86820f3470744178aaa54f21f8c215088e11142a8878b04710ede51f80ed047637ec3c486c910a650cc26895108757512c11c841f13c50e8e89b8984872f1b9c8fd4387888640d21bbc215088e11142c98a3f17fe03b43c28de886e7164c1b4436f814a08321b6c57d11c50da622384450f724df442986910e550c3e2d09374823f0d041e7942d023e4bea124c10d04910c0e18190b708f64302181c493090e42b217dd0e510960dda17ac445088e1ea2175c40f0ed101b62a08dc700da211c2a787bf10ed0b7e80c838b1fa10b761478cfd01890b6e02c947485a7105411742d18af20edc9d6428387ca446203ac075050646f215cc2b905a22b540b68b2285a3058c0b38b9285732de4586816519d10ade32b9450856b18e413892c8808704cc9d0401d803a010a156c01d142d002600e8008855700744da42a7803a2702152c01d05b90a8e00e89dc854300742f14299803a284a149c01d11190a3e00e8864851b00744ba4287803a24c2140c01d122909fe00e890a84ef00744824261803a1aea0e6c01d0399095600e890084a7007447c424b803a0db211fc01d11b907fe00e88ba83e300741b941ef803a216a0f5c01d109907a600e844e83c700743ff41b3803a1fca0c2c01d0f99045600e8114821b00740864131803a0da2095c01d0de5049e00e875a824b0074143411f803a1b7207bc01d0cb9034600e81848197007431240c3803a17d2058c01d0dd902b600e84bc812b00741f84033803a00ca048c59b118d023e2a98244803b2504195801c811b132c8064085915e497c83982a5211d)) (q (ReplayFast.packedGroup 6 0x1ccc36f874b1b5a2ca42c685cf0d921bbc67784411a051d2e36e87330dbe34543aa858d042e2ca43a5880521ca21748c18ccd0262340a3aac41f0b1a2ca43a5880f0f8e177c677474b90ee34aa36fc3390dbd1cd620a855509d20b4c86c80e1032904a62ba81290a2a15d439a46df8dba4f7c39986dd2a4e1b7c4028745a1ca212ca258d7f0d924bca39fd5270dbe1cf639688068e671ccc39e85750d2610541168cef1a561adc4b9946d1a051cf668a873386721cca094c1291bd21e143c490e910a652ec34793be8e6b16343b985b329f62014403880f01e243a43e38011909635fc87285b5129652eca8b869f0c02512400847338dba1a4c20a822d1a1e337c2ce8dc7107e365c2b291ec8e5b43a4392cd0f1b8e337a36ec3390dba2fac04886f3899e0ce4376c5a90e76415caab85a90aea1cec45f8247160632ec2a090568dc30f5481146df8b1616c4687854116351b7632e86d786722faa351c033255a1c0435146bb837200ca349d3b50d251ae615384aa8d4700cc15393c88d2705fc1a193b901b200cc0e189ee812310542c182d3012243622adc0f707ea14020bbc1770ab51a06541831b14c919c61da8a668cbb18a49f883e527e606fc087825507462112328c58d0eaa2172321c38b044d18fe0118017032907460bc81d1019518e607080328c6b0f3c97644678afa2d2c6bf424188060bfca0d410d900e203c17f8466807310d416084150c5200e4120810d04a650448764039836a05c401c4633880e088a228c2a508a118be2c08629082a02c486c80210745140e21085028c531054a6c4391849a0e42313d11d1b8d189606c855504aa094c0ab45d78f4a175a310c5d30bad187e3bd90e0823f104410c8341037a10c49fa9243050e047a309c2a51d5918363348c9a8c171ae441585d48c131c648b2444782ae00ca151c41f088d00de2c082a2800f001c01b401f800e007a303c007106118160038e6c849b001c1264015800e0052008c007002117fe00387e48baf001c2eb45f9800e48d22eac0070fcd174e003874a8a27144c68845d182ca48ba2e6d3190e8643fa156c415055917261de92be8aa30f1c1e18c308a270ce455e4503883a3352280c4b7281d114637c8eac825f1144123812e88a333241928abc880b10ac202412f9a5a2af419c812e888b0ef476b412f957a04bc22284510b1a15d458f84cf0b66201487291831d3e33da229c58d00c911465f78ae70d1245dc89b8e9f17c61c0437f83bd203e1a4c80d444788362f8a222cabd06722af409784452a8e15d468e8b1f085a1cec72a8e57099e01947cb85b322e6131464580ed100a201c364867921ca1dec874944b266a066c67b8c4722361eec043828519c23d441f98dc7014e2e346c68d16888b0ce45f7412f957a2fe419c87d5197904864568121025e53ea1a4c3411af90b6688a82e10f3a0d2416c408fa76a44049dc817f0aaa0364129808f07ca055c12a41e98b4607a2220d4b9230507a639986df03d10dde1e9920e86d329d442341db8102076a17ac2eb05331a443b941f78ef6001c207857d2802088c0a4803f25ed07461fa93ba83331eac28740278afa1de441f84491f15004e1ed9284801b0a3ca6b400786d2282c00989f9001a114c45980071286009a006c00d000e009c373840f00260d54281800d115607dca0a81650881004e0cc8013000e140c0e88ead0dce1ba417a83770b12277a0e8c299000e342c0e881990026274c1bbc8df136d0a66281868905ea162414c89de85eb00340cc85030aee084c2238445226a14ec4ff41998332009a14cc323130d009e003800d0a0615dc1098447088a27fc4e985890fc620142d98323099e2614013887a8333001c28088b28027004c459800d0a061f143df8a0713fe17342e98503001a1f143df8a0706d217240cc84ef0f861dec2bb8de521d243ec35c8825105a1b5c37380028333004c3e1877b001a103c0cc89db282a22aa0ccc503001a15dc00980070f8a1efc0cc87c30ef61d3406390e9081e1c7c33086e71d5a0a6445c8de5221626644b68fdd054a09a417242998026114c45941998a06003414c8d411422277c22988bc8027004c3e190e90ef61f040038439001a140c2bb8213088e111487d94010fc616249f880070a0628444ef84f729c2144c44240138f82001c00685030aee084c22384450a0211443f140079212140c2c6800d0aee084c22384450026103c2a887b905ea1e04423880721f61c7c0cc800713b50dce30882a480270034207800d0a0615dc2c68445088e084c3dc884709de3e2c4e98007801a084c22284470a0615dc2c687b9108e43ec17a88070aa21e0411182210f8e1e2c2ea85d3000e17342e485d1083e004c2fc843c86d3140c2c5800d0aee111c22293fb100e16cc2648213226a213c1b9837706d222ac0fb8a0713be1384a0389af0bfb109c2f245f986b21124007437386e60dde1b485030b1600342bb8447088a4fec40385b30992084c89a8785109e240c9df83771bd2512c6bf867913be03b40cd86c904550da61b4850286e70dcca728373086206f44e985030b1600342bb8447088a4fec40385b304261ee442385f90f021f0c427840108422eac21e85b72a561b241d9812f25f621bc1ac894a86e717f4281858b001a15dc223844527f6201c2d985f90f021f0c1b984010842) (ReplayFast.packedGroup 6 0x492425f80ed046e2fca094c0910b52064c0a9812902b509968999151164a09948189315201504a604885a9025209ac0a981930b3a145437784e70572000c1c1847317be415c81f8631233a1f643ee91330fd20e748514129812216a413581530e7640fc0c98fb320ae11cc28a843f1fb605240f3807308da1f748ff81af165204a439f443f812216a42c2826b02a61cec81f8e551cae167427384730a2a017421f920503aa13a4293856f096a17d412485f720ba11ac1ea9147014e414202ecc2b00fa01e402e443f82a61bca1cec5c70d3e374c83494cd206109ae0a98091032616a4135815b82b60ae639d8fb284d7054c2d4873b20ae0ce458c41538122054c15c84730dea000c2ce92fd0d0619f49fc948507061c8c0c985150a5a139c36c8249054a20d43ef843f02b609ac0ad951329a20e740a3443f9f56467c7d2426b8a5a4fe4301826b221a465c21f46038a5a074c9fc859d0b520e74388861b014e1cca1cec39d256a1d6414b843f887e1a5c3a4816d1595054e15c84730122064c2d4859d059a1b9c9e7852d23f6492427381530db620cc9eb81d50cfa0a940408079049217dc39986b9262a056c7ce82971f4a180c79946dba8563ab408a84bb0cfa0a9422e824909491ae6373852d23f6054c41986a183aa30ac03c8f2e857302440c982b914663ea40adc15b149228dc0b18a94857302442d486e7279e064cab084d91f4e0ae435090410a7e151457287d5160d1a864198ead227604b48208671a2de11dc81345f98d7654f222ac4ad094e18448ae402b8e2e0b040154443882a00cc31c844286e74c8c25383730959110e0be82308757110c52a40f781ee19c453240f787820eec5474091812203dc3738e0b255a0e5c31c876486bf1d7427f40f781220d7c07b83aa85a71364ab090ca81ef03dc048859f0dce11540a585f9072e139c924855505a61cd41558639098e01e4040867d054a0924134829714d917e607b852e89ff16a427f4455a98e1152297c5a9146613fe26c9561208103de048835f01ed115620a90d881ef024437380f70a5911062c694f881ef024437380f71c16070c31c876523f503de04886e70b3e16a41d580f70882136420a8527045213a4944807d0c7111062d486e70b3e149c3b282ab09b24a2207bc6e7082a47ec2aa84e901ee0b4c39a863900f2020422a859f09ce1b9c92493cf27ae19f4152824904d20a5c297843f0a822bb43ea8ada887f30843ea8bb281ef1b9c2cf80f687570eac04840f781ee0ec63b2852682ef3bec29484d909d21ae205fcab5076102462208ac102ee02fc2208575087e024427f8d8d0ece160c27085f927be295c2a28a248bf3100c210858b1ad6273404588070d920ecc87493050d5a1424958871089ff15d428a84ff28da110c3ae85f88cbb10844029237101d17e620184210b1635ac04586dd0ebd13fe210858b146635ac4e69175100a201c31590e908061a8408c930509fe0bec04583830c9e180434f83b30db651bc41788690bf1024604893f9088215d40bb843f017e1974350c4030842162c5198d6b01161d7c40787c70d411d7e5508a01151d1a8646f83b5145905de2208ac1017e4ccc2208575087e05dca368a330d411b76a24880482ef11042ba80bf266610fc0bb86dd0ebb2aec29f8ab08dbb0f4c2d48d6b139a201c36490e90ebe4c12350cd6b100e43a4349c42122ea1a44a5d443f88822aa20bbca331ad6203c3e3842108061e3205fc415017e08b405f84410aea05dc5578ac5087e550452f841f0d262a646e386b7107e211c4b990e50f7e2a9411d85b3038a1a82349c693017d10fe01c8a8d063629ca0bbc0bf088205dc21f946d0aea2aa436e878f0887296c529844314a11b7636486818b161d745d544ff94b6371c528443f817e10fc27f817f06ee0f4c2ba86c90bea2eac162884f21d20d0c0bf8415129652ec3568661237e0b9c06c86bb054e083221fc0bf0aea110452a843f0d9213fe95694c70db910fe2c58dfb1afe03b4429843f147d05de32e80bf888205dc99984ff155e28e454c8403078602fcaa08a5f083e30440cd819f24a22a9227fc17708821a042e7858b26661384377859d27be29545298a5108420ed427f4681817e05de22085750f06547c2ad81772a361a04364878fa5e61df6210858b080616a4a258c110f0a0ecc874894b0ebf1ab461746818b161d746bf455b94721504562417782ee1df40bb84410f06547c210858b080615d420a85a90d921ca4427885521d21f1ca5d894b087a1984356873b07661c543af94770d0105de22087832a3e05dc69a855b0842162c20186c90e5221543e3878d887a53bc51783bb144d1e2e2c5875d90a61efc2d9875d109d1e0e2d487ca8d030f04340455b8a5a03dc20a855b298e08c23bec73523f51d9e3b38e028dbb10540bf83430db91dbe2aa92ea8ecf4e1490347658aaa0b4a1d8c34107611d7e5398a6514d2289c3adc4210bbd1d66a3a87ab09550a5604282950e0614b23abc6f90e020dea1b1c00506c5156e0c4855a81ef036407b455b839e07242ad4755822a1926274953c84931924325809482cf10d4124406d82ce01b22f3c6ff0a590c0e18185e681ef038407b44cd899a34223a5c55701891cce92484ab292d1b7e0e285ae875f0ff41d746bb83861aea36ec2310c73036431c44418dba))) (q (q (ReplayFast.packedGroup 6 0x133c37683d30686547402488ed00e6046ca78810f050e0f8a039c035099e00bc1a183d3037e23b41b281e3022a1064a788679098a3452024c04901663422022c03d006a00bc373812920ae0114039951e808b00f4048802f02521b9c022807387a601ca01ec03d17bd0446a2581ae807b4f3c01e40f9909e3dec42940b38a7e343a049c877226235ea01ec035155216a401e873a80df129402884ac807b00d42678575007a250c5f5858d0b662014872885d197100f601e802f012201163738fdd03aa0e5c27486e70a5a3f7411b86db0d4100f62ba86e7006a133c01785a9007a250c0a9852d03362fac1138cf2807b1b9c2cf803509fe4a4c58c4035807a01149ea802f1cae39543dd82c105da024419c8575082214542d4812908e61674123903f02ee1f643ed91510ed601bc01a809309c24dd48fd926303361b242ab815b09924c8c9438c4302220c144914093858200d42ce8e5708220d3c2c280b304d219b432c8093056d02ce166900b05c20d6c7689030806b0d3c166803504ce4d6c8058f510552097a037c41105c60b9c8d6826701c63e44059806f01f1024e0498184808b2f7c9e7803d805e00f41e98339008a04a4811946d00e64f1480a829b0646298a039d03f08e6408c82b80030e264ab48b39075202901162d4804500e5056ea9a815b14bd01ce2d4802f007a054c19c8073181e0d7a0a9c44f0e7501ce017803d07a6044c9568fdd067216a42ce852d033606fc39d8575054a47c4264815b063900f619c802f04d600f427784e10d8a415c28a812908e647ec042953d207e0a440bb90150fba1f7c89f882104ca152201ec26b20ae0ce42ba803d0d921b9c0a9403d867209ac82b8a33007a546c296807303361df42ad426b84d61b9c5ef426b8b9e0ce429785a90e7601ce0178fdd00e607561a083cf248208fa039d1fb09d214b40cd9249007a00bc7ee83390aea50ac0ea93d7137e01e4040867d099209240ad85ed149900f6017803d00e6415c37386c927f20ce42ba8515025211cc81f81770fba1f7c89f882102a613bc18786c50a920a4480a8265847a53bc1e5423da0d2415c82e829f1019054e340855a80e716a4022803d81220ce4017807304ca415c9fc91fb09c2263c2ad858b1eda168410c8fdd0aea10442969249039e1e2c2f2872b099219e40a993ff0b66131c2a08249100e08f40878a23248600f48f0426580e64fe40178fdd0b5208dc39d4073867204a42d085a900e614ba120c42108362f9a11bc6e7106610e49e7852d0bd24fc436d41218aee04820e4d3df1a2906be1138cfa8327201c40787c7048104b6028929a810b40fc239838323f654f41d083a52046405414d9222805f00bc27084ef01221454042812908e647eca9e86ef025a415c81f81770fba44fc2a481e1240a051c33b8fb282ef11b48de919d00de40543168f91241a41920a3c7dd227e15240f986e0825b13848fd86ef2a7a11cc02784ef0a2a23b40e481cf20ae091c81f9145202a46f43ee913f0a921b840f981f51f66517c7a841298b52051a042c5a90b3a00bc039c4e11bd61cea024c5a905a500be048812d009204a4166851500e60214017812928da15d41d5858d03362aa407b841f08063042042c129025a51b42ce8049005e16a493981bf11da14b4042856509d2132425f8aa9021e0a9c25680f70795051eab09420809304a40178575009204b4a36859d09ce16a439d83ab0dce14b4924819b02b6132499183730cfa0a941018249028e12920adc58d0b66089c40289e91535012609481bf0b5201220a9cac5117e2a2a079c0f302a611e44784153a06e124c7a340f3a04a40ac2438f448127086ca18407580a2016c104402f825251b4017812d02520244166851500ea01cea9e852d09d211cc0f09057207e3f6c039846d0fb21f7489f8549012641a437e820f0416028c0cb409384ca13cc7d9903100b6065a042c085258a4fca042c2332a7a14b423981e10a2a3beca78856d0eaa043c01a80a3010a1c0c37d83cb093a083402c829501e6024c95e909b213e41cc99c9096812742f48629085267242b2042cf37006a07842ce851502ee4c5402d808501e6054c23687dd0fc247fc3b081af0126052479a41539f8242141c68f6681e73fcc7f78feb234a3cf203ac12d0b3a00bc09480910b52395472b80750a4a45f40dc859d09ce12d425b85f504920a9c35d845d095501d6094812d005e02440df903f20ae070c0dc859d09ce11cca8e81e10a2a47ec0018631233a1f743f0913f0f421524267903f000618c40cd8473209601d407994f1030a028c0a9864b093a1b1c27a82010e1d054e38694cd095503ce17681ef0d0e192c8e0871320ba405410182f91ea101d61449015063a089c11b80f300e900be094946d099e16a401780498a5a0116373873a805f16a40a985a90e7604a4096859d09ce02440df81c3033654743738289005e011439b924707b60f9ca8991cb26fe461a022c5a90cfa0a9412487110c2a18741729197018e011418e8321115a2d0a017c1c30b5202440df86e70512066c2ce84e72a3a0ecc101870b009212ac0229315005e0a948ae9513248d00be22e8617239e0fec18e858d005e30420a9d3cf0e7504b62d484d92ac2412c2d4812901221cec373852d0b52250c26c95612082054c09686712065054e0cd951d0b3a) (ReplayFast.packedGroup 6 0x16dc46583bd03e631f4224811889530ef466d439585823cfa187c0110b160c3c21084031ad60e5459c84a917010e5669d844f17ae2f8420894a511bd0c3e5c48beb05a61e143bd911f1bca104466f40098012108469d8807101e0e543e3830f17ad002621782c117122faca4d93470ef20a146f280090262337a2adc3ff08022d822a4d4610a6f0cbc63e43bfa1d20e620fec4cf27d1021e04383bf03f914be26481c88a571fc41cc432994b22ef41948bb08a4b2ef48c18c7c8a03291c6f28a9289ff2ce46f28bd688bb117425744f58136050a1d3c10b147d062e21791b882f3105406f91150cda105416080df0121040e16083a681fb062c0bc80fd020600ca16cc42f042e105416080df05b245fa279c4150582037c6c683a726f6445225ac80f0f8e201c18788cb077a2f4a24ec3cf0525113e200849d089e506c3bc81ed13d10c162c68805100e203c872877b0f8e460c25a85b5060a545c1e38b46896b0b0467d8b7f293612961ed911e893b16dc200844f03e6506a1cac42f100a201c40790e522961dec3e3849d083e16d42ef819b060a0e545be449d8ef62e3c6f2911f08223392239c32f16b111b619a8b40856f042c15b437184261dfc9ee4279877e09e21b4c4cf06d20e62198cca91bca2dba0f2c4d3265d020e04180c2803b085c2c1825706e2078c0e784b7003905de2a2952282a3132c5f9414783ca1aaa053c3bd00df0f1c61d4011814e004418e85a9066201bc39d8e571caa029c23684030b3a0044264851508e640fc82b82a509ce16ac2a0849304ae1384027819b00fa149c377843b02ee05448a187d91f6644cc90c814703e640c41ce8459126e2e92249c323198d01be0538011063a0044264806e86630044198883309920a92236c0a707eb0c8c582405d87ea0172235c4250bc5003600d800c874705f41d1444f8aee1dc221fc5951a610fee1e1881286e3085c8ed436386e20d8a1f1c53314190eae29b886a8483107c12043a5805e144a021c07700850a8621782a087431004473439d883e30421c6c40f1f11064620d819086cb15fc4bf42af855e1eca149c41105250d7e2658d2486b70c8c6664331814e04240178a60863b132c1918cc285f3107420d8cae85731074210841f17a10a7e0178a7c84cb15d4132422b8aee100404541c9909e1e146bf93bf289637a43648679033603b411540a78022029c07cc4cb1a11029e00884c9163603e403785a90e76415c2a08beb0392343a037c59d09ce1b9c1cb852d249226fc274932306e601f433e824900de00cc07f80a681f3004414f80f88513337c0368d0e81f3168426784c91552042407c84c1097e18f492440118512145415c82f9063a15d4198801106b6163420f85b3101e1f1c2ef835f195215d4a9a87730c5616342d9880521ca460c40390e90a2a4ccc4c18cc729764c1432786b30d3e18149af435f8aea16342d9880f0f8e545c1e38c2686b715d45e884210b16100c2d9880f0f8e10f41e38ba680232c2456e84210b161dcca7d85b3100a201c40790e521d21f1c11c806b00210cc62ba8b051792163420f85b3100a201c40790e50ef61f1c11c83052a2e0f1c5a1431d85f232e2187c4110552232a17cc32305f100f6377803c860b10042db81e528350be615c828905f2549c0e48bea85f322fc68a82b985720be42c6841f060a15d42d98805101e43943e3823903362c146a685df195e158c654430586460ae217cc2b905120b861918bc8857332e42ba828905722fac214858d0b66201440390e521d208e40cd85631a161c9215cc575057216342d9880521ca0b4e58d918319e500563b6801485730a245f542b789a6130214ec33915110a26144829d021234d415b857529c22c146668caf0b16205c46f42b786460a7665c829d29c215d4159429d853a2aa2159c8bf1a290aa61d9823c854b03e437589be853f5384144418988260624114429d805e0ce4192833118d10a6e1988c86852b43b41f3874b13610a467ee86c301290a26017831284d71c0429642658806022a00ec04f0039097e380852a847b43a411e40c5818a425414e8f58818b0acc062423da6f2187a11bc67b11b1078e38d943a81f3401c07c41dda2a6365417140f98b3a1304943928901f103c607880ef0ba5054603e815083ab13840ee81d501510776028804d0a15075603c937483a7074c38a407387f201cc353852a83a712940ad84ac835f1bac138864c82b70144aa1415383ba3ccc7a181f31e9105362ec907a82531e14872877b21d220147a9411b928e414c27c90288223086c0a6410f897215ba07cd4050d15031614d8f568167477403e852c81230b9c30c82e0810b0a140e987f880e7159ca5183f880bb00cc31c80c4808b0b0c280403d8bea1a9c92140358936123c7ad402f806a2aa401e804509c200d42ba84cf005e2fac094858d0b660214a9e880503364394113885d022244dc656402f8b42133c048803d005e01142708515048e4fe4094904b08e654f4293903f00ba475c0bb90150fba1f7c89f882120ae11cc27786c50a9208f425183cb03ea3d42022c045006a2aa2022c02f008a00f404882471cae39543dd93d5006a4f6ca8e84cf0b6620148728beb0222066c29686c922e63452024c40f01f1011601a8aa9006a01140248d1517d63b7c65c4049805e024401a803d008a)) (q (ReplayFast.packedGroup 6 0x344466f83ab1a1d00a600480fb017e00a403680850a2615d4183880721d2032c03194bb0cd20fba065c0bf005201b42ba800901f602142898307100e43a4031812a810b487c2888833038e0a3c0c485308103133c544406d805202fc07d800900da02042ba8307100e203c87487c70e4a02142d387990646049a040c0cb0136201c40790e90f8e0204042c08501c315d4a5d4085810a19840708339187103862d38217082a00ac88a834701c1021604281b1864632a2042c5df083a0a72040c09b100e43a4156812a80db144c67680cb00da34a2014c085068202fc20980fb00121ba42b18875079e02040eb91e7005250b435e823e813715d418340858aea002407d80bf01360c1c40390e9073202145eb8beb177a0eac19183bf17ee13cc5e44085860e201487280fb1d3e021204dc5131a222fe467685750806107c1fd858d07860e743e8832f0bbe08ec694808b19361f1407685830a8a079c37480df082a36343df8d21036208c42d986ad0992421c4bc81d1047e092404d85f0817f02fc1828b88817f15d400480fb04d20c1c13c8331100e43a405f812b100e43a488583ef866a304a095c399190d02fe1a080bf082204aa198c575001203ec1348307100e1dec6f28cdf06463a7c19842798aea002407d8269060e201c3bd8de521d2201487282791f1619a41368411177a54fc6434085aa7e021465c427999be54fc27f42698aea34445cb814717f209e46768063065e326a031c3cf068208641348063058a490435e824a84f3344469d841d1d3e332207dc0fb1a2a0cd462e400f84f21b3c36a800e877f19bc1cdc33914b1049e66383ab195103ee2ba839b00120efc29d8307100a201c42590e91af203ec1f78307100a212c29d880721d2233410c83990d26321c65c8131024d03ee004839b077e0c1c402884b1af2201c874853b01f60fbe3498cf281f743a43bd8219119a0e643498b8901f632e464383410f761044002812a877f3444191824719910e6e2ba83630a76024c183880721d21a4c5f543638012344419a8c5885bb2fe40a38d10839b162c3bc877b0f02212c4038849277e51ac2d94127855a1c9207dc56f1711032e28882dd01f6049c28380cb07ba036c14781cd09c9097612e8f7e82cf1e24429943881c3038406c81cd02cd0c1e2c48a2083b70cbc5dd40ad882a037c05641078872086438b82c1220e041c3dd83ef03b60c1a134c21900c60f3c05f906e815b487c41982cf015a08a2095d0e90ef64c3a05fc71708222acc161843306820864921826904ce04ac0e68ead017e0fba1a4c2c703150ca66138315182d0b566428315196d0b4e29d808a820710d40814195878e0ef461e411182220652156c431055909b61e7834883c7068c04341778012144a081c10728262c02053c10509e9024e2168b1c810b10a458e40098012013e58d833515e9004609883f70939002600893cf0126029c1368085005e100c0048575009e162c16a404f82ee150400ec339157500260048093014e021401781030bb6085c2c1933302f2173c02781e3003a0f2c2fa8261000a3a34000426d8842106c681417781160ef41df40a7802216a439d8da7010a00bc04990570a820ca419a826318ad021600893cf0012024c00885b9014e0214081c103080609b42c58177077a14da0bbc43d0f821f0c87290e907321492042c56d010a0b4c37785b90206173c2ba8177078e0f0c61641778b164afc0458679056e05da136c10317fa340c0e5c58d088905e61e184a88207108420f8bfc810b1bbc217821708260f3c15083411fba18d404291ab012a072c0f8942d04da00cc1bc82c706c5029e00880090b72029c7aa867f02f1029e008800901260b0406f841505ce19842d4873b014e0b0406f841505ce05e432b8103000a085c21786ef0f760fe489184f30d4a0e6c38740a78512029c72043bf953e0cb463e42d595820cb464f42d387fe0ff463a42898836107c5f04093812600bc6438aa9002201949e7858b1a29024e00883bf002200242c6809319e60b4c3c390e50f5e201443b8d0f2666337c2bd82d4812716341448c87073240349e790e901250a2610b813109e60a221dfc5b917d5073e2ba955919e500260e78009077e291c017844f865a2d821dfc009039e00440a38247005e29641cac32d1779073e004802f00222aa46438b890aee4f743bd824717d616349f493cf012713240e48d14801300440498009086a041c69a9429039e113c5c083bd072a156c5b08549077e1f0a227c0110012024c22784b5279e15b61978c9e896b10d40839429039e34d41ca444f812600240088435020e50a40e78d35072a162c20085770ada16cc2c58401065e1a542e48c7c8013024c0088009089e4f3c5cd444f828e4f3c5fe4147880215dc2c6841f089e16c4045814727c500260048093060b0cd45a64009812610042bb801100120c142b68d6b089e0c3e1978bbc860b00440498009084215dc69d8723061e0c1425a40098b521c8c39d8e551cae10842bb8d3b0dde00242ed90610b960f3c81183c7065e304a004c4210aee34ec39187bb00122f5c2278d6a81272e240088093086a041c69a9429039e1614679858b084e0e54643910b201a20fc2d0c4c910961792049cb8900222fac2c680931a1e4f7c2c2d3cf1a2915be6f28cde8adb201c407877b0f8e) (q (ReplayFast.packedGroup 6 0x4efa0f4ccc104b231a42c6821903d214cc80690e90a5e32f2132c5750b1a10b410a853309ba04645c8941d226a19ac33286cb0da203bc2eb41db811e076c5e341b182822f2465c841f0aea09dc132828f036214cca8a8562851f0cbc637426599721b9c1324277865e31b2132c58d0aea1f446054259828232ea115c577083e1634402880721ca1dec1154243814a0dca115c5b5047616dc13b952a836314cc9f181ab0361089e208841f0b1a15d42d8822b0552201a042c06b010a088210cc5750e9e07a20ffc3990d221a6c3b98c7083d30e6463441b1836232b20f3c1ab044d06d61978b5683630cbc633417382422b32047c1b1011e32e209ec6a90699023e04781b119bd023e0478439175e0c4c04781e9051d047e5ae8b8b171a0e643f883e282030da45ad40e9879e079a047c1b1051e023c68a85a90e76090c9fb83d3020208642d48445021216945d78b1504ca0f941ed83eb036a047c264813d28a603a425b84c30bd613b48be411faa4e344446688530f7e1132047c28f0362047c55784cf011e0f4c2bb8e73191e00bc9fb85b3244e201a08fc37b005e144c08f808f03fe2a6c46686d310a21d4442790e9005e144c20883d30b521cec1c790fb15561ab453891bf033609640b9437b811e07fc53c9211119907fe2bb8068811f023c5c4417386f605cc0ff408f811e0c4a226c5ad088f14cc6874433900a212c151cd7919e50a3e0d88255801e2c6a118cd79162106ee2ea85ff09be1e9c89a41b1846206c2006c1090b4a2ebc58a83db036a06ec147800d052a095202ec4fb1b6a18a40b8855700b904f65d783e7162a04f49c982a284630c8c1df844708920404219823129c211345b98b6b16e22ddc3698d7910a21d4422b8a70889b10cc11883d30b521cec5d7826507ca0f6c2ed90610c1a35f4403844d2ad63342226c84f100e35e4ab58cb08893003c582444784860022222c141086b10441c7443388620d041e6936684cb10445d7826507ca553a080d1012772036c06a81008487090c0c18243037e027c10443ff8da635e43f78a7083d320cc21c83d303d206cc14391bf06ee1af422843df86722a4a1dfc33906460cd453143b9867229f2198c94306610eae3719472871f0f4c36282ef26d61c543878345270d0db611e880683d310e40f48377030611c21a3cac51af22a82198c5890a25079e37481e685a7162420d84030aea0ef41694307a3be4a12013c57d004e0e24a41954a85f3027c102844685bb10cc37483d1059f06dca4442c788121adc2bc82c709ba14d427e42c78d6e1c8215ec03505790b0e00d801703bd00d6161803501350b0e2448495092e3d7a15ecf5d1ed10ab619a8c648503072c65f831f1891094e0528f1684874fcc1a185308203094c2aa8553048a090c1f281010a620a040ab42a3813e094a103d447040d05d61a3817509c909f613e88ca853b0c9c18a8c2485131014427427987a248f213bc14902d6007a134c5932901093e132809f049d08d611a843c812f0b0404b405d81be14c428b81bb00b9099e269844c84cb2ebc58a83e7036a06ec12980c32725094619e83b523a5093e58a8109036a06ec061813a82074f440c0854f0415025e04b8102849b10cca56423f813200ca118cc0f07a607ee05290f8814f134c05341e788661fdc97d91250e6d078e0b98183006507460cd9376839f103c19e815d0d620d6435a83d9071e0af412641cb866a071e1918c2483470b0c9c94189849e09443db417984ce00ca0b3c73901d50586191831915f904be56583c1159d049e2bf850c820f5294a8b40cb82ce39fa060c3df058e3bd205fc3b508d502b619783391451026e85890c909223daa043c08716060ce4515408786460c9451840858292181a015c217082a00aa037c32f15fd01b60cd836c80c710241ec8cb90576321a014c4cf153d003e00785a9001204bc0148575060e202440787770f8e05e429d88df1552078c622400f80c600a407d8009001e01b420987170872169c056921f278220cc76482cf1266247413b80c101d61d5c756406d80da162429d8085051201bc1de826480df2f842ba8b1c80db34046888bf90546100c0e5400f810e15d40148307100a203c87287c7013601b40d18307101e1f1c40390e90ef620143d6811d00c60d3c07d800911be2e244e788270e9a50047c590fb02c2180409586690cc6041c65c800f188901b601480870aea0c1c40290e5101e1f1c04d880721d21dec29d858919e62e04a5d806f00c600a407d800900da08aa04dc53b010a049c2da88df17c1021e07d8009172e538416e406d85f211240838c7c80c7002405f80870a2614ec2c4802901f601b40318cdb19be15d420180ca80c7144c0bc81a30772018c1d787c50f7e026a031c5130a7616242ba8063155210241838583100a201c40487ed21d21ddc38e90af03f61ab468481590a1e143422c84db09c6148c364861282f333cc19c8a9e810f02fc01480090b5204bc2ba8307100e1dec2808575060e20243bb853b02f2336c0d18087185905e62ba830710121ddc29d83e91702068c0438b4c819705e42af40bf80da538407d406d80520024036853b019602141448179017d049e0d181a117c1032e66d89a717ad02fe29d858907fa15d40454085839e2faa036cd0117f233b4204819f077216341ce8d1080c7) (ReplayFast.packedGroup 6 0x1fd4115808483d7321c046c08d048e0cbc5f5411f87a63f743738f550d0a19fc0f5829128861c42046c08d0aea0ae2046c247011a047c1978b34823f0234123811f065e2fb208fc24700fe0234299853f023e0acc147832f17d10ace1978bee851f09640528fdd056e134c14784a6823f14cc08f825914be2af4aa084450092403452984c90bf9047e5fb8533279e2fe2046c2bf011a0cbc08f82b3171d0afe046832f279e047a152c0a5185e076c9d341c9a3fa37ec1b48d7e811b01fc2ba82a5069e096420581e1011a442c197883f108e346c4eb90e50ea61132046c25907a6163410a85330392042c885832f201a20fc42384c90ea654dc27887e309620afc046842d1a390afe2ce84be839309641e9858d0a6614fc55e8343088a442c334900d07da43a43da84c9084a031c0e481db07c20a9c55c42a5a79e0cbc080c4471a2101fe152807f0b1a15d422885b1100a439412c83d3057e04045b4842d1722512c364819b0b5e0b7c5ad41018b1a16c440290e5023a4f3c2898e7f1d3e040215fc2a500fe16342ba84510b62201412c811d07a6048422c82bf0a260bac1a0842f250a323a175c58d0b6220148728e7f100e43a464284cf05d643ec207860108910afe22c807f02420a942ba825907a6111415f445980fe0484152858d0aea11442d8880521ca04749e785131cfe3a7c63d445180fe16342ba825907a60a942288b630a6614fc5b28b5f02262da422bc745100a2202228c11d024211449e785130a663222228c34f04b207842c6840f099e16cc402880721ca1dec874940121f613dc4b48ca3089b512c0428de8857f16a439d8c8f18f6408c267864322e50a96229807e851f12b430881ee80ff091c5de8259023a0f4c15282471ce60afc03f828e888b1bbc36f42bf967614cc29f8513166e044e7ee86e702263d52152c247057e0a9459742bf8aea39cc12c83d3048e2efc267854d100e1dec8749401088a056427c86ad06fa367c8144113822607aa00fd44b003e37a2078c0f1057d0de61bc800503c5111687d9553165d0dee0d5839c86e7470431d84ac83c70d049d5821d03c50d2603e9440843b08741a442a38546345212cc445069e0d340088445069e0d341bd9399001e0dcc12c8ae286f711141a7834d002211141d28589001e0dcc1bd85750b6620148728ae31cfe2c4a224c2150b6220148728807085a45d45c88de928961fd4327862b0d96147c2ff913501761e9a222c00f00de2c6a1f6c58d0732019480690e90a5e2a9210cc2f5009208621a2c46d16b90aae2ba840f05550ace2c683990566403212cc00f00120d1412c43eba59a201a1e5c6bd0f610eee7b88f3b0a423d8a1cbd1ab03e108c61188b208717102c2bb822086f7133c51a437794ce35e45394373869e091c1a6436d8bba176437b4369a84a02121a6c1a5001e0c8c58d434596264e2c59442ef8aee0ae62c6852b0b610ace26490e903910aae0e68220847f027c11f42a98556083a152c36914750a3e52f8b3f1ce62f0a094c40f025108f611e8277834a0c8c6884259801e2c9a046c58d0a2602341cc8d0d014a076a11ec1a5064608f2121c0ff181d08f60d2808f17d600241e985a903ee15d411e873b048603e415942438012134c15280a5095a04148b380c5188908f62ba81f7001210a42c68fdd0dce06a407c85b3100a4394979823883ef15d40d88aa883b720fc42390e50ea608e40e894008363133c32841a9872e134c2b2824281eb15dc214858d27c650742d8806b01ea201c87481a881ff13842ce84d3014a129c22d85f9096e03fc25f41a9a21607da0d2c0e11951064614b870b110d061e26781e681c3112404780e103b632e415c8187034a06c46a881910b1a100c20885750b521cec11e81a9071e3344113c2f503d31a5434d872e835351b465741a583b63334047844901c2076c65c8187057206c46a8823d0b521cec0c8840307a6078491d894b0d5a1c3c38a86c9079647f46fd83bb289206940d489250ef2181a0d8c191082200bc2d4873b071e07a20c8c191036235442c684110aea09dc11e8227009209b429988070b6651b410c8cd4847b0cd45a141918362354412c858d08220f4c024838d2a2e064411e87850b6a0e2c3948c2684b31634201857516ee197491d877483630f4c1d282590a660f8c1a08227100e43a44a586ad1bde2d0c1998a3c830f076c047844901c232e415c8403082215d447b8bd10b1606c45e581870d8a0bbca9c837726d60fb41a28bc529ee39044aa8889257e198432786010f8219e432f884b012a2eac31186cd0c1506c62c5840307a60a3c6a88b3103620e342998889179a51b4a7b428f8672293a0edc08f179232e41478277011e2f2465c81db0b1a15d43e88e7f1991076e224808f01c22f2465c81db0b1a15d43e885b50336342c19a8c2083b70a3c0ed8276851f16342ba856303361f442da4277866a30620edc1db1aa216345b7838d0322307a12cc3a5083e15d429993e303562a120edc3a50aea076c29981e913ce03a4542858d0aea07fe3e88e7e83d30ce454541db883e4f8c0cd81ab0ac62a120d8c41106da5512070c4490282076c224808f036203820dac341082605fc9dc854f040d03860f4857504ee0c4c0da828f07c6201c87481ff01c106d62ba82770b1a17140da8049065e31c417a82198d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0708d79109e009c19e8427011e003401290e902fe084c031417f87322d82070cd15004f00340128247011e05041da833d0836100c5cd8213004e327a03fc7c3075d00360068069848e0c4a006c00d00d201fc19880e102fe322403f80e102fe2aac0fe80e1171605fe070807f02530cbc19c8a7e81c303844a1806881c3091c047807f02d6144a034c06902520384123817f031a162c0d58c8919764fb49f4842b0b421de20d5c32d193106360d58d1a82ff091c034807f151607ac53f40e1825201a40bf824701c2023c20385771a3632ec64493f708560aec9f683710ef20cec19e884b19ea1ca40de843107a23fa2070c247011e04a4109806900fe2a2c55e80e114fd05fe034807f0a2605fc0c6832d064231b20d5cca3062a33420c6c17f00d201fc545831514fd05fe034801302fe06341968c770282456463f418d865a328a0bfc06900fe004c5628a95028245645504129972a01a603482472242023a034c129048e15cc03f8b6d148601a45c7416b90820f8a094c24700fe0c5c1918a3c82272e3c6bc8b7e80ff5384a728129048e044ca74808f00fe328466783151a2d01fe109816b00fe346a0b5cd2b19fe05066bc90dd075d04a6123808f02262e7ca728b83025253a45ce41299af221543e383af1715044e123808f0226519420387790ef6212c3e1880702520f8c047857302fe140c0a0843d21ee06f41d983c10b0e16c429f816a82ff4fc420c81bf27e64fe404783af087a0b541d9858b274a1b242f4820f013e14c20b5c20f014a31420a0c3af19660c546404113848e53a4a728113172d01fe12394e5197633d403f8730825304a4a748d1082533454a728b1503360ffc6794113962a066c5cd83ff16b62dac18a8b7e81c3509c5628aa105120d1a06dd3f90a2501fe644840519e90196085813a8027004c1a780650391004e009834f00ca023c5de401384b2004c927834f04b2004c03283d3047a01fc29c853301b6308ca9980a51a3d036e03f80db04b201940a0834f047a0384197853303622aaa03fc07f0432036a03fc0db069e0964009817f0826019411e851501c2044c0a08129036a0c5403f41298a6609640f58e890f0a43a418a81d30bde554a089c0db069e0964009817f082601940708429047a162428a94f527c616c40d5880721d20c540898c23036a01fa089ca9b0bde21e206dc013069e09641e98065047a036c29c85330226308ca9980a51925044e1a78065047a14cc12c851501c2050408940db81b60d3c03280e1085208f49f1819b0ac60aca06dc013069e019411e825901b604a461181b5044d04a61a78065047a036c29980130a2a0384089818d02520c84540938b14ed044e0b5832114fd036e1a78259002605fc209806501c210a41e9823d0b1253d49f185b10336201415093b9040e035406d811285430bec54040138aea004a10cc34f00ca0384214823d27c6066c0d58563062a33ca0f5c3151555004e1a780650026072618c80e080270d3c03280e10852096411e8515056e004c2b1819b27c60c8c15c4013869e0194070842904b20f4c11e85890a2a004c29c8533057e100c0a081e10b52086464982a116c625a40f581c8857f0d3c032823d0026096428a82b9828205aa009c2b7069e0194070842904b20f4c11e85890b62004c17b831b0651004e403880506822d74647801304d90ade1a7806501c208f412c82b3028214cc2c4851502d607fc63f42b388524f8c0d5832318f5047e08f8cf4844f14541138218854305ac53f812116c50216872821504760624042406584b2050403242918aea0e1a032c24700ca0c3c123806517d509962c58bfc80ff344403f811f19f5074e08f8cf5135a2a6c67d840d04c9047e212938b03560b2c68d407fa71610cc1f18cf480cb096403f8065023e074c1978c9b18fa096488085710b1a07fa0e9c17f0826085c1a0842f072e303208fc065065e01942d4825900fe05fc08f873b1fba17141e9858d0aea0a443a288050b6613242ed9561059209240e9429186722a02032c25900fe0f4c0bf841300ca4ee406a80db264e044e49980990421019612c807f249e16340bf8113023e144c14882a1056614cc0328aaa856716342d8880521ca0aae73f8cf2854329e40c38c7a852310dc38b83d302fe104c10b834105423034a1683ca8227096403f924f0b1a0a4428981130a560a7e1f185b3099e2aaa089c51304b2323c0b5842d17224e2c9f186c9022631ea148c29115521634267852b0b650a462ba858d191e115c53c41b5879a06d2113c533271631fa10ccca30a66329a0b5cc890a66322a0afc58d0b6613241d3829e825354ec6474113833616ba046c2490e2101fe046807f048e2ef203fc08d068a044c2c6808d00fe15d4176834f04b2078420781290456057c0b58227194505ae20f858d0aea01241c6853f051e545c40383b302d616ca0f5c6c9054905ae34d86951f161cac0ed80a5192d057e2c68a7f04322a02094c40f02261634046807f0aea0bb4647895f191207341558129044605ac0af801e822702345b0808d00fe15d4176834f04b207840f5822b0226326412c83d3083e1634299853f051e201c2d993cf192a1a6c05281db1f150a3e207877b21d24d14110411394fe14cc29f83d3157a044c53d422b883e103c2c682150b624f949f188070ef6) (ReplayFast.packedGroup 6 0xaac10c406b89de00c401f807f00d60f4410c938b19e501ae03f842d0e46163402e85a9054a1b248fe8d7f0336213c4f5836e806300fc03f858d00ba15dc018808b0a2a055407c873d0b6500c601f807f00ba15dc08e80f900d6022c3c88d1519e600c4685408b823a017403f803f1972273c11380f480d716342bb85b3100a43942f9944b0b1a15dc2d988070ef6201442593c322e606944bd8cbd0a3a4f2c31981a702d2038201fc07f007e025c085805d0aee023405284d3011604fc063952b0ef243942da819b03ca0cd4035409780fe0cd4131408d800e4e64176858d00ba15dc0f0811d012e16cc02f835e807f017403f803f011a0c74052808b00be0d6c0b784930a66448413b408b883e10042c6857701160ecc081408d80fe00fc02e831d01fe017c0f5835b010a0c8c66480bf195d02162d1808c80d7315c2998c58807f107c02e84010b1a15dc10981e1023a53ec2d98805100e203c872877b21d21f1c2da952b0b6e46840358149007e02d404b82f102da43ec04281890f6e1abc2e98385067d025e403877b0b6e201487285b521d2107c200858d0aee074487d809709ee021204bc41f0aee0744115407f80fe001c1278bea80ff01fc11e809700ba15dc052810b09a604fc063952b0f02212400382c1049e52ec5fb91210cc22f5c86f9315094d025e003823d2732093c1328007047a093c0a8807f00ba042c9cc85770b66201c04b81e90842131433c84a522fd01fe003823d2732093c02e84ef047616242c59547040e1e44121807e847716a4003823d00ba042c9cc824f0aee08ec05284d301fe04fc063952b0ef6201c2d9873b0f6a097421a8bd684bb1a3c1e48bfc847701742bb81510b6608ec403423d800e093c5f58007049e0b8203fcbdb047601fc5f3409780ba001c04b9121066a2eca11dc0070ef643a48f085b721f6454c7474237883a15dc0e885b2844f342429c8d1083a3101c4039491101d040e2bb810303a24f8a10ccd0f01fe3442103cc0701fe300a0fec58b0aee229a0f4d26b17b505d627485f880bb017400380df81be105411481710c52151c06b8033020a04ea02ec05d171102361e886e9049a19f43418261210e02320b6c575083e163410a83fd29f616cc1788807101e0f6487487c7260a0d44a0d405d80ba05b40f4805f173501760ba805d06462cc20bac007012e05d202fc4030aea163402f82990ed107ae19181a482eb0cd459640a784a6029c061405d800e01740ba41e9a732001a0f1c3cd03c5076e2be828e83a715e49d640e7883e039a0dfc58d04d106ae0d28caa83470d3c1a64155869e08f209ec155027903ee0f080fa81af035c0d1400f83c2003a0d4c423072106362bb82f482eb001c04b816d86462dba070c58d0aee16c440290e501c1057e05282a911d5040e2c683eb0b61005626c84c0800f001c00a8c86804f16242c68bee802b001c1958c44800f0cbc1dc8103000e0cbc0098c750aea0054052816d19321adc4b9827918f90056009832f18ea00542c68007004e32440af8c988207004c20180150b1a0cbc0038c75193606d40b58c7d020632620b6c1811c0605b4925845b01aa1aea0b7c59f09ce06a20b6c18109c208b4925820b04120f7406a809905f1009e0c084e1004e492a00fc58b003d057e6e3853f108e1efcaa2412b82d6296a081c3d10205048e2c48aa70aea14e42d8405f8aea07a200fc4210115003668d912119c9001e003800d003e017c0af810b17d616340768cb9085208ec3c290e90255039e2168429198103360d294651975028e0db8174800f007c643800d000e007c02f80e700262fac2c68aa9019a4fa47be84cd0246337c0518c4504de09720afcc8717d616340fe8aa8819f213c3c28807037e16c202fcb89003f017c006801f02420e5202fc007065e29f200fc44f148e001e00f8007190e0c6465c401f819e05bc0af800702da321c00f805f279e344202fc58d0a7234240529177226e1ba43808cf3084a076c1cc401f990e15dc176858d023a004c68a801f0b6603e49ef8d11271633cc0e983d1014a15dc1c5955102b2031c1b7817f07c2017c0db8032819f05bc0af800705de321a00fc80521ca512c403877b0aee102c1c59551019e05248728215085a062400f417f87a20704106416f800e2e220afc007001a2faa003c00700d30cbc1918c6a800f0054003818d065e01a40af8e9f279e45dc64d86c9072631f20afc32f0aee04740b78c9b0326057c64f416f8802163464f8c1307820e7428e827c80d3004c63a400782da15d400a84ef000d00560068bbd001a0c9c5d840078b1a16c4403877b083e4f8c9f281e1065e005403483350b6e54ac0b480b51b761d8c48f8006802b01ac009847312ae16dca95803f029205bc05a801482db06ac68781ab002605fc0b687811092004c392417f83562e220b6c16d02fd074e3bc81c9a1ca212c0dfc4bd289506d61da837a83570cbc1f7418d865e2d820bfd46518e505b61c58d0f02da337a070c237003d01a620f858d07fa022c1e0832f1681018e1e894db085e0b3c019405f8146017a006c00d00d1017e22d850f264a017a013c1810b0647d428586c12489009634a83c8801b5384006945919e600341239459195e0c5463e400d801a53a40138247004a2e5c6978c9b0b16084c0478409067a1ef46644027848e)) (q (ReplayFast.packedGroup 6 0x2600380092a3a144c2c485b1010e02341fe8421003e0f040e8800702d62d3a046c0090a2605ac687408782d603d2040c06706c5001e01380fb000d01862c585b1100a212c8728215085a37a4a2593bf1afe0624077819d0c56193c0dd400780c20ce40038254802b091c012400780c2005419c8025000e00e45f5401580c215d403f805f00ce01fc9c58cf300fe019c2168589004a001c08e85a9085e133c2d984411656131440280ed0d9219e4872944b03360f444fa8015059e018c153817d041901fe19c80e880c300fc51a8025000e00e452c80670052009410b80070072018402f8a9114aa04c49c58a9a80c300a401280070072019c0308421028202042ba807f14a60094003803900ce01841fe834f005202042ba841503020b0406490e90e3e1c7433086ad03320b8a03fc007082a01fc06c8d8d0302160c01280a300c6110c364817f16560274ab0408180ce04ac033814108420ff4012816b15420f4411a83c114dd01860148025000e00e403380cd00c22952033c007001a0e92012c02701f6009403383391971009604380f90b16019c040808f007e28f454380250319021e033808101ce2c12033c02701f6021c03380f8810f0234006808681f303a419c80f881fb009c5cd40f9807e00a207ac0271a5503a60138d14810300fc04040cf804e033a070cadf07d22f52024c3a50b1228ec52d83e302d601244038a511af210441368a52819f03ec57540c98b1a033a030d38b082a01fc06c818115360f44051863902fe0a9c03d812300c22012040c027019202045fe8067179103260408a58815b147c25987e28103163400480ad0faa069404085750812144c2d98805100e43a438e871f0d6a03240e484488193009c66640ad9512021e1918aa88053009c560400f801e28d2013c02704b200a438b8013086e441c01582c1226e45dc34483d30dca1be48df81850622451c9a7820e805710441e6821d03c60d0484593ab02f1009e01f802b004e0f7a015c02700562f54014800f16163e4c003402b807e009c2ba858d00522a4426784530b6631cc40283a521ca39fc74f8cd68053009c0d28323007e009c0478beb004e07dc0d24027801e009c1238028804f00a4a708087005200ac013408588360742015c0071f2600341df40278052009c109800d000e0e940b584090aea3e4c2c48aa9099e343c65c89cf0b661da440288070cce198c3d6877b21d20bfc9e586330e3a05a40ae835301921ac40158cf3084606a40e786d5035a1882015c007001a00bc21c91eb037a0f44042948f044e4292013c027171100a601f802b015a009c0148e9f01c203a419c8a2481d316241fe81b515a2048451740e1815a0e6c0148e9f015a0ce42c483fd036a05ac07a8aa0805316240568027005203845648a2515ba133c11b40e181c20c840b940e1864628aa014c39b067216241fe81b502d615d407081931a8216cc2c483fd036a15d43e885b50a3a000c374802881c3009c51e8a49148205b404284cb148902b6056803f074a001c57e8a3108a62b7a056c03f015a3a7c5f585751552133c0f38cf2815b15d40708aa8804f00fc013402b8012144a013c027001e0ce401580e7146900ae013802b000e003c056402b805e144c2c480e9001e009c1fe834f0aea03e452c84cf0b66201c874871d15c60c843568bc923ea3a7c09e802a81f300bc2898589004e0ff40da8339001e28d401380f5953e3a7c0428a892ac205b2074c0090a26009c0b5801c804f00fc013825501cf022c003402784aa009c1a780070aea2aa40709177226e00ac74f86f9027a47d2070cbeb036232e2066c16b1555009e2ba8009004e0334004829f0a2503361a7873c801300240178006816b001c57e93eb15a5025e1f880fd05b1023601f8a34811702340b883a30116008431c408d8c5206cc1f284150452189486c408b8b4a05f40b883a3022a0a5203fc58329a501be03c81d680d7101c1a7825b0f56558c1ae93ca80bb14ec2c485b1101e1f1c1f480930eb62cd201fc00f001a2c6c0068259001e2c3c006800f00d600fc02e858d07fa0d8c0da8e9f16250176006800f165200340078b1b00be00fe006800f15c6091c01f800d001e0584582403f80ba53ac01f405d801a003c571800d04b2003c03f8b0f001a003c58d805d001e0034037405d9f2600340078ad70cea19e402e407f801a003c58d806b801e00341fa405d87922ca201fc00d0346002427d863f02124a6458a403184ce057c129400d800e003401f807f00ba15dc9cc810b00620294269813f018e103c3a681cd1a2900c6003800d27320b0401f807f0b1a01742bb80f90b66345440384a503f9003601f807f0b1a01742bb8031014a01ac045800d02de023408085b0811b001c02e821f006201ac03f803f014a022c0068097042604744028807011a1dec066840f03b610a40c480f4812f168c26980d7014a0f4437482dd049a03a433e8683012e070488680330de2092c124845c812f0f441d6836f29ce45a2006c0e71a360034207815507a614cc081408b80d600fc03f858d00ba15dc04585b1012e1de441f940121f613dc687409790961d140e493bf0cf632f2045c805100e212c3bd93bf0cf60332035c031007e01fc2c6805d0aee13bc0358d15010a02342d9840f01161e14874869b0e3d023640290e50117) (ReplayFast.packedGroup 6 0x2f042c7872b0cf245fa02ec007039501260038c0518124d0c5e74045800e34cc05f8d06807f001c5d08ba3167a09445c2403d800e093c1238039853a327201bc30500724da401b83232242331a01cc323195200de26a838102164a1a01ac36b0896000a017c01306720a6a014c00719c634640e98cf8804f001c14b8c52804b0af401a802501361234859402589323a12009c4150012144c10b822d0c52004c160802f007216542c080b1154616fc86c80210046070c3518159000201cc01284190d9200dc33c8027067200a401f8726805333ec6258ce505a2346a013c0390162002428981c30b2a16042df86290026008401186a3004a00dc33c86c9042e1054160802f000201cc20c90d902b22a8c1168aa9152600a401387268073001c00980090a2600f43738415045a00e43648ec5000e2a5c5638a5d1586189c6bf403d8012144c0098629004b27d4012402f8c52105437781c500c61dbc06c822e8027022c0048513005e1bbc373843b0012144c01786e7082a085c00985810162008c01e91e5006f070c2ce85bf2a7a1c042b294c3098d00be004851306aa00bc2ce80b3076100be00485130c520114012c6bb0a5900260038009278e3b140038009278e2afa004c02506720024549402599be00260099365004a004c2c08009005e1c1c02480c1006e060411693d10a1e0f6ca26805723b23cfa01bc013004a2a8c01b805f0025012600980251546450403080378672009c19a8376805f004c0128aa30012145401b802f048e019c02e804902b20ce461c80768093012487f407780ee0ed40e9812880ef2a841638a9c80cf06049e88049a89a43fc10580e503bd00de0098025154616040048037082a02c48a090d902b2012403d807700c20904033807d0cf20c2a03ec58f0e560ce40134067867200a2030c0132282017e0128aa300bb1c9441f884b0545012600980b1001200dc0128aa3041e0124120819b069219e402e858f0e5621443d787fb066a30ea024c20f002602c403e800905820094a098349083219e4024405d86722b02024c01322822a8c68a858f0e5600fe396884e805f351c0094029954a03dc0e98ac4804f213c8748dc7066a29ba012c01307a200246a38001004a009c0c091411f420842013c00900260f440128581231a165c6a38515004e00a2012d0ff1e720f840be8171004900a60098581001203041e8842f0a2a085c072944d254608440be822522f2182499b40278b2e10bc2c08217082a0b04058860907f2008c142811709da043c141402580660f749d5401f800e3b12009c0072955002600980090c5e0c4a00ec669193100260038ccb0646002200ac007157d004e009833915120c8c009ccb917d62aa40048aa31dbe3452007c669190d00260038ec5001100360038d1280132ab4003c025048e003c004801304b2001c2d4800d005e1044013873b003e00541c783390091005600f800904b2003400a8575001e019c52a801d17b9007e2d480270012004c12c873b000e003400a8575001e019c2c4802f08224e2c06490e900be2dfc2078f8b071e199c08f853308910056012800900260b0420880270b521cec72a8e570315003e0048259001a009c0078a5f06722fc2007c0090026096401285a9001a009c39d8e551cae1eec02e857500ce1624007812103fe2a92007c00904b2019c0068027155e061c67d4009807e003c004833919bd003e5498009807e0024007833904a9003e007800980c200a400a8009067215dc0338589004a009c26785b3100a212c0e4809d05450056030802900ce162401385a90e7600545548421003e524c0e8872907a21b2438982f30522192c1468274802b019c00a80cc805301fc01440618012019c02e8061000e15d42c484cf0b66201442581c90102009c19c81128103001c012915906722cd2030c007148d017600380fc803f050454f401d884e1b4c2678b2a802b002403385330039002601f8009003e017403080150b1615dc2d888070ef60fcc40787c7100a212c003802701d20bfc40f80b504620e9200ac0810012007c03085750b1616c4402884b00ba001c6bc8ad10126005459940618012007c02e806102ee009c1f48d41162e02145904061800e009c56c8b87171e0b4c1d2808c80bb01742bb80671a82201c3bd93cb21d20bfc1bf90fb0d5a0d4c035900080bb01740338589000e009c2ba85b1100a212c6bc811314820ccc5a3405d80ce16240038027170e15d42d88805101e212c3e383af0225007e043858b011e007c2bb85b1021a15dc2c585b1100e1dec1f990e9000e10240128a31016a046487d83a50d6a112412380e0803f023c043805d0aea007a02ec087011e039c003858b08120024277857515a604642d8880721d21c7435a86b100ba144c03093f91669023e04383d10b16102401385a90aea16c440390e90e3a1cec35690a90e2a0d641ab8fc505b64232043c0ed01de023c06d83a50a26021c9fc8121019d036e01383e916420ccc57d408f804e28e4557808f07d2036a077c0ed00ce350440383d105fe4062076c007004e292c19c8b8e81d328c41d78a2e80bb001c012824700b9039e0038575003e290a04ed1590dad023e0138a39028e297a00fc3fd000e007c1e1812e811b001c0138a4b065a2da2043c007004e2e3c5578c8f27d60094013824727b5))) (q (q (ReplayFast.packedGroup 6 0xa428940b18046081407a850f0e0e02c207ac09b01fe00dc10280f50e0e2fdc084c2d70235026e011820503c203fc04d8203014a0354086409b8b82417482b8fb3093e026c81840bda0a602f47eb40ff806e01940118203040a0f441e9870b0e06165c2df876f006a144c04f802980522fba01bc0ff021200dc01182030b2e002c2bf83810b7e04362898701006900de07f81070212019410182050e12143c1e98703006a144c01b8d17171a266c6704107820e40dc82680d920550426011820301a903d682b903101ea4172083c10701ce03d48124107a06a036c81441018dfa0d9207fc109014a03fc0808339020d042605280ff0a260424216810d000635fc42987891cf61c0482b851b207d043610186c90069042605280ff0a26080c01a8101014a03fc289820307a21c0442b8cfa820f144c1d98103155e0f441e98a9b06ce2a42081c33514d90406022802281ff008c10180fd882e50f206ac5950a5209ac2aa85be81331044173406580460194102858121b20f7487f813901aa020c04c4065804600bc101800900ca09ac28940fb81f629a418f8a8681f70cdc1928c1a813f166c12283e52566027c09b85310106055a05bc0b71fa5008e00f80150046009a07cc0350a25022e248808a81ef191404540f5891e022a079c48b011503be29e808a81db121c04540e9890a022a073c4830115039623f808a81c311f404540df88f6022a06dc4790115036623b808a81af11d404540d38936022a068c4950115019e1e68066812f160c04b402f823a00ba067c215060d01362c090ff009a2052049c4890115023e046809313c2023a066cbf5279e001a065c543011500d601a88c08113022404540c98422054c0274025804a12bc04540c5818a411434e9058818b1a6434d9042818303cc045402ba20e00aa05fc21d296d022eab68d0880ff01fc1e383c5011501fe03983c300fd02f628d903a80274f1c0094099813202f2058c57f1fce4d42053cd7f259a213a048c6691825016e2f0805b29bd021e12380068107155496e408183221f22032c58100120192013c027066a0cac043407d8b3611a2033c34106f24e4202fc4d100bd01969aa8abc80c719a464f40598cd22d8201cc669177900a601b83d4804f01cc197807c8047009c06f803900b210441278029004e008c00382c12732042c0ee873b00020a4c033806500c5019e18580c50cf201ec0408077019601b2032c3030612259202cc029004607ec26988eb03061152014c0d7047e151c04c80a5004e008c01481b7007209fc1054029813202940148e4b000e191c160810b1e7e0c2c1ed868722da0b8a014c54701ae08fc04c80270046001c160939902163cfc39d83e507b6016401487150e264a8432092d3061500a6a808157006e02c40ac80d10051016608582c10aba15942758059012204e49444059821607bc26340278182008c10780d70046070c35d809f01ba06e40e280a70276042c108805b00b20b940a6914522f6009a011c02307a6037c01c40238046070c10181b9018604ec0858006804f03cc2f680668047032405f82090046134c2ce852926ea13a43a18065004e0b9409a8082804f05348bd80f3004d01962ce852909d214b41cf80cd018601948eb40cd8a5a0e7c2ce85290aaa36d42b485670aca4dd4104810529ce4f5c208836105fa4e0a011c0cf00460332067c0bf0b3a0824a82953d26ea01640cb85551b69033605f80d70c9200cc02c8208819302fc0a1814501ba035c0828175006502fe06b80be8183035c04f86bb017f192411f40bd84060be205bd04d0a3640da05ac5910342174201fc3e728f600fa003c007050102ce00382ac8163001ca2e409d800e538a04dc0070a95024e0038ae8811f001c59e408d800e2f62045c00719c5021e0038c8c810b001c57c4081800e318203fc007186501f60038c1480f7001c5db4077800e30fa039c007189101b60038c6480cf001c6294063800e348a030c42d0b2611bc42787851afe08e4364806c80bf164c1db40559c2e3c2c28d8ee8809302f4099948c805f1604880802e8043008425b8054808b13448d7403f87b64b2a01ec5811cd100e60038d13006f001c01f8037008a00e45bd8cf117b23374a2e846a8073001c0228037007e532401e811d0072017c9cc804880bf001c2018ba1167a2e142c881b48093001c7768049076a0cbc6414049800e0cbc0248bc0807300fc01b80450072017c00382cd1dda532408e806100920c8ca5e40498afa0122030c007224215f45f28c01076a0cf41eb89730d5a01aa022c007007a00dc022832f064631e49cc81aa808b00f401f80371d3e00e4022805f800e2e62022c0071d3e44e4a64811d008a017c1e081c680bf15f4166804988064684aa583a107121f043e186630ef650040b483530f6e02dc069876306461e8a022c00717f500e60038038807f538401ec007006e00f419a8c32807b001c01b803d29c6017c01f9493065e01240858061037e01149df87290cf2018c8bf83db28ba041a031c00719061b4c6524061800e3014604814117c9012600394e3009206fc02283230e52334c3698cb480bf001ca71840307a2017c5d18b3d06462dd4085823507820a2c1978b6680bf001c1e894e30806524c197805d021610bc02f82ad000e08d41e0828b1829017e0038c051812) (ReplayFast.packedGroup 6 0x1c10783d107a6082400494e700e200941b980808007001c005820f07a2001409780fd0e02144c61d80030da63172002c007041e082403f801100ea454c3a1934b08ca060404380050256008404880e305c90046003808a8017001c0368121041204bc3a1810e800f00540038047066e040a003c6c9001601b40238007002200240818c4517622d342338c5c802303f400580110dfe005602380148023011c00880158a5a03e2008c00b002201fc000804703c2041c00f807508c6454c23282570c36144c00480bd016e4abc037806d00520db410580150706008428282af01c612e402081170d19001e58a92a900e609141ed803100a2001c771403180e635bc014820b255201241228287007e0c4a005c05d00e2002a016c1192179002e016807f013a002c083402d80ba03fc0168513056a00d2016c4170235009e0888f4b209a03a481b401d80f60032007c02724b2008c01680db001e014404780e10072000c8278037026d003e013802d0062013c0468045008600e40488063001e016403e8421078e236c00e4043804e496406d8031009e0234011805d209e1c2c80e81ed03ea07cc7ea8f4d1f5a052c050805b022647ea016c02300ba023402280270062013c32586ff0e1600b201bc519207100b602180230cf2047408581ef137e00b400780371a2a4a4439781a10afa2e32016c40300ce01a4016833518c501a620f83c7077a027c1d58c4080cf4a442c9819b03424afc0ca92ed0aa1010e33c811d00d2010a018c08d004604cc0184043801e00dc5c4857d0e5e3452013c08d012a019c7fe808d008a008c02380a1004e010c04940278c6e0b94072827b004e1a2a04ac08d004601ec06e809509421424382805c812b023401186371ffa0374253845b0c9603fc37f87050e16049c01880970d7e05ec04a865b058a02640618023020a04a204bc12700f6025c0c7821b0696025403f940481bb008c041409980460b9404c87ab094d019e01184a708aa037403340e585ca4ba4a3a4027858a026200fc027003e0392013c027206904de08e8512825704ac827412d813a1182095cf4d01d240e2079c03b015d039682680e5208100ee03f803b0046021c079408d811a366c01d411389c2053a046c03b00460514046807b263100ee011803a81ff008c02e40db804604da037ce3d01ce38d202dc8230a6201ba008c011025a03fa008c01101924d2c04540118e02000c383870b01b61984008811322ae016c2898111209a146481b41118222034c076903481b7008c06d403f87b600fa06dc1390256036a09cc019253504ae7fe812a81af021403d81d4807700ec06b40ab80f20b0c05541378dfe017209ac5e7020d04ce385805c808f01fc02340d7a05240d406b90408027183c138870e800f004c00340d581aa001a07ec0fd000d04be4ea8006809b01340034127824e001a095d1d5000d016e02d8006825346c40034123a35e001a090cd4b000d047e0b380068107020c003411da76e001a03ec07d000d046e9aa8006808b0114003403d807a001a030c061000d017e02f8006805f00bc00341158b9a001a070d1f9000d03461d4800681830d9400340b39e72001a052d3b1000d02769a8800681374ebc0034097a702001a049c819000d023e8e68006811b0e0400340878ce6001a042c595000d01fe2cb800680f715fc00340778b32001a039c59b000d01c6268800680db1ce4003405d8b82001a02bc5bf000d01562de800680a316040034047800e02940239035004619cc82080f301ae40a2023c007014a1354003867301e600ee01d903301b2409a01dc0e101264092013d03301a240da00fc0e101ce410a002c0070ac215642df87010e0e0fdc2b58567022a1c6438d82490052078426b800501361434289820100aa20e400f85fb00760c041588e0d1dca0c3477b402389aa001a00fc3bb1a7e146c6ab4015a0323f3428d9016802312ac060400da87a001e006805d004602740238007004e00440f08087003e005402b8051012e023a02bc023080600440598047000e009c8a5807f00e1008e02b80268023008c0274007800e009c00f801500224e640234057803e00549cc800680a3021c04683fb17ed00963d582db0049011e02383350019011e0118085010e01ec03b8073008e01b200cc05100ad005e00c80170096141a04ec0870139019e98a82e50c2e494a015c4110056019c38d81f08207040c55441199fde1474863405780ae051208bc0e71f0103d604480af1e91037e1be815b0191022e0458f492052037c81a408b81ea022c0749024822b16ec240411381824a6c089409b8b2a026c9d884e10402097a089c113022a039c0768f6e822b3d9406990ba82273dd486680e9217d04467a480e71e8d043e818905701163d42079d3190016051206dc0db01e640ac06b903681e703cc072902481b740cc81380db20850436160842f0f760442032c63506ea0a14032410181123d4207fce4b020d03ee7b98f7701ce3d9a07acf4701b23d12004c0090a2502c6123811d067203ea04fcc5f16aa02d4631409b8b2a15fc2df84e129be1be4293406583b21d048f38272805710bc0154037881e10345b040298046080c10280ff013600a4959809f245a01440834029813602c4028846307a60f4401b80650046080c102843f005200d438081008053)) (q (ReplayFast.packedGroup 5 0xbc027813701de02247a44009801e005401780a501ae173c37f8026800b01fc0078015005e0014006811500ae004400480a900f204d2008c00d022a022a002c07f00aa005409b802f000a013a005c833023e12ec0914009802e002a002c00f0206078403880ef01e9000600780011a1e0014289933300c22e22002c00f000a00640818003009e02240d088b501de1e1c3bb81f9015e05640644005800200746874001885a001402f8000800b003c0818edf197200145c48413042e10b41198003009e04dc9cf89c519e61b241e7842f02620192000c00f0006013c06580010206022476f8cb9000a2e24209821709de00f4059801119e63d240cf88d31fa1001600784ef0006013c081821f02ca0014038808901963d240048fa8800b003c03f8003085a013c0418d7b016a1de46cb85128007000c68a806d000a2fac07594b300b9001600780031a2a033428980d119e601b403b8e7f0f0a43a400283d3013a1c92002c00f020600bc5c4857d081e000c68a80d119e603342898e7f0f0a43a438e86ad00da1c543878013008a1b943264003801e040c0178b89081e15f410989cf003e2fac7398edf190e32e400180610a264e2c67983d1085e00ac66f80230ef220fca4382210e3a05643568359000a01ac0104023885a164c872884b019e37a4a258729277e02e432a87470159008605183ab07a20b04207857d0ef220fc111871f018e198417483e105920f749d5812508be00ca002c07b085a164c207857d0426143c28586ad09b646dc87d815d02d220fc872884b0fc6033c6f493bf0176194c0784003801e040c00f8beb005e2e24687912119be0f4c007842d0b26103c2be80030336512c917878502b243a4002871d0d5a042200fc00f0162040a00dc01922de386c38a40198032009c01480f280330064014870b0e12001c10080c122de043a00cc01501e61c2c080804e802b040c007c02300fe021c00a800f00324552007c03b113a008c01d800d001e170a00ac01b001e005200dc0230076170c006401580460312003c03b002a001c0574015802a006c00a80fb01a603a4860401b9ee6433c07690bc802b0084087803b0036007c289801510fa435a00fc611010a04b200dc0210076006c28d801f0a25008601d801f0a2621f4016401f835e14b200dc01b1fe201c47f9801f1fea039c7f7401f80363fc400f84a31b363fb47f980d91fdd007e00d8ff100e23cf47f980e91fdd006e264805c802b148428c8ff28023014c05f810d1dcd002e00d804b00990026a279254800b4c5406f40038006001c107800501ee002428980b70e0600d2004c00701aa083a002c01d01fa) (q (ReplayFast.packedGroup 2 0x33406880710036043c055800680030034001807b00a2343c5c4912119be00045f58247001232e2001c015000a000c19c8b888007003c004809b001a000c68a8cb9009e15f4207824717d610b40008cdf02c64484a1f80a71a1e15ec289400d86720052004c325002900160068015005e03cc0028009002a) (ReplayFast.packedGroup 0 0x2000c03d800d1a2a002c007812300da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30810 : (runProg 6 (evenMask 217) (s30810,get4 s30810 0) p30810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h96 h99 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z3 1)⟩,⟨Z594,(R (R Z4600 u38 38) u102 102),Z594,Z594⟩,⟨(R u29 Z1503 29),Z5293,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),Z6240,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z128 65),Z4024,(R Z7533 u99 99),(R u65 Z128 65)⟩,⟨Z960,Z4812,Z960,Z960⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R u103 Z2829 103),Z6406,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z331,Z4208,Z331,Z331⟩,⟨Z1192,Z4960,Z1192,Z1192⟩,⟨Z2171,(R (R Z5674 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u124 Z3085 124),Z6608,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z498,Z4384,Z498,Z498⟩,⟨Z1359,(R (R Z5129 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2359 109),Z6048,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R (R Z6937 u16 16) u80 80) u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7442 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4708,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5333 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,Z6288,Z2574,Z2574⟩⟩,⟨⟨Z180,Z4072,(R Z7696 u64 64),Z180⟩,⟨Z997,Z4842,Z997,Z997⟩,⟨Z1860,Z5488,Z1860,Z1860⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4254 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1209 24),(R Z5011 u96 96),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2209,(R (R Z5755 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6668,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R (R Z7191 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4756,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5362 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R (R Z7786 u64 64) u99 99),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z4875 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5541 u96 96),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u124 Z2986 124),Z6528,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4278 u38 38) u84 84) u102 102),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R Z5073 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2255,(R (R Z5970 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3319,(R (R Z6780 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z546,Z4492,Z546,Z546⟩,⟨Z1424,Z5217,Z1424,Z1424⟩,⟨(R (R Z2486 u80 80) u108 108),Z6132,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3614,(R (R Z7264 u64 64) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,(R Z3986 u84 84),(R (R (R Z7482 u16 16) u64 64) u80 80),Z88⟩,⟨Z906,(R Z4784 u84 84),Z906,Z906⟩,⟨(R Z1759 u102 102),(R Z5403 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,Z6362,Z2734,Z2734⟩⟩,⟨⟨Z290,(R (R Z4154 u38 38) u102 102),Z290,Z290⟩,⟨(R Z1142 u88 88),Z4927,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5602 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R Z6572 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z470,(R Z4326 u96 96),Z470,Z470⟩,⟨Z1336,(R (R Z5093 u38 38) u102 102),Z1336,Z1336⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R Z6847 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z565,(R Z4532 u96 96),Z565,Z565⟩,⟨(R u93 Z1487 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z6194,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,(R Z7311 u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R (R Z7409 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4618 u38 38) u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5306,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z159,Z4032,(R Z7547 u108 108),Z159⟩,⟨(R Z983 u84 84),(R (R Z4817 u38 38) u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1829,(R Z5457 u96 96),Z1829,Z1829⟩,⟨(R u103 Z2833 103),(R Z6414 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4219 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1196 u88 88),Z4978,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2183 u108 108),(R (R (R Z5708 u38 38) u96 96) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3093 124),(R Z6630 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z502,Z4402,Z502,Z502⟩,⟨Z1369,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R u45 Z2383 45),Z6062,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R (R Z7021 u64 64) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4736,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5341 u84 84) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z189,(R Z4078 u96 96),(R (R Z7717 u64 64) u108 108),Z189⟩,⟨(R u24 Z1001 24),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1867 u99 99),(R (R Z5512 u38 38) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2939 113),Z6494,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4260 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1213 24),(R (R Z5028 u38 38) u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5796 u38 38) u102 102),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6696,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4466,Z529,Z529⟩,⟨Z1408,(R Z5195 u84 84),Z1408,Z1408⟩,⟨Z2435,Z6096,Z2435,Z2435⟩,⟨Z3560,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7466 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z776,Z4761,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5368 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z6336 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z249,Z4122,(R Z7797 u108 108),Z249⟩,⟨(R u93 Z1083 93),Z4904,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,(R (R Z5553 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2999,Z6538,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),(R Z4290 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2266 u60 60),Z5978,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3324,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z551,Z4512,Z551,Z551⟩,⟨(R Z1437 u60 60),(R (R Z5226 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2493 49),(R Z6144 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3620,(R Z7291 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3993,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z927,(R (R Z4788 u84 84) u96 96),Z927,Z927⟩,⟨(R Z1763 u102 102),(R Z5420 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6374 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4164,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1146,Z4932,Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z5610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z6580 u99 99),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z476,Z4341,Z476,Z476⟩,⟨Z1346,Z5101,Z1346,Z1346⟩,⟨(R u109 Z2324 109),Z6016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,(R Z6856 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z573,(R (R Z4556 u38 38) u102 102),Z573,Z573⟩,⟨(R u93 Z1491 93),(R Z5258 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3703,(R Z7323 u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R (R Z7417 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4651,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5317 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R Z6266 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,Z4054,Z7582,Z164⟩,⟨Z988,(R Z4827 u96 96),Z988,Z988⟩,⟨Z1833,(R (R Z5464 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6424 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4230,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1200,(R Z4991 u96 96),Z1200,Z1200⟩,⟨Z2187,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2187,Z2187⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6640 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z507,(R Z4426 u96 96),Z507,Z507⟩,⟨Z1382,(R (R Z5148 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u45 Z2395 45),Z6070,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z722,(R Z4740 u96 96),Z722,Z722⟩,⟨(R u93 Z1591 93),(R Z5346 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4086 u38 38) u102 102),Z7742,(R Z193 u84 84)⟩,⟨Z1005,(R (R Z4859 u38 38) u102 102),Z1005,Z1005⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨(R u62 Z2953 62),(R Z6506 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4264 u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5059,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2241 u99 99),Z5842,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3258,(R (R Z6733 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z536,(R Z4472 u96 96),Z536,Z536⟩,⟨Z1412,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1412,Z1412⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6110 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3581,(R (R Z7200 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4771,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u38 38),(R Z5376 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2687 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z268,Z4134,(R Z7824 u108 108),Z268⟩,⟨(R u24 Z1107 24),Z4909,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2061 103),Z5571,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3016,Z6546,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,(R Z5082 u84 84),Z1311,Z1311⟩,⟨(R (R u45 Z2312 45) u61 61),Z5990,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3333,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z557,(R (R (R Z4518 u38 38) u96 96) u102 102),Z557,Z557⟩,⟨(R u124 Z1449 124),Z5234,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2500 49),Z6172,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3637,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,Z7498,(R u1 Z102 1)⟩,⟨(R Z931 u84 84),(R Z4793 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,Z5430,Z1789,Z1789⟩,⟨(R (R Z2783 u102 102) u120 120),Z6384,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z305,Z4188,Z305,Z305⟩,⟨(R u24 Z1151 24),(R (R Z4941 u84 84) u96 96),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2140,Z5638,Z2140,Z2140⟩,⟨Z3038,(R Z6590 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z486,Z4366,Z486,Z486⟩,⟨Z1350,Z5108,Z1350,Z1350⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨Z3427,(R Z6867 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z580,Z4586,Z580,Z580⟩,⟨(R u93 Z1495 93),(R Z5267 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3722,(R Z7376 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4670,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R Z5328 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6276,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,Z4062,(R Z7614 u108 108),Z172⟩,⟨Z993,Z4837,Z993,Z993⟩,⟨Z1837,(R (R Z5474 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6432,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4250,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5002 u96 96),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2197,(R Z5733 u96 96),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6656,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z511,(R (R Z4435 u38 38) u102 102),Z511,Z511⟩,⟨Z1388,(R (R Z5160 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3498,(R (R Z7173 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R (R Z7456 u16 16) u80 80) u99 99),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4750,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5353 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4095,(R Z7762 u64 64),(R u1 Z206 1)⟩,⟨Z1009,Z4867,Z1009,Z1009⟩,⟨(R u103 Z2006 103),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2970 u60 60),Z6516,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,(R (R Z4270 u84 84) u96 96),Z392,Z392⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5064 u38 38) u102 102),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2247,Z5962,Z2247,Z2247⟩,⟨(R u124 Z3296 124),(R Z6770 u99 99),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z542,(R (R Z4480 u38 38) u102 102),Z542,Z542⟩,⟨Z1416,(R Z5207 u84 84),Z1416,Z1416⟩,⟨Z2469,Z6118,Z2469,Z2469⟩,⟨Z3591,Z7212,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R (R Z7474 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4775 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1752,Z1752⟩,⟨(R u113 Z2713 113),Z6350,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4144,Z281,Z281⟩,⟨Z1128,Z4920,Z1128,Z1128⟩,⟨(R (R Z2082 u102 102) u120 120),Z5588,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3022 u60 60),Z6558,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1323,Z5089,Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z5998,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R Z6838 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4526 u96 96),Z561,Z561⟩,⟨(R (R u29 Z1483 29) u61 61),Z5242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R (R Z7305 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4014 u38 38) u102 102),(R Z7522 u99 99),(R u65 Z116 65)⟩,⟨Z941,(R Z4802 u96 96),Z941,Z941⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),Z4200,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,(R Z4947 u84 84),Z1167,Z1167⟩,⟨Z2156,(R Z5658 u96 96),Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R (R Z6598 u64 64) u99 99),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z492,Z4376,Z492,Z492⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6034,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3451,(R Z6877 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4595 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5279 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3730,(R (R Z7400 u16 16) u80 80),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R (R Z7405 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z599,(R (R Z4602 u38 38) u102 102),Z599,Z599⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5297,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z139 u99 99),Z4026,(R Z7537 u99 99),(R Z139 u99 99)⟩,⟨Z962,Z4813,Z962,Z962⟩,⟨Z1826,Z5449,Z1826,Z1826⟩,⟨(R u103 Z2830 103),Z6408,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z332,(R Z4211 u96 96),Z332,Z332⟩,⟨Z1193,(R Z4968 u96 96),Z1193,Z1193⟩,⟨Z2179,(R (R Z5679 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u124 Z3087 124),Z6612,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z499,(R (R Z4385 u38 38) u102 102),Z499,Z499⟩,⟨Z1360,Z5131,Z1360,Z1360⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4733,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5334 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z6294 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z182,Z4074,(R (R Z7704 u64 64) u99 99),Z182⟩,⟨Z998,Z4843,Z998,Z998⟩,⟨Z1863,Z5493,Z1863,Z1863⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R Z4256 u84 84),Z357,Z357⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5014,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2212,(R (R Z5756 u38 38) u102 102),Z2212,Z2212⟩,⟨Z3211,(R Z6672 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z522,Z4448,Z522,Z522⟩,⟨Z1400,Z5186,Z1400,Z1400⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3517,(R (R Z7192 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7462 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),(R Z4757 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5363 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R (R Z6328 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4118,(R (R Z7790 u64 64) u99 99),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4884,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2027 103),(R (R Z5542 u38 38) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2987 124),(R Z6532 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4280 u38 38) u84 84) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),(R Z5074 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2257,(R (R Z5972 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3320,(R (R Z6782 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z547,Z4494,Z547,Z547⟩,⟨Z1425,Z5221,Z1425,Z1425⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6134 u99 99),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3615,(R Z7265 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3987 u84 84),(R (R Z7484 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z907,(R Z4785 u84 84),Z907,Z907⟩,⟨(R Z1760 u102 102),(R Z5407 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6364,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4155 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),(R (R Z4928 u38 38) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5603 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R (R Z6574 u99 99) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z471,(R Z4327 u96 96),Z471,Z471⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R (R Z6849 u99 99) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z567,(R Z4551 u96 96),Z567,Z567⟩,⟨(R u93 Z1488 93),Z5252,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3665,(R Z7313 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z9 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4619 u38 38) u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),(R Z5313 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),(R Z6258 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z161,Z4046,(R Z7550 u108 108),Z161⟩,⟨(R Z984 u84 84),Z4819,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,(R Z5458 u96 96),Z1830,Z1830⟩,⟨(R Z2835 u120 120),(R Z6416 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4220 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1197 u88 88),(R Z4980 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2184 u108 108),(R Z5710 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3096 124),(R Z6632 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z503,Z4420,Z503,Z503⟩,⟨Z1370,(R Z5141 u96 96),Z1370,Z1370⟩,⟨(R u45 Z2385 45),Z6064,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,(R (R Z7068 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R (R Z7447 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4737,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5342 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4079 u96 96),(R Z7726 u64 64),(R Z190 u84 84)⟩,⟨(R u24 Z1002 24),(R Z4852 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5516,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2942,Z6496,Z2942,Z2942⟩⟩,⟨⟨(R u24 Z365 24),(R Z4261 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5036,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2238 u108 108),(R (R Z5801 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6710 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4467,Z531,Z531⟩,⟨Z1409,(R Z5196 u84 84),Z1409,Z1409⟩,⟨Z2440,(R Z6098 u64 64),Z2440,Z2440⟩,⟨Z3566,(R (R Z7196 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5372 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z6338 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z255,Z4124,(R (R Z7802 u64 64) u108 108),Z255⟩,⟨Z1091,(R Z4905 u84 84),Z1091,Z1091⟩,⟨(R u56 Z2047 56),(R (R Z5554 u38 38) u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,Z6540,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),(R Z4292 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R Z5078 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2268 u60 60),Z5980,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3325,(R (R Z6787 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z554,(R Z4515 u96 96),Z554,Z554⟩,⟨(R Z1439 u60 60),Z5228,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u49 Z2496 49),Z6146,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3632,(R (R Z7293 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3996,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z928,(R Z4789 u84 84),Z928,Z928⟩,⟨(R Z1786 u39 39),(R (R Z5422 u38 38) u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 Z2752 62),(R Z6376 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z299 u102 102),Z4168,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1147 u88 88),Z4936,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),Z5611,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3033 124),(R Z6584 u99 99),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z477,Z4342,Z477,Z477⟩,⟨Z1347,Z5103,Z1347,Z1347⟩,⟨(R u109 Z2325 109),Z6018,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,Z6857,Z3385,Z3385⟩⟩,⟨⟨Z574,Z4564,Z574,Z574⟩,⟨(R u93 Z1492 93),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6206 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,(R Z7331 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R (R Z7421 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4652,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R Z6268 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z4055,Z7585,Z165⟩,⟨(R u24 Z990 24),(R (R Z4829 u38 38) u102 102),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1834,Z5466,Z1834,Z1834⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6426,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z343,Z4231,Z343,Z343⟩,⟨(R u24 Z1202 24),(R (R Z4993 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2188 u108 108),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6644 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z508,(R Z4428 u96 96),Z508,Z508⟩,⟨Z1383,Z5150,Z1383,Z1383⟩,⟨(R u45 Z2398 45),(R Z6074 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3493,Z7082,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R (R (R Z7453 u16 16) u80 80) u99 99),(R u65 Z34 65)⟩,⟨Z724,Z4741,Z724,Z724⟩,⟨(R u93 Z1592 93),(R Z5347 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,(R (R Z4087 u38 38) u102 102),(R Z7748 u108 108),Z194⟩,⟨(R u24 Z1006 24),Z4861,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5526,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u62 Z2963 62),(R Z6508 u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z380,(R Z4265 u84 84),Z380,Z380⟩,⟨(R u24 Z1218 24),Z5061,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2243,Z5856,Z2243,Z2243⟩,⟨Z3260,(R (R Z6749 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z538,Z4475,Z538,Z538⟩,⟨Z1413,(R Z5201 u84 84),Z1413,Z1413⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6112 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3582,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4772,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),(R Z5377 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2693 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4136,(R (R Z7826 u64 64) u108 108),(R Z270 u38 38)⟩,⟨(R u24 Z1108 24),(R Z4910 u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2063 103),Z5572,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3018,Z6548,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4312 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R Z5083 u84 84),Z1317,Z1317⟩,⟨(R u109 Z2313 109),Z5992,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z6805 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z558,(R (R (R Z4519 u38 38) u96 96) u102 102),Z558,Z558⟩,⟨(R u124 Z1455 124),Z5235,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2502 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3639,(R (R Z7301 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R Z7500 u64 64),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R Z4798 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,(R Z5432 u96 96),Z1818,Z1818⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6386,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z308,(R Z4190 u84 84),Z308,Z308⟩,⟨(R u24 Z1154 24),(R Z4942 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2150,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2150,Z2150⟩,⟨Z3043,(R Z6592 u99 99),Z3043,Z3043⟩⟩,⟨⟨Z488,Z4370,Z488,Z488⟩,⟨Z1352,Z5109,Z1352,Z1352⟩,⟨(R u45 Z2330 45),(R Z6026 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3430,(R (R Z6868 u64 64) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z581,Z4587,Z581,Z581⟩,⟨(R u93 Z1496 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z6216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3725,(R (R Z7382 u64 64) u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R Z7438 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4690,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5329 u84 84) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z4063,(R (R Z7617 u64 64) u108 108),Z174⟩,⟨(R u24 Z994 24),(R Z4838 u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1838,(R (R Z5475 u38 38) u102 102),Z1838,Z1838⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6434,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z347,Z4251,Z347,Z347⟩,⟨(R u24 Z1206 24),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2198,(R Z5737 u96 96),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6658,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R (R Z4436 u38 38) u102 102),Z512,Z512⟩,⟨Z1391,(R (R Z5164 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u109 Z2412 109),Z6082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,Z7175,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R (R Z7458 u16 16) u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4751,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u96 96),(R (R (R Z5354 u38 38) u84 84) u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2605 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4096,(R (R Z7777 u99 99) u108 108),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),(R (R Z4869 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2013 103),(R Z5535 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2975 124),Z6518,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4272 u84 84) u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨Z2249,Z5964,Z2249,Z2249⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z6772 u108 108),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z543,Z4486,Z543,Z543⟩,⟨Z1418,Z5208,Z1418,Z1418⟩,⟨Z2475,Z6126,Z2475,Z2475⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R (R Z7477 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z883,Z4777,Z883,Z883⟩,⟨Z1753,(R (R (R Z5385 u38 38) u84 84) u102 102),Z1753,Z1753⟩,⟨(R u113 Z2719 113),Z6352,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,(R Z4146 u96 96),Z284,Z284⟩,⟨Z1138,(R Z4921 u84 84),Z1138,Z1138⟩,⟨Z2083,(R (R Z5589 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z3023 u60 60),Z6560,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z460,Z4322,Z460,Z460⟩,⟨Z1327,Z5090,Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z6000,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,Z6840,Z3353,Z3353⟩⟩,⟨⟨Z562,(R Z4527 u96 96),Z562,Z562⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4015 u38 38) u102 102),(R Z7524 u108 108),(R u65 Z117 65)⟩,⟨Z953,Z4803,Z953,Z953⟩,⟨Z1822,(R Z5443 u96 96),Z1822,Z1822⟩,⟨(R u56 Z2796 56),Z6394,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z328,Z4202,Z328,Z328⟩,⟨Z1186,(R Z4951 u84 84),Z1186,Z1186⟩,⟨Z2158,(R Z5662 u96 96),Z2158,Z2158⟩,⟨(R u124 Z3080 124),(R Z6602 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z495,(R Z4377 u96 96),Z495,Z495⟩,⟨Z1356,Z5122,Z1356,Z1356⟩,⟨(R u45 Z2336 45),Z6038,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,(R Z6882 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4596 u38 38) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R (R Z5280 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3733,(R (R Z7401 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R (R Z7406 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z605,(R (R Z4603 u38 38) u102 102),Z605,Z605⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z6244,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z4027,(R (R Z7538 u64 64) u99 99),Z141⟩,⟨Z979,Z4814,Z979,Z979⟩,⟨Z1827,Z5453,Z1827,Z1827⟩,⟨Z2831,Z6410,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z333 103),(R Z4212 u96 96),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1194,(R (R Z4970 u38 38) u102 102),Z1194,Z1194⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R u124 Z3089 124),Z6618,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z500,(R (R Z4387 u38 38) u102 102),Z500,Z500⟩,⟨Z1363,Z5133,Z1363,Z1363⟩,⟨(R (R Z2381 u102 102) u126 126),Z6052,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3462,(R (R Z6944 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3842,(R (R (R Z7444 u16 16) u80 80) u99 99),(R u65 Z26 65)⟩,⟨Z714,Z4734,Z714,Z714⟩,⟨(R u29 Z1565 29),(R Z5335 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z185,Z4075,(R Z7705 u108 108),Z185⟩,⟨Z999,Z4848,Z999,Z999⟩,⟨(R (R Z1865 u99 99) u108 108),Z5494,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2928 113),(R Z6446 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4257 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5015,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2231,(R (R Z5760 u38 38) u102 102),Z2231,Z2231⟩,⟨(R (R Z3232 u61 61) u64 64),Z6676,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z524,Z4450,Z524,Z524⟩,⟨Z1406,(R Z5193 u84 84),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6092,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3524,(R (R (R Z7193 u16 16) u80 80) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R (R Z7463 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4758,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5364 u38 38) u84 84) u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2647 56),(R (R Z6330 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z244,Z4119,(R (R Z7795 u64 64) u99 99),Z244⟩,⟨(R u93 Z1077 93),Z4888,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5544,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u124 Z2988 124),(R Z6534 u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4286 u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R Z5075 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2260,Z5974,Z2260,Z2260⟩,⟨Z3321,(R (R Z6783 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z548,Z4496,Z548,Z548⟩,⟨Z1427,Z5223,Z1427,Z1427⟩,⟨(R u49 Z2490 49),(R Z6136 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R (R Z7277 u64 64) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3988 u84 84),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z908,(R Z4786 u84 84),Z908,Z908⟩,⟨(R Z1761 u102 102),(R Z5411 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2743 62),(R Z6366 u99 99),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4156 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),Z4930,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5607 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R (R Z6576 u99 99) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z472,(R (R Z4334 u38 38) u102 102),Z472,Z472⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z6851 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z568,(R Z4552 u96 96),Z568,Z568⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6198 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3668,Z7314,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R (R Z7412 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z615 u108 108),(R (R Z4620 u38 38) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5314 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2549 113),(R Z6260 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z162,Z4048,(R (R Z7551 u64 64) u108 108),Z162⟩,⟨(R Z985 u84 84),Z4825,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,(R Z5459 u96 96),Z1831,Z1831⟩,⟨(R u56 Z2841 56),Z6418,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z340,Z4226,Z340,Z340⟩,⟨(R Z1198 u88 88),Z4981,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u108 108),(R Z5711 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6636 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z504,Z4422,Z504,Z504⟩,⟨Z1380,(R Z5142 u96 96),Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R Z6066 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3850,(R (R Z7450 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z4738,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5343 u38 38) u84 84) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4080 u96 96),(R (R Z7740 u64 64) u99 99),(R Z191 u84 84)⟩,⟨Z1003,(R Z4854 u96 96),Z1003,Z1003⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5521 u96 96),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2946,(R Z6498 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z366,(R Z4262 u84 84),Z366,Z366⟩,⟨(R u24 Z1215 24),(R Z5057 u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5802 u38 38) u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3237 u61 61),(R Z6712 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z532,(R Z4469 u96 96),Z532,Z532⟩,⟨Z1410,(R (R Z5197 u84 84) u96 96),Z1410,Z1410⟩,⟨(R Z2456 u64 64),Z6106,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,(R (R Z7197 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4768 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5373 u38 38) u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6340 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z261,(R Z4128 u84 84),(R Z7818 u108 108),Z261⟩,⟨Z1095,Z4907,Z1095,Z1095⟩,⟨Z2048,(R (R Z5558 u38 38) u102 102),Z2048,Z2048⟩,⟨Z3012,(R Z6542 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4294 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5079 u38 38) u84 84) u102 102),Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z6788 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z555,(R Z4516 u96 96),Z555,Z555⟩,⟨Z1442,Z5229,Z1442,Z1442⟩,⟨(R u49 Z2497 49),Z6154,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3633,(R (R Z7296 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,Z7490,(R u1 Z100 1)⟩,⟨Z929,(R (R (R Z4790 u38 38) u84 84) u102 102),Z929,Z929⟩,⟨(R Z1787 u39 39),Z5424,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6378,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨Z1148,(R Z4938 u84 84),Z1148,Z1148⟩,⟨Z2133,(R (R Z5619 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u124 Z3034 124),(R Z6586 u99 99),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4343,Z478,Z478⟩,⟨Z1348,(R Z5104 u96 96),Z1348,Z1348⟩,⟨(R u109 Z2326 109),Z6020,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z6863 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z575,Z4568,Z575,Z575⟩,⟨(R u93 Z1493 93),(R Z5261 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6208 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3716,(R Z7361 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4654,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5322 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z166,(R Z4058 u84 84),(R Z7587 u64 64),Z166⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨Z1835,Z5467,Z1835,Z1835⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6428,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4232,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1203 24),Z4996,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2189,Z2189⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6648 u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1384,(R (R Z5158 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u109 Z2409 109),(R Z6076 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7088 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3856,(R (R (R (R Z7454 u16 16) u80 80) u99 99) u108 108),Z35⟩,⟨(R Z745 u16 16),(R (R Z4742 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5351 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4088 u38 38) u102 102),(R (R Z7753 u64 64) u108 108),(R u1 Z195 1)⟩,⟨(R u24 Z1007 24),Z4862,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5527,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2964 62),Z6510,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z383,(R Z4266 u84 84),Z383,Z383⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5062 u96 96),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2244,Z5954,Z2244,Z2244⟩,⟨Z3261,(R Z6763 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z539,Z4476,Z539,Z539⟩,⟨Z1414,(R Z5202 u84 84),Z1414,Z1414⟩,⟨(R (R Z2460 u16 16) u64 64),Z6114,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3585,Z7202,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4773 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5381 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2694 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z275,Z4138,(R (R Z7831 u64 64) u108 108),Z275⟩,⟨(R u24 Z1111 24),Z4911,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2065 103),Z5576,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3019,Z6552,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z452 65),Z4314,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,(R Z5087 u84 84),Z1321,Z1321⟩,⟨(R u109 Z2314 109),(R Z5994 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z6809 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z559,(R (R (R Z4520 u38 38) u96 96) u102 102),Z559,Z559⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5236 u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u49 Z2504 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3641,(R (R Z7302 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R Z7515 u108 108),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4799,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R (R Z5434 u38 38) u102 102),Z1819,Z1819⟩,⟨(R (R Z2785 u102 102) u126 126),Z6388,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z314,Z4194,Z314,Z314⟩,⟨(R u24 Z1155 24),(R (R (R Z4943 u38 38) u84 84) u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2151,(R Z5656 u96 96),Z2151,Z2151⟩,⟨Z3044,(R Z6594 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z489,Z4372,Z489,Z489⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6028 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,Z6869,Z3433,Z3433⟩⟩,⟨⟨Z585,Z4588,Z585,Z585⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z6218,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3726,(R Z7387 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R Z7439 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4691,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5330 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6282,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z4068,(R Z7622 u64 64),Z176⟩,⟨(R u24 Z995 24),Z4839,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1856,(R (R Z5476 u38 38) u102 102),Z1856,Z1856⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6436,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨(R u24 Z1207 24),(R Z5005 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2199,(R Z5742 u96 96),Z2199,Z2199⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6660,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,Z4442,Z513,Z513⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3501,(R (R Z7188 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R (R Z7459 u16 16) u80 80) u99 99),(R u1 Z39 1)⟩,⟨Z767,Z4754,Z767,Z767⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5357 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4099,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R (R Z4870 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5536 u96 96),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u124 Z2976 124),Z6520,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4274 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),Z5068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2251,Z5966,Z2251,Z2251⟩,⟨Z3317,(R Z6778 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z544,Z4487,Z544,Z544⟩,⟨Z1419,(R (R Z5213 u38 38) u102 102),Z1419,Z1419⟩,⟨(R (R Z2483 u80 80) u108 108),Z6128,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3596,Z7224,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z894,Z4779,Z894,Z894⟩,⟨Z1754,(R (R (R Z5389 u38 38) u84 84) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2720 113),Z6358,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,(R Z4148 u96 96),Z285,Z285⟩,⟨Z1139,Z4923,Z1139,Z1139⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3024 u60 60),Z6564,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z465,Z4324,Z465,Z465⟩,⟨Z1328,(R Z5091 u96 96),Z1328,Z1328⟩,⟨(R u109 Z2318 109),(R Z6002 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3355,(R Z6841 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z563,(R Z4528 u96 96),Z563,Z563⟩,⟨(R u93 Z1485 93),(R Z5247 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,Z7307,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4016 u38 38) u102 102),(R Z7530 u64 64),(R u65 Z125 65)⟩,⟨Z954,(R (R Z4804 u38 38) u102 102),Z954,Z954⟩,⟨Z1823,(R (R Z5445 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u103 Z2827 103),Z6396,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z329,Z4203,Z329,Z329⟩,⟨Z1187,(R Z4955 u96 96),Z1187,Z1187⟩,⟨Z2159,Z5666,Z2159,Z2159⟩,⟨(R u124 Z3082 124),(R Z6604 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z496,(R Z4378 u96 96),Z496,Z496⟩,⟨Z1357,Z5126,Z1357,Z1357⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6042 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3454,(R (R Z6886 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4598 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5284 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3735,(R (R (R Z7402 u16 16) u80 80) u99 99),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R (R Z7408 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z612 u80 80),(R (R Z4604 u38 38) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5302,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z158,Z4028,(R Z7546 u108 108),Z158⟩,⟨Z980,(R Z4815 u96 96),Z980,Z980⟩,⟨Z1828,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1828,Z1828⟩,⟨(R u103 Z2832 103),Z6412,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z334,Z4216,Z334,Z334⟩,⟨(R Z1195 u88 88),Z4972,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,Z5701,Z2182,Z2182⟩,⟨(R u124 Z3091 124),Z6620,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z501,Z4399,Z501,Z501⟩,⟨Z1368,Z5137,Z1368,Z1368⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨Z3463,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3843,(R (R Z7445 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z715,(R Z4735 u84 84),Z715,Z715⟩,⟨(R u29 Z1566 29),(R Z5339 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4076,(R Z7713 u108 108),(R Z188 u84 84)⟩,⟨(R u24 Z1000 24),(R Z4849 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5498,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z360,(R Z4258 u84 84),Z360,Z360⟩,⟨(R u24 Z1212 24),(R (R Z5023 u38 38) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5768,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6680,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4452,Z525,Z525⟩,⟨Z1407,(R Z5194 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2424 109),Z6094,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3525,(R (R Z7194 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7465 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R (R Z4759 u38 38) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5367 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2652 u60 60),(R (R Z6334 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,Z4120,(R (R Z7796 u64 64) u99 99),Z247⟩,⟨(R u93 Z1082 93),Z4897,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5552 u38 38) u102 102),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2997 u126 126),(R Z6536 u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z406,(R Z4288 u84 84),Z406,Z406⟩,⟨(R u93 Z1292 93),(R Z5076 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2263 u60 60),Z5976,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3323,(R (R (R Z6784 u16 16) u80 80) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨Z1430,(R Z5224 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2492 49),Z6138,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3619,Z7280,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R (R Z7486 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z926,(R Z4787 u84 84),Z926,Z926⟩,⟨Z1762,Z5419,Z1762,Z1762⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6368 u99 99),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4162,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),Z4931,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5608 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R Z6578 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z475,(R (R Z4336 u38 38) u102 102),Z475,Z475⟩,⟨Z1345,Z5097,Z1345,Z1345⟩,⟨(R u109 Z2323 109),Z6014,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R (R Z6855 u64 64) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z569,(R (R Z4553 u38 38) u102 102),Z569,Z569⟩,⟨(R u93 Z1490 93),Z5257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6200 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3670,Z7318,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z14 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4650,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5316 u84 84) u96 96),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2550 113),Z6262,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z163,Z4050,(R Z7556 u64 64),Z163⟩,⟨(R Z986 u84 84),Z4826,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,(R Z5463 u96 96),Z1832,Z1832⟩,⟨(R u56 Z2843 56),(R Z6422 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 Z341 103),Z4227,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1199 u88 88),(R (R Z4982 u38 38) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2186 u108 108),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6638 u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z506,Z4424,Z506,Z506⟩,⟨Z1381,(R Z5147 u96 96),Z1381,Z1381⟩,⟨(R u45 Z2394 45),(R Z6068 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3489,(R (R Z7080 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3852,(R (R Z7451 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4739,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5345 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4084,(R Z7741 u108 108),(R Z192 u84 84)⟩,⟨Z1004,(R Z4858 u96 96),Z1004,Z1004⟩,⟨(R Z1870 u108 108),(R (R Z5523 u38 38) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2952 62),(R Z6500 u99 99),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4263 u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5058,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5806 u38 38) u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3242,(R (R Z6716 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z534,(R Z4471 u96 96),Z534,Z534⟩,⟨Z1411,(R Z5198 u84 84),Z1411,Z1411⟩,⟨(R Z2457 u16 16),Z6108,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3575,(R (R Z7199 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4770,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5375 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z264,Z4130,(R (R Z7822 u64 64) u108 108),Z264⟩,⟨Z1105,Z4908,Z1105,Z1105⟩,⟨(R u56 Z2050 56),Z5566,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3015,(R Z6544 u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z441 65),(R Z4296 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z5081 u84 84),Z1307,Z1307⟩,⟨(R u45 Z2302 45),Z5988,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R Z6791 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z556,(R (R (R Z4517 u38 38) u96 96) u102 102),Z556,Z556⟩,⟨(R u124 Z1443 124),Z5230,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2498 49),Z6156,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3635,(R (R (R Z7298 u16 16) u80 80) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3999,(R Z7494 u108 108),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),(R Z4792 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1788 u39 39),Z5425,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6382,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z302,Z4186,Z302,Z302⟩,⟨(R u24 Z1149 24),(R Z4939 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2136,(R (R Z5624 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u124 Z3035 124),(R Z6588 u99 99),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z483,Z4347,Z483,Z483⟩,⟨Z1349,(R (R Z5106 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u109 Z2328 109),Z6022,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z6864 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨(R u93 Z1494 93),(R Z5262 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,(R (R Z7369 u64 64) u99 99),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R (R (R Z7435 u16 16) u80 80) u99 99),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4656,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5326 u84 84),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z167,(R Z4060 u84 84),(R Z7596 u64 64),Z167⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨Z1836,Z5472,Z1836,Z1836⟩,⟨(R u56 Z2852 56),Z6430,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4236,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1204 24),Z5001,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2193,(R Z5732 u96 96),Z2193,Z2193⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6650 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z510,(R (R Z4434 u38 38) u102 102),Z510,Z510⟩,⟨Z1385,(R (R Z5159 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,(R (R Z7157 u64 64) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,(R (R (R Z7455 u16 16) u80 80) u99 99),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4744,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4094,(R Z7758 u64 64),(R u1 Z200 1)⟩,⟨(R u24 Z1008 24),Z4863,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2965 62),Z6512,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z386,(R Z4268 u84 84),Z386,Z386⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5063,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2246,Z5958,Z2246,Z2246⟩,⟨Z3263,Z6766,Z3263,Z3263⟩⟩,⟨⟨Z541,(R (R Z4479 u38 38) u102 102),Z541,Z541⟩,⟨Z1415,(R Z5203 u84 84),Z1415,Z1415⟩,⟨(R (R Z2461 u16 16) u64 64),Z6116,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3589,(R Z7208 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3938 u38 38) u102 102),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),(R (R (R Z5383 u38 38) u84 84) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4142,(R (R Z7832 u64 64) u108 108),Z276⟩,⟨Z1114,(R (R Z4912 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2074,(R Z5587 u96 96),Z2074,Z2074⟩,⟨(R Z3020 u60 60),Z6554,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z455,Z4317,Z455,Z455⟩,⟨Z1322,Z5088,Z1322,Z1322⟩,⟨(R u109 Z2315 109),(R Z5996 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z6817 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z560,(R Z4525 u96 96),Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R Z7304 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4006 u96 96),(R Z7521 u64 64),(R u65 Z115 65)⟩,⟨Z936,Z4801,Z936,Z936⟩,⟨Z1820,Z5436,Z1820,Z1820⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6390,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z321,Z4197,Z321,Z321⟩,⟨(R u24 Z1158 24),(R Z4946 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2152,(R Z5657 u96 96),Z2152,Z2152⟩,⟨Z3051,(R Z6596 u99 99),Z3051,Z3051⟩⟩,⟨⟨Z491,Z4374,Z491,Z491⟩,⟨Z1354,Z5114,Z1354,Z1354⟩,⟨(R u45 Z2333 45),Z6030,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R Z6873 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4594 u38 38) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5278 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3729,(R (R Z7398 u16 16) u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R (R Z7440 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z671,Z4706,Z671,Z671⟩,⟨(R u29 Z1556 29),(R (R (R Z5331 u38 38) u84 84) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z4070,(R Z7631 u64 64),Z178⟩,⟨(R u24 Z996 24),(R (R Z4840 u38 38) u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1857,(R (R Z5480 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u49 Z2895 49),Z6438,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,(R Z4253 u84 84),Z354,Z354⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5006 u96 96),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2205,(R (R Z5754 u38 38) u102 102),Z2205,Z2205⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6664,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z518,Z4446,Z518,Z518⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3505,(R (R Z7189 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),(R u1 Z40 1)⟩,⟨Z768,Z4755,Z768,Z768⟩,⟨Z1659,(R Z5358 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4100,(R Z7782 u99 99),(R u65 Z227 65)⟩,⟨Z1065,(R (R Z4871 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5537 u96 96),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2982,Z6524,Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R Z4276 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1278,Z5072,Z1278,Z1278⟩,⟨Z2253,Z5968,Z2253,Z2253⟩,⟨Z3318,(R (R Z6779 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z545,Z4488,Z545,Z545⟩,⟨Z1421,Z5215,Z1421,Z1421⟩,⟨(R (R Z2484 u80 80) u108 108),Z6130,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3613,Z7245,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3980,(R (R Z7481 u16 16) u80 80),Z87⟩,⟨Z904,Z4783,Z904,Z904⟩,⟨Z1758,(R Z5402 u84 84),Z1758,Z1758⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z287,Z4152,Z287,Z287⟩,⟨Z1140,(R Z4926 u96 96),Z1140,Z1140⟩,⟨Z2107,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2107,Z2107⟩,⟨(R u124 Z3026 124),(R Z6570 u99 99),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z466,(R Z4325 u96 96),Z466,Z466⟩,⟨Z1330,Z5092,Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R Z6004 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,Z6842,Z3357,Z3357⟩⟩,⟨⟨Z564,(R Z4531 u96 96),Z564,Z564⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z6192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,Z7309,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R (R Z7532 u99 99) u108 108),(R u65 Z126 65)⟩,⟨Z959,Z4806,Z959,Z959⟩,⟨Z1824,Z5447,Z1824,Z1824⟩,⟨Z2828,(R Z6398 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z330 103),Z4206,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,(R (R Z4957 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2170,(R (R Z5673 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u124 Z3083 124),Z6606,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z497,(R Z4380 u96 96),Z497,Z497⟩,⟨Z1358,(R Z5127 u96 96),Z1358,Z1358⟩,⟨(R u109 Z2356 109),Z6046,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z6932 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z593,(R (R Z4599 u38 38) u102 102),Z593,Z593⟩,⟨(R u29 Z1502 29),Z5292,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3739,(R (R Z7403 u16 16) u80 80),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30810 ok30810)
