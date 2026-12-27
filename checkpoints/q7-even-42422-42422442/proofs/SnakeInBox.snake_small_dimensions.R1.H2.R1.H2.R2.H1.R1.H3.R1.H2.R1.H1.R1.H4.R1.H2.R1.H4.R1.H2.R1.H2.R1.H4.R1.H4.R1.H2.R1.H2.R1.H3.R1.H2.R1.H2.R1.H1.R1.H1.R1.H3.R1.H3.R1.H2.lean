import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s18088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080119860) (lf 57349) (lf 57349)) (lf 1098981675319574676) (lf 7986798631) (lf 3293511)) (node (node (lf 5167489035) (lf 139651667968076) (lf 5167489035) (lf 5167489035)) (lf 680003) (lf 8855504637150434525356) (lf 918841537910636588)) (node (node (lf 1288081174635470870) (lf 16845930564) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 184724396580940) (lf 1103514964915290292) (lf 963865983540641822)) (node (node (lf 15570641060) (lf 747687704002871332) (lf 15570641060) (lf 15570641060)) (lf 2056403) (lf 3293443) (lf 1144006672785342504))) (node (node (node (lf 872488965) (lf 918834384642506806) (lf 872488965) (lf 872488965)) (lf 1107986125593821334) (lf 1621353597059760168) (lf 3490145)) (node (node (lf 11745222791) (lf 16644964464) (lf 11745222791) (lf 11745222791)) (lf 8412670172895966150788) (lf 1144046262788374758) (lf 100066497396790)) (node (node (lf 99517413531813) (lf 16846340214) (lf 99517413531813) (lf 99517413531813)) (lf 48933972254741) (lf 136905775440055) (lf 112155286831134)) (node (node (lf 1351139264859291684) (lf 127554489745446) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 193520556818512) (lf 3277077) (lf 963864884029161516))) (node (node (node (lf 882795696851353733) (lf 8855401025763917086774) (lf 882795696851353733) (lf 882795696851353733)) (lf 1564827) (lf 136905372803241) (lf 3162487)) (node (node (lf 3556941829) (lf 16845045768) (lf 3556941829) (lf 3556941829)) (lf 15570878660) (lf 141303419347177) (lf 14227767363)) (node (node (lf 56628540203047) (lf 138004279394392) (lf 56628540203047) (lf 56628540203047)) (lf 65426915254343) (lf 1153058410315284712) (lf 16107044894)) (node (node (lf 131403384971431) (lf 127557308317776) (lf 131403384971431) (lf 131403384971431)) (lf 1990851) (lf 3309863) (lf 9371909854331165917228))) (node (node (node (lf 13356032135) (lf 17046683712) (lf 13356032135) (lf 13356032135)) (lf 4228309023) (lf 7584194661) (lf 3539327)) (node (node (lf 10256777044238822162438) (lf 137998776074262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 112713566560397) (lf 2007157) (lf 819747494782369822)) (node (node (lf 1384489) (lf 15570108424) (lf 1384489) (lf 1384489)) (lf 1549291054346977364) (lf 141304358953199) (lf 783718700582027304)) (node (lf 16308920467) (lf 15638241445) (lf 3391803) (lf 112161863598126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351521964084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 31339772796951) (lf 15638257863) (lf 3244369)) (node (node (lf 9887797121270128132100) (lf 1144026463994642508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1728707) (lf 1957999) (lf 136350984929315)) (node (node (lf 352291) (lf 16846028880) (lf 352291) (lf 352291)) (lf 16174948557) (lf 69826975260727) (lf 1144009971319816222)) (node (node (lf 7181033515) (lf 108862657576996) (lf 7181033515) (lf 7181033515)) (lf 9224371956932425629850) (lf 3547567) (lf 95669054717996))) (node (node (node (lf 1409392645) (lf 1080963973643763766) (lf 1409392645) (lf 1409392645)) (lf 35737953558569) (lf 16175145191) (lf 3228003)) (node (node (lf 13959807116) (lf 136353669709908) (lf 13959807116) (lf 13959807116)) (lf 1468229558381068294) (lf 1144046262788341934) (lf 136351656992822)) (node (node (lf 125906229469349) (lf 138001997414456) (lf 125906229469349) (lf 125906229469349)) (lf 117112149942421) (lf 135805995245751) (lf 6442975262)) (node (node (lf 130303739076749) (lf 1044926379995103270) (lf 130303739076749) (lf 130303739076749)) (lf 1892581) (lf 3391773) (lf 1144008871808335916))) (node (node (node (lf 2617319431) (lf 13690830912) (lf 2617319431) (lf 2617319431)) (lf 2056371) (lf 1925227) (lf 3219847)) (node (node (lf 14295408787) (lf 1130484879725854732) (lf 14295408787) (lf 14295408787)) (lf 15772262603) (lf 1153054011731837160) (lf 786499)) (node (node (lf 100617059377319) (lf 140754334613612) (lf 100617059377319) (lf 100617059377319)) (lf 135804116164807) (lf 140754200477928) (lf 1080980466318344222)) (node (node (lf 855780147877691534) (lf 2097240) (lf 855780147877691534) (lf 855780147877691534)) (lf 7852597349) (lf 3244331) (lf 98967723868206))) (node (node (node (lf 1188972292462395396) (lf 1144030862041055296) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8523341855) (lf 7315693645) (lf 548894)) (node (node (lf 14429642887) (lf 11007123492) (lf 14429642887) (lf 14429642887)) (lf 130306155323533) (lf 7852433461) (lf 92365419511838)) (node (node (lf 31338833174537) (lf 127550328864776) (lf 31338833174537) (lf 31338833174537)) (lf 778315) (lf 9445881521099197104318) (lf 819747497601056808)) (node (lf 64324987412501) (lf 16443547845) (lf 3408193) (lf 11677728814)))) (node (node (node (node (lf 1597573) (lf 1117004869854134324) (lf 1597573) (lf 1597573)) (lf 65424633258007) (lf 16040911015) (lf 3342681)) (node (node (lf 13758472325) (lf 139652204838996) (lf 13758472325) (lf 13758472325)) (lf 11953940565910645915652) (lf 69826438291503) (lf 95663954444323)) (node (node (lf 1400995) (lf 16846225512) (lf 1400995) (lf 1400995)) (lf 14295916691) (lf 13798732086115580952630) (lf 1144013269854748702)) (node (node (lf 15772000427) (lf 129753378816036) (lf 15772000427) (lf 15772000427)) (lf 6510338135) (lf 3260681) (lf 819749694476828716))) (node (node (node (lf 4630683653) (lf 7822338321638029361206) (lf 4630683653) (lf 4630683653)) (lf 172627486720042) (lf 15638257833) (lf 3211625)) (node (node (lf 12013707411) (lf 9372026971011221946454) (lf 12013707411) (lf 12013707411)) (lf 14430036103) (lf 62129856946257) (lf 1335360)) (node (node (lf 6641602578041397330052) (lf 936856485035114564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1098999269653364932) (lf 9372063017957968363734) (lf 963882476215304222)) (node (node (lf 1062952877763674252) (lf 15570108472) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1876131) (lf 3522845) (lf 116559775957036))) (node (node (node (lf 2617434119) (lf 1080976068271767616) (lf 2617434119) (lf 2617434119)) (lf 9224227824150015983770) (lf 15906726091) (lf 3441021)) (node (node (lf 14295670933) (lf 10403037198) (lf 14295670933) (lf 14295670933)) (lf 1679437) (lf 1153054011597586640) (lf 963886881576763476)) (node (node (lf 127005875314855) (lf 90165859352584) (lf 127005875314855) (lf 127005875314855)) (lf 135804116066455) (lf 2056427) (lf 136353803845662)) (node (node (lf 1071961176664227982) (lf 130857722298476) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7315693637) (lf 3457325) (lf 819750796135940142))) (node (node (node (lf 2885787659) (lf 1144031961552699456) (lf 2885787659) (lf 2885787659)) (lf 175926223028280) (lf 132507057873069) (lf 783718697226534947)) (node (node (lf 1228948) (lf 137999849816102) (lf 1228948) (lf 1228948)) (lf 8707854109071898132676) (lf 134706483601589) (lf 11543085086)) (node (node (lf 57728185999397) (lf 90170020102166) (lf 57728185999397) (lf 57728185999397)) (lf 1810635) (lf 17249059064) (lf 7822338313941447966760)) (node (lf 11363446580124630417428) (lf 7449944167) (lf 3547567) (lf 954858784957300782)))) (node (node (node (node (lf 1204363) (lf 963869282746941492) (lf 1204363) (lf 1204363)) (lf 135801968320663) (lf 1908841) (lf 3539291)) (node (node (lf 25840603750411) (lf 139652339056726) (lf 25840603750411) (lf 25840603750411)) (lf 15369674949) (lf 132507192058031) (lf 1080962877555081268)) (node (node (lf 55528894308389) (lf 16846274670) (lf 55528894308389) (lf 55528894308389)) (lf 8929188018558074372242) (lf 140204444672231) (lf 963870381587218462)) (node (node (lf 1417261) (lf 17181212708) (lf 1417261) (lf 1417261)) (lf 6376054815) (lf 3162383) (lf 9371765739143089799212))) (node (node (node (lf 13221601413) (lf 16644489270) (lf 13221601413) (lf 13221601413)) (lf 1548443) (lf 16712016101) (lf 3408241)) (node (node (lf 7748434236364146507923) (lf 1269768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15638077639) (lf 1657386792527921232) (lf 13691805772)) (node (node (lf 8412526040113556504708) (lf 1130534361507938372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9003002017000365523092) (lf 141303956300021) (lf 1144026463994478622)) (node (node (lf 61026049777679) (lf 17181474884) (lf 61026049777679) (lf 61026049777679)) (lf 1892515) (lf 3195173) (lf 954857685445673004))) (node (node (node (lf 11208351879) (lf 14362001472) (lf 11208351879) (lf 11208351879)) (lf 4362592303) (lf 1941613) (lf 3359103)) (node (node (lf 47830836371475) (lf 16845537300) (lf 47830836371475) (lf 47830836371475)) (lf 59928820162573) (lf 16443662547) (lf 136353670520916)) (node (node (lf 8486322024707362447522) (lf 91265370996744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1108003719927611542) (lf 25502318700) (lf 136355548889118)) (node (node (lf 12148170899) (lf 17181884534) (lf 12148170899) (lf 12148170899)) (lf 6778560549) (lf 3359031) (lf 11677466670))) (node (node (node (lf 13624270987) (lf 116561923440716) (lf 13624270987) (lf 13624270987)) (lf 21475369016) (lf 132507057627309) (lf 954870334661230632)) (node (node (lf 2326540) (lf 1130538757541249062) (lf 2326540) (lf 2326540)) (lf 8707854107422429315212) (lf 134705544077493) (lf 819750793317302302)) (node (node (lf 128104447402149) (lf 10067050518) (lf 128104447402149) (lf 128104447402149)) (lf 1827019) (lf 3187075) (lf 16644374568)) (node (lf 103915996881045) (lf 7986864231) (lf 3293509) (lf 1080959575597514798))))) (node (node (node (node (node (lf 90117) (lf 954862082686713908) (lf 90117) (lf 90117)) (lf 1098977826827436180) (lf 6912794663) (lf 3293515)) (node (node (lf 3020005381) (lf 7896161338824648720460) (lf 3020005381) (lf 3020005381)) (lf 1614019) (lf 1080994218401956012) (lf 11544059948)) (node (node (lf 1288081174635470862) (lf 13288824902) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 184725470322764) (lf 1117027413064843444) (lf 95663954444318)) (node (node (lf 1400875) (lf 8707610890496253411364) (lf 1400875) (lf 1400875)) (lf 1728667) (lf 3350935) (lf 1144050656069271592))) (node (node (node (lf 1409359877) (lf 12214337590) (lf 1409359877) (lf 1409359877)) (lf 1107989974220062870) (lf 1621357445551800360) (lf 3514795)) (node (node (lf 95667109314694) (lf 17047683198) (lf 95667109314694) (lf 95667109314694)) (lf 1630279) (lf 9372026984762366017710) (lf 963877534855512118)) (node (node (lf 95119098552453) (lf 2097307) (lf 95119098552453) (lf 95119098552453)) (lf 64327403610133) (lf 136905775308983) (lf 524318)) (node (node (lf 1351139264859291660) (lf 17181229094) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 843877) (lf 3277079) (lf 94564442964012))) (node (node (node (lf 1105927) (lf 9371909859828724056118) (lf 1105927) (lf 1105927)) (lf 2056383) (lf 16175145129) (lf 3252619)) (node (node (lf 5704687637) (lf 138004682096648) (lf 5704687637) (lf 5704687637)) (lf 15570960582) (lf 132507057856721) (lf 14228676692)) (node (node (lf 56628003266567) (lf 138004547862616) (lf 56628003266567) (lf 56628003266567)) (lf 48934106488855) (lf 1153058410315284712) (lf 2031646)) (node (node (lf 105015105872015) (lf 129756331606096) (lf 105015105872015) (lf 105015105872015)) (lf 1990819) (lf 3326247) (lf 1080958476085887020))) (node (node (node (lf 1188972292462395396) (lf 116554675683392) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8523341879) (lf 7584194637) (lf 95660598911006)) (node (node (lf 12282159251) (lf 1130512368188047382) (lf 12282159251) (lf 12282159251)) (lf 130305886871693) (lf 7852679253) (lf 918826688060915742)) (node (node (lf 31338833174565) (lf 15972810760) (lf 31338833174565) (lf 31338833174565)) (lf 189121973370964) (lf 9445881521099734106334) (lf 9371729708147047514152)) (node (lf 1482805) (lf 16443613413) (lf 3522875) (lf 918829987938271278)))) (node (node (node (node (lf 1106053) (lf 1144013269854847028) (lf 1106053) (lf 1106053)) (lf 31339772698647) (lf 15638257831) (lf 3211609)) (node (node (lf 11610988683) (lf 117661971955796) (lf 11610988683) (lf 11610988683)) (lf 1613893) (lf 62129856897071) (lf 810743601377476654)) (node (node (lf 417827) (lf 1269848) (lf 417827) (lf 417827)) (lf 1974481) (lf 69826975162455) (lf 918833285130780702)) (node (node (lf 90068884478223274941366282) (lf 114360215797796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832804045) (lf 3178761) (lf 7822203208151649861676))) (node (node (node (lf 2483134469) (lf 136351656181814) (lf 2483134469) (lf 2483134469)) (lf 35737953542185) (lf 132506789404841) (lf 3260771)) (node (node (lf 1543675923) (lf 9372026969911710318676) (lf 1543675923) (lf 1543675923)) (lf 12027736550504384708614) (lf 1144045712696983726) (lf 136352529563702)) (node (node (lf 125905424130181) (lf 16845045816) (lf 125905424130181) (lf 125905424130181)) (lf 134705007206597) (lf 140204310323415) (lf 16643522590)) (node (node (lf 846771849111306380) (lf 13288128568) (lf 846771849111306380) (lf 846771849111306380)) (lf 1925349) (lf 3440925) (lf 112161729380396))) (node (node (node (lf 4764803079) (lf 954875276826345536) (lf 4764803079) (lf 4764803079)) (lf 1400987) (lf 7449976939) (lf 3375485)) (node (node (lf 117110136283283) (lf 10403020812) (lf 117110136283283) (lf 117110136283283)) (lf 13758980235) (lf 1085498367919587536) (lf 1597536)) (node (node (lf 96218610196615) (lf 747680004065902600) (lf 96218610196615) (lf 96218610196615)) (lf 118211661586583) (lf 140754200461544) (lf 136353669611550)) (node (node (lf 1071961176664260774) (lf 129757942218856) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7047258181) (lf 3309867) (lf 810743596881182766))) (node (node (node (lf 145138219294726) (lf 117654187327552) (lf 145138219294726) (lf 145138219294726)) (lf 12819292335) (lf 7315693613) (lf 1597470)) (node (node (lf 14429905047) (lf 16845668388) (lf 14429905047) (lf 14429905047)) (lf 130306960629957) (lf 13724904574675183108148) (lf 1144006672784883742)) (node (node (lf 57728185999399) (lf 90169349013516) (lf 57728185999399) (lf 57728185999399)) (lf 190221820510282) (lf 9408965512754617893054) (lf 11274813480)) (node (lf 31339638464533) (lf 16443547813) (lf 3473729) (lf 16644423726)))) (node (node (node (node (lf 1138823) (lf 12080382004) (lf 1138823) (lf 1138823)) (lf 65424633159703) (lf 16577781959) (lf 3359067)) (node (node (lf 13758734477) (lf 14362083414) (lf 13758734477) (lf 13758734477)) (lf 14295867589) (lf 140203907735787) (lf 819754099167117364)) (node (node (lf 1466531) (lf 15838961772) (lf 1466531) (lf 1466531)) (lf 16309215443) (lf 140204444672243) (lf 918834384642424862)) (node (node (lf 11745452171) (lf 130852890460196) (lf 11745452171) (lf 11745452171)) (lf 8523620447) (lf 3293449) (lf 7822239236948668891180))) (node (node (node (lf 4630814725) (lf 918834385984782390) (lf 4630814725) (lf 4630814725)) (lf 1564861) (lf 136905372803301) (lf 3309929)) (node (node (lf 14161191059) (lf 139654620758112) (lf 14161191059) (lf 14161191059)) (lf 1035945575395639430) (lf 62129856913489) (lf 116553870213155)) (node (node (lf 8412526040113757855906) (lf 1130517868833275972) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 990909030104334484) (lf 9372063017957968363702) (lf 112156629106718)) (node (node (lf 1062952877763625100) (lf 15972810808) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1925351) (lf 3359007) (lf 117659287601196))) (node (node (node (lf 4764917767) (lf 136353132675136) (lf 4764917767) (lf 4764917767)) (lf 12685058221) (lf 15906726059) (lf 3473789)) (node (node (lf 117110136283269) (lf 16845488142) (lf 117110136283269) (lf 117110136283269)) (lf 59928820162635) (lf 7986913395) (lf 116561319559252)) (node (node (lf 100617059360903) (lf 1062939679260966920) (lf 100617059360903) (lf 100617059360903)) (lf 1108007568553951430) (lf 25502318700) (lf 1144031961552699422)) (node (node (lf 3691421747) (lf 17181802604) (lf 3691421747) (lf 3691421747)) (lf 7315693605) (lf 3359023) (lf 8855256906177794457646))) (node (node (node (lf 5033287691) (lf 16643784768) (lf 5033287691) (lf 5033287691)) (lf 175926223028280) (lf 130307900154029) (lf 810740295393411107)) (node (node (lf 1269907) (lf 1130512369261789222) (lf 1269907) (lf 1269907)) (lf 8117504253868195217548) (lf 136905641205973) (lf 954857684640038942)) (node (node (lf 57727112224777) (lf 7305658333195195957270) (lf 57727112224777) (lf 57727112224777)) (lf 2056413) (lf 17249059056) (lf 918826689403387944)) (node (lf 11363716797751741530132) (lf 7986815079) (lf 3178821) (lf 8855392014166615818286)))) (node (node (node (node (lf 1597579) (lf 136351522226228) (lf 1597579) (lf 1597579)) (lf 855784546461073558) (lf 1621357445551800420) (lf 3318163)) (node (node (lf 25840603750407) (lf 16107044960) (lf 25840603750407) (lf 25840603750407)) (lf 14295801989) (lf 140203907735727) (lf 136351522775092)) (node (node (lf 88253503491431971867082756) (lf 16375832692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1744981) (lf 140204444672215) (lf 100062001020958)) (node (node (lf 59926403964941) (lf 1062939679261130788) (lf 59926403964941) (lf 59926403964941)) (lf 8523603999) (lf 3244303) (lf 918828887084367916))) (node (node (node (lf 11074183301) (lf 954863183003811894) (lf 11074183301) (lf 11074183301)) (lf 2056381) (lf 136904835899561) (lf 3482023)) (node (node (lf 1220629) (lf 2056200) (lf 1220629) (lf 1220629)) (lf 15638077637) (lf 132507192107241) (lf 954875276826345507)) (node (node (lf 1368103) (lf 140754334285892) (lf 1368103) (lf 1368103)) (lf 1098999269653250196) (lf 136905775554793) (lf 14227767326)) (node (node (lf 11142328842320922066958) (lf 13288276038) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1990891) (lf 3309861) (lf 8855392013067104190508))) (node (node (node (lf 13355835527) (lf 786496) (lf 13355835527) (lf 13355835527)) (lf 4362592287) (lf 7584194667) (lf 3383707)) (node (node (lf 30238650327047) (lf 1130494776001740822) (lf 30238650327047) (lf 30238650327047)) (lf 59928551661581) (lf 16443662515) (lf 136353804738646)) (node (node (lf 8486285992611741450374) (lf 1062940778772611080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553853078) (lf 2089087) (lf 139654620758046)) (node (node (lf 16308936883) (lf 140753863868472) (lf 16308936883) (lf 16308936883)) (lf 15906709733) (lf 3277113) (lf 954858784151830574))) (node (node (node (lf 7453250302387237781643) (lf 117661435084876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 565315) (lf 130307497500845) (lf 92365419511843)) (node (node (lf 52228882882575) (lf 1269816) (lf 52228882882575) (lf 52228882882575)) (lf 8707854109071898083468) (lf 1117027414004498644) (lf 95661806960670)) (node (node (lf 11342758052) (lf 135249997512726) (lf 11342758052) (lf 11342758052)) (lf 2056415) (lf 3227907) (lf 963862685677174824)) (node (lf 134702322458773) (lf 7449927751) (lf 3342661) (lf 9372026949020989390894))))) (node (node (node (node (node (lf 155653) (lf 98962489475124) (lf 155653) (lf 155653)) (lf 1098981675319459988) (lf 16040927463) (lf 3490125)) (node (node (lf 5167489029) (lf 954875277631717452) (lf 5167489029) (lf 5167489029)) (lf 1630403) (lf 1067481769849749676) (lf 954857684640038947)) (node (node (lf 303139) (lf 16845946950) (lf 303139) (lf 303139)) (lf 16174948557) (lf 2023543) (lf 1080959575597105182)) (node (node (lf 3154485291) (lf 11006312484) (lf 3154485291) (lf 3154485291)) (lf 2056395) (lf 3416479) (lf 783720897457799212))) (node (node (node (lf 2483101701) (lf 954863182198341686) (lf 2483101701) (lf 2483101701)) (lf 35737953558581) (lf 1621357445551783976) (lf 3539297)) (node (node (lf 1171597) (lf 8855401042256591503444) (lf 1171597) (lf 1171597)) (lf 56630687883271) (lf 1080995317913796782) (lf 100062001020963)) (node (node (lf 125905692598437) (lf 2097403) (lf 125905692598437) (lf 125905692598437)) (lf 64327135043605) (lf 140204310421719) (lf 116553870213150)) (node (node (lf 103915460010125) (lf 91265371144230) (lf 103915460010125) (lf 103915460010125)) (lf 942183) (lf 3326231) (lf 1080958476085624876))) (node (node (node (lf 1006706695) (lf 136351656443958) (lf 1006706695) (lf 1006706695)) (lf 1466539) (lf 16712016041) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 138005219033096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 15570960580) (lf 141303419347153) (lf 14362894422)) (node (node (lf 88859811084653856798556166) (lf 138005219033176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 65426915254295) (lf 140754200477940) (lf 17046683678)) (node (node (lf 131404458746023) (lf 130855843250256) (lf 131404458746023) (lf 131404458746023)) (lf 8929278100447367282850) (lf 3457321) (lf 136350985355308))) (node (node (node (lf 145136138895364) (lf 1080980466318344256) (lf 145136138895364) (lf 145136138895364)) (lf 4228243487) (lf 7584194605) (lf 98966985670686)) (node (node (lf 14429642899) (lf 137998776336406) (lf 14429642899) (lf 14429642899)) (lf 130306155323589) (lf 7852679221) (lf 11274616862)) (node (node (lf 22542605918217) (lf 2097160) (lf 22542605918217) (lf 22542605918217)) (lf 189122443157590) (lf 9445881521099734106302) (lf 810740298346299432)) (node (lf 64325255864371) (lf 15906676933) (lf 3350935) (lf 1117004869451481134)))) (node (node (node (node (lf 1204357) (lf 112162266251316) (lf 1204357) (lf 1204357)) (lf 65424767508519) (lf 16577847527) (lf 3277145)) (node (node (lf 13758472331) (lf 14227865684) (lf 13758472331) (lf 13758472331)) (lf 11953868503918561476612) (lf 69826572574767) (lf 819750793317302307)) (node (node (lf 1351843) (lf 2056280) (lf 1351843) (lf 1351843)) (lf 14430150867) (lf 69826975031351) (lf 12080021534)) (node (node (lf 11745468587) (lf 11006574628) (lf 11745468587) (lf 11745468587)) (lf 14832795852) (lf 3211529) (lf 783720899605282860))) (node (node (node (lf 4630618117) (lf 1144014369366474806) (lf 4630618117) (lf 4630618117)) (lf 1405154423445291048) (lf 16712016103) (lf 3309923)) (node (node (lf 3422724115) (lf 1144050659022061652) (lf 3422724115) (lf 3422724115)) (lf 12027736550504384708614) (lf 1974385) (lf 112155286855744)) (node (node (lf 99517413499013) (lf 138005219033144) (lf 99517413499013) (lf 99517413499013)) (lf 121510330671253) (lf 140204310323383) (lf 139646432968734)) (node (node (lf 1062952877763674276) (lf 13959299128) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1990885) (lf 3473693) (lf 7822338316140471222316))) (node (node (node (lf 1543626759) (lf 963882476215304256) (lf 1543626759) (lf 1543626759)) (lf 2056363) (lf 7315742795) (lf 3391869)) (node (node (lf 12147925125) (lf 16845471756) (lf 12147925125) (lf 12147925125)) (lf 15772246155) (lf 1153054011731837136) (lf 2031811)) (node (node (lf 127005338443943) (lf 891795194289242120) (lf 127005338443943) (lf 127005338443943)) (lf 135804653068487) (lf 2089211) (lf 1144030862041055262)) (node (node (lf 1071952929991475342) (lf 130857453863016) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7047258149) (lf 3375405) (lf 7527091332868290822190))) (node (node (node (lf 145138219294724) (lf 1080981565829988416) (lf 145138219294724) (lf 145138219294724)) (lf 17114325175) (lf 7315497005) (lf 16644333598)) (node (node (lf 963870385950048390) (lf 11141341222) (lf 963870385950048390) (lf 963870385950048390)) (lf 121509793800333) (lf 136905641320661) (lf 783720896249823262)) (node (node (lf 57727112241161) (lf 90169483231246) (lf 57727112241161) (lf 57727112241161)) (lf 1827037) (lf 141304358969585) (lf 92365419708456)) (node (lf 64325255864357) (lf 15369543845) (lf 3506497) (lf 139649654702126)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 93694038668630720082395158) (lf 16577781927) (lf 3391835)) (node (node (lf 918828891447050372) (lf 131955757547606) (lf 918828891447050372) (lf 918828891447050372)) (lf 15369609413) (lf 132507192090799) (lf 98966985769012)) (node (node (lf 1351717) (lf 16846258284) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 136905775538391) (lf 12214255646)) (node (node (lf 15772016811) (lf 134151425392676) (lf 15772016811) (lf 15772016811)) (lf 6510338079) (lf 3326217) (lf 819749696624312364))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 1548467) (lf 16175145189) (lf 3342697)) (node (node (lf 12013723795) (lf 137998641561608) (lf 12013723795) (lf 12013723795)) (lf 14027382981) (lf 62129722695761) (lf 117653516058659)) (node (node (lf 8412490009117514285188) (lf 107762542116932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1098999269653364884) (lf 9150697582724241866934) (lf 1080976068271767582)) (node (node (lf 1433647) (lf 16509747256) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3408159) (lf 11543511084))) (node (node (node (lf 4765048839) (lf 1144026463994478656) (lf 4765048839) (lf 4765048839)) (lf 12685050028) (lf 16040943819) (lf 3506557)) (node (node (lf 1237015) (lf 1130494775867523092) (lf 1237015) (lf 1237015)) (lf 59928551710733) (lf 7986896947) (lf 1080980471888609364)) (node (node (lf 127005875364007) (lf 11140382728) (lf 127005875364007) (lf 127005875364007)) (lf 999917328870719638) (lf 3113076) (lf 16643784734)) (node (node (lf 92487031301390908245950482) (lf 17181818990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7852564549) (lf 3277107) (lf 1116992774823395374))) (node (node (node (lf 13624254603) (lf 1144046255204073536) (lf 13624254603) (lf 13624254603)) (lf 175926223028280) (lf 132507057823949) (lf 810740296400142376)) (node (node (lf 1269899) (lf 137999850078246) (lf 1269899) (lf 1269899)) (lf 8707800064226900869260) (lf 136905641205941) (lf 94564442800158)) (node (node (lf 57728185999369) (lf 10066788374) (lf 57728185999369) (lf 57728185999369)) (lf 1810587) (lf 17249009904) (lf 11275075624)) (node (lf 99517816152213) (lf 7047274567) (lf 3195205) (lf 9371900848231422787630)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144013269855109172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220161190) (lf 13282160193960349040680) (lf 3375457)) (node (node (lf 1215997189164187654) (lf 2031712) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 125908377247941) (lf 140203773485231) (lf 1144013272338382900)) (node (node (lf 88255274378863047984037892) (lf 16846323828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 64327135158293) (lf 140204444672183) (lf 136351656099870)) (node (node (lf 59926403915789) (lf 1044925280483475492) (lf 59926403915789) (lf 59926403915789)) (lf 17114587351) (lf 3178773) (lf 11543248940))) (node (node (node (lf 13221666949) (lf 8855392018564662329398) (lf 13221666949) (lf 13221666949)) (lf 1564851) (lf 15638241449) (lf 3195253)) (node (node (lf 3556941843) (lf 16844783624) (lf 3556941843) (lf 3556941843)) (lf 127557309087940) (lf 132507192107217) (lf 954875284275494988)) (node (node (lf 30239724216359) (lf 138001997561926) (lf 30239724216359) (lf 30239724216359)) (lf 1761367) (lf 141303956300009) (lf 14362001438)) (node (node (lf 11142328850567594819598) (lf 135253218738246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1925315) (lf 3326245) (lf 9371900847131911159852))) (node (node (node (lf 11208417415) (lf 16107044928) (lf 11208417415) (lf 11208417415)) (lf 8523358271) (lf 7315742797) (lf 3408255)) (node (node (lf 47830836371463) (lf 10403102742) (lf 47830836371463) (lf 47830836371463)) (lf 12249124497688531386436) (lf 16577880275) (lf 139654621323390)) (node (node (lf 8486322021408760414342) (lf 458760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076798001593970114710) (lf 1720444884563509310) (lf 774711501327269928)) (node (node (lf 12282388627) (lf 936856480538820676) (lf 12282388627) (lf 12282388627)) (lf 16443580645) (lf 3309881) (lf 95663954591790))) (node (node (node (lf 1155085) (lf 13690994764) (lf 1155085) (lf 1155085)) (lf 581699) (lf 1080994218402152652) (lf 819749701120606252)) (node (node (lf 1288063580368977934) (lf 2056248) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1712209) (lf 1117027414004498612) (lf 11677319198)) (node (node (lf 127554691580068) (lf 17181098006) (lf 127554691580068) (lf 127554691580068)) (lf 1826971) (lf 3260675) (lf 9371909852132142661672)) (node (lf 846776247694688404) (lf 7449927719) (lf 3162439) (lf 819754094670823476))))) (node (node (node (node (node (lf 155655) (lf 1080962874132135988) (lf 155655) (lf 155655)) (lf 1499191) (lf 16577798375) (lf 3178833)) (node (node (lf 5167751181) (lf 1080976068271931468) (lf 5167751181) (lf 5167751181)) (lf 1663171) (lf 1080994217999302828) (lf 94564442800163)) (node (node (lf 319523) (lf 13959913552) (lf 319523) (lf 319523)) (lf 1712333) (lf 69826975260759) (lf 136351119163422)) (node (node (lf 3154468875) (lf 107763145932836) (lf 3154468875) (lf 3154468875)) (lf 1663131) (lf 3514795) (lf 7527055302971760164908))) (node (node (node (lf 4630585349) (lf 100062001102902) (lf 4630585349) (lf 4630585349)) (lf 31339772813353) (lf 136905372803303) (lf 3162467)) (node (node (lf 1712271) (lf 1117010369559838804) (lf 1712271) (lf 1712271)) (lf 1468220762288046086) (lf 1144046262788374702) (lf 1080963977066709046)) (node (node (lf 99517145063557) (lf 138001863180344) (lf 99517145063557) (lf 99517145063557)) (lf 134704470319301) (lf 140204310421687) (lf 117653516058654)) (node (node (lf 130304812884133) (lf 1062940778772758566) (lf 130304812884133) (lf 130304812884133)) (lf 106994141370981130044981282) (lf 3375389) (lf 136350985093164))) (node (node (node (lf 1543577607) (lf 1144014369366736950) (lf 1543577607) (lf 1543577607)) (lf 1466523) (lf 9150666052579048063144) (lf 3187075)) (node (node (lf 12147925139) (lf 17181925384) (lf 12147925139) (lf 12147925139)) (lf 12175328511995280900106) (lf 141303419314385) (lf 786467)) (node (node (lf 88859811120682653817520134) (lf 17181925464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 65426780905495) (lf 136905708437736) (lf 116554675683358)) (node (node (lf 131403384938639) (lf 16509747288) (lf 131403384938639) (lf 131403384938639)) (lf 7315726437) (lf 3162411) (lf 1144008871808598060))) (node (node (node (lf 1188972292462395396) (lf 136353669611584) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8523341871) (lf 62129722466349) (lf 112163272884254)) (node (node (lf 12282159239) (lf 1130538756467507222) (lf 12282159239) (lf 12282159239)) (lf 114912724033677) (lf 7852564533) (lf 963862685005709342)) (node (node (lf 57727112241189) (lf 129749620293640) (lf 57727112241189) (lf 57727112241189)) (lf 189122443157588) (lf 9445881521099733975230) (lf 9371756729744811786280)) (node (lf 64324987412517) (lf 15906676901) (lf 3375425) (lf 9371864819434403758126)))) (node (node (node (node (lf 1335429) (lf 918833286473154612) (lf 1335429) (lf 1335429)) (lf 65424767508503) (lf 16040911047) (lf 3293529)) (node (node (lf 11610988677) (lf 16644735060) (lf 11610988677) (lf 11610988677)) (lf 11953940561512599404548) (lf 69826438324271) (lf 954858784151683107)) (node (node (lf 1368227) (lf 15570526312) (lf 1368227) (lf 1368227)) (lf 16309199059) (lf 13798732086116386258998) (lf 98962489376798)) (node (node (lf 11611234443) (lf 127554355527716) (lf 11611234443) (lf 11611234443)) (lf 1826911) (lf 3227913) (lf 810742497369554988))) (node (node (node (lf 2483200005) (lf 112162400469046) (lf 2483200005) (lf 2483200005)) (lf 516139) (lf 136904835915945) (lf 3178857)) (node (node (lf 10134659219) (lf 1144031961552781398) (lf 10134659219) (lf 10134659219)) (lf 15503909063) (lf 62129856946281) (lf 524323)) (node (node (lf 125906229502117) (lf 1130512371275055172) (lf 125906229502117) (lf 125906229502117)) (lf 134704470204565) (lf 140204310192311) (lf 13690830878)) (node (node (lf 1062944631225090188) (lf 720952) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1876163) (lf 3490077) (lf 918828888426643500))) (node (node (node (lf 4764852231) (lf 112156629106752) (lf 4764852231) (lf 4764852231)) (lf 2056347) (lf 16040960235) (lf 3416479)) (node (node (lf 14295408773) (lf 747682759824424974) (lf 14295408773) (lf 14295408773)) (lf 1053954476615417994) (lf 1153054011731804368) (lf 17047249022)) (node (node (lf 100616656707719) (lf 11006148616) (lf 100616656707719) (lf 100616656707719)) (lf 122609976533143) (lf 2056435) (lf 1080981565829988382)) (node (node (lf 1071961176664260750) (lf 17181769832) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852630117) (lf 3391789) (lf 7822239238048180518958))) (node (node (node (lf 1006739467) (lf 136353803845696) (lf 1006739467) (lf 1006739467)) (lf 17114325167) (lf 132507057873101) (lf 774711505823563816)) (node (node (lf 1237141) (lf 16845684774) (lf 1237141) (lf 1237141)) (lf 130305886822541) (lf 136905641320629) (lf 810742494416699422)) (node (node (lf 31338833158153) (lf 90169885884436) (lf 31338833158153) (lf 31338833158153)) (lf 1810643) (lf 141304291852528) (lf 112161460944936)) (node (lf 64325255864341) (lf 1892455) (lf 3522881) (lf 7896161322331974303790)))) (node (node (node (node (lf 1597575) (lf 16644472884) (lf 1597575) (lf 1597575)) (lf 135802505322663) (lf 15503777959) (lf 3490139)) (node (node (lf 1171471) (lf 16644751446) (lf 1171471) (lf 1171471)) (lf 13758931077) (lf 140203907735783) (lf 98962489376803)) (node (node (lf 29140078370853) (lf 15973179502) (lf 29140078370853) (lf 29140078370853)) (lf 16309182611) (lf 136905775538359) (lf 954863182198259742)) (node (node (lf 15771984011) (lf 135250937036836) (lf 15771984011) (lf 15771984011)) (lf 8523604055) (lf 3178765) (lf 8855256905078282829868))) (node (node (node (lf 11074117765) (lf 12214599734) (lf 11074117765) (lf 11074117765)) (lf 1548459) (lf 132506789388457) (lf 3285391)) (node (node (lf 14161207443) (lf 137999849668616) (lf 14161207443) (lf 14161207443)) (lf 15637995717) (lf 1657386792662171752) (lf 13690830883)) (node (node (lf 8412526037914533249156) (lf 138001863344196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1098995421161226388) (lf 9372058511608756486326) (lf 136353132675102)) (node (node (lf 61026049810447) (lf 2097208) (lf 61026049810447) (lf 61026049810447)) (lf 1892547) (lf 3490079) (lf 16644407340))) (node (node (node (lf 10134610055) (lf 14227767360) (lf 10134610055) (lf 10134610055)) (lf 4362592311) (lf 9224444023324234301610) (lf 3539325)) (node (node (lf 30238650327059) (lf 10403086356) (lf 30238650327059) (lf 30238650327059)) (lf 44535388872717) (lf 16577896691) (lf 136353669611555)) (node (node (lf 6715398561535624495238) (lf 891803990382395400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1108007568553951382) (lf 3113068) (lf 139646433230878)) (node (node (lf 12282405043) (lf 17181868148) (lf 12282405043) (lf 12282405043)) (lf 7852564517) (lf 3424565) (lf 9371765740242601426990))) (node (node (node (lf 11476787339) (lf 139654620758080) (lf 11476787339) (lf 11476787339)) (lf 21475369022) (lf 132507057823917) (lf 11275624488)) (node (node (lf 2326548) (lf 1130534359494672422) (lf 2326548) (lf 2326548)) (lf 8707854109071898132620) (lf 136905641074869) (lf 1080958476085461022)) (node (node (lf 10920724715757726105608) (lf 108861718052886) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1827027) (lf 3162371) (lf 131952670539816)) (node (lf 134702322573477) (lf 7047274535) (lf 3260741) (lf 963865984212058158)))) (node (node (node (node (lf 1089541) (lf 1144050656874577972) (lf 1089541) (lf 1089541)) (lf 1107989974220161174) (lf 13282160193960349040680) (lf 3408225)) (node (node (lf 11745222795) (lf 17046683744) (lf 11745222795) (lf 11745222795)) (lf 117111747289221) (lf 140203773452463) (lf 100059853537315)) (node (node (lf 88255274414891845003001860) (lf 16510050422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 64327403610181) (lf 136905775440087) (lf 1144014369366392862)) (node (node (lf 1351104630041640972) (lf 11140530214) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 193520556818520) (lf 3195157) (lf 954857684640202796))) (node (node (node (lf 13221798021) (lf 963870382258569270) (lf 13221798021) (lf 13221798021)) (lf 1564843) (lf 16712081641) (lf 3277173)) (node (node (lf 5704425491) (lf 138001997414408) (lf 5704425491) (lf 5704425491)) (lf 13960265924) (lf 141303419363537) (lf 14227767331)) (node (node (lf 30239724199943) (lf 1130538759688732742) (lf 30239724199943) (lf 30239724199943)) (lf 48934106587159) (lf 141303956283625) (lf 786462)) (node (node (lf 96218744414351) (lf 17181491270) (lf 96218744414351) (lf 96218744414351)) (lf 1925283) (lf 3162407) (lf 963864884700430380))) (node (node (node (lf 13355901063) (lf 2031680) (lf 13355901063) (lf 13355901063)) (lf 4228309039) (lf 7315742765) (lf 3506559)) (node (node (lf 47832447049751) (lf 16845553686) (lf 47832447049751) (lf 47832447049751)) (lf 130305886871749) (lf 9224480056519836713138) (lf 783718697226534942)) (node (node (lf 8486322024707295297670) (lf 13959299080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348821) (lf 1720444884026638398) (lf 7822203205952626606120)) (node (node (lf 16308953267) (lf 1153035866970128452) (lf 16308953267) (lf 16308953267)) (lf 15638241477) (lf 3359035) (lf 1144009971319963694))) (node (node (node (lf 3020005387) (lf 16644669516) (lf 3020005387) (lf 3020005387)) (lf 614467) (lf 1080994218402152620) (lf 918828892922937388)) (node (node (lf 1288081172555022350) (lf 13154607172) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 62128917192781) (lf 1117027414004367540) (lf 954858784151683102)) (node (node (lf 15570641062) (lf 91270471270436) (lf 15570641062) (lf 15570641062)) (lf 1728715) (lf 3285391) (lf 136350716919848)) (node (lf 1098981675319574692) (lf 7986798663) (lf 3260743) (lf 918833285130879028))))))
set_option maxRecDepth 524288 in
private def p18088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1602307c61b0c1d180630d86008b8b18ec2e245d78c8a175a2e4c64f0b9108c632782308bab196c2ea45d98cb617620eac63703a915f6321857c8c13190c30445778c8e15da1d3c62d074d180e31583a68bc318a41d3436b8c320daa2eac61306d5172e30b836a8b9318541b542c78c060b1a118c5e1046107562ea81d48317172c0c5457d8b92062a004c57d001115ee2bd80088aef15dc00445818b020022324c3bb08fd013e027864887a7015454e430f821a27120b8c54f061d00ae1e9802a805f05c401740b981e602e226fc54f09bd158e2a685628acf15342b345698a9a15a20adc10f02b505660878158859f0a1c1674139821a04e209bc10d026d04ce0868132826b043409a4157821e055a150c2830541115e2a88456826304340984a4780ba291a537c26d14dd28ce0308a328367091411f821c835f06bc11b81b2957f00c42d14a0584d628120a3c16b028d2af61ce8a589577113c1e24a47821e086452345a58b4a03822d1c27b0796168a55cc02700d10aae13e82aa863313641c480b706310ca61968328852309ec1484147820e0fdc0a3415f80ba043c10c815e95230f245484ab7804601a2155c34305552ad602d8a389567113c2b084a09563018451a4aaf87c60d36227847c823b04742ca4349869a0d22556c38b0669297e1c98a5e8b33191c2cc4aab8032028a2efc65b0bbe08c2176c34305d92aa622784bb09010a9e13e82a685db09f40b4840305da082c54e4a2d821e28b219dc52304410cde19b836f06752a9602a8aa48b4b16942f2861085db0bb41554aa786fe0de41a941478416051a552c3ff05da01ae083806a953702ac07043b7876e0ee400e42ed95361802170c2ed05c20e221a4c349071119261fd82a88beb19242fa835a95471284547c5130789190602583fe880312ec550415d821e0572036c6470c8101ae2008a8e800301ac000806c9543113c2524a87941a16d2288ca870be9143e28883a50a1d2a7e013835a953b041c20181468b8709f40838403028e0aac103833d0a690ffe13e83ff06820aaa20ec41d0b852a6e30d85c095330f1c210435b84f60f5418f829086b30d641bb835a952f0c341ab463589ae0fa41e245a386420a42109c2130b4510762f2863508392a161ff83470555164e548804b0c6601a4111c61b0b250886110823d044500be082802e8b47041c2d1420d820e08340b58147150a108a2cdc6430b35168e1fb8051028d081631b85a28407081411a8202952b0e4c134855d152727bc0804a2d80c228b2195c51d0655140e0868037026113fe12d8487872a299a241c503075a13fa1d5c4870756120a329c6530ba318ec2e84a9187ea10824e2c3ed02710ca6194838889fb135c27e49c384d6086a08ec5e50c6900ae082802b033a04724e0c9c3138a12bc4e0415f882a057a2f1c2310be2178a187c30f09bd18f6324863c831f04440c7801c9507012c5414a8f841a051a546c01507890aa613e82a88c7f18dc31f4a8b821e10441e24a898952162a2dcc0670b722a1e324858c950b12a43174a8384fa0aa4540c0670bfb17f4323858a89bb0f142a784dd071129fe202844694fb08c42f3865b0bbd193612c82728b0b19342c2861f073d0a3e13d828e94f7191c2fe4a7986ea0e1c1794a77820a047226cc54f09b129d613d83cb051d136626c8388805f07ac1e6802f023d29ce1e5842094cf299c1cf4a7187160a4c1794a6f8a9a0e74297856694db096413b4a6b88da155a534c3a114cf09dc31086230bd929961cf8a63864603da159c05f056529862a685130ace0ddc26f4a5f874229762af8a5b8cb21872159c28506a2104c1594a5984de15aa52bc3cd02390cae1368564864f0c9c195838894ab077c1284a5387160bda528c4f70a8d18360eb821c8aff15fc3068362949f105c526c28501d60aca2b5c54d0ad5176e31b85da8b3f0a0c086803f0039001e00380010b3d17e630d85f88b3f03142cf83628b7b19242dc40b1816209422c1c5830b7901ee07a807a949718dc30644db881e105c0e541f783ee0fac26d85009483006407645b3948216ca524c489039d291e20a815c948b043c0af4a43885a05340bf4a418cb6187251fc0c9019e007251ec18d039d28ee1c5833294730a141594a3794520e8251ac285082e0aca519c10f082e057a518c30d0671168631b85a0944b135c27d459f944a167a517c6490be928b620b815c8b9f193c2e74a2b8c3a0e82514c9fb0c3d289e2fa8a258c92182a2d4c5850b5203da2b2c54d0ac9288e2fa86490c612886227847e8ca3175c3228650943f06340e54a1d876a0eec2504a1b87520eac2504a198b0e195250bc07d08b2284250ac6590c95284e088811304a128460c681b0941f17a4506c64f0b51171e2df82728af315e42e3818a9417048412981aa8c730a1c1448388897318e425c4a098176138419a4a0788ca155a502c1d71407063412982508b7f27ec2f444a98c8e16fa253c4a7076612a2500c6610bdf09cc2c4c5890bdd189e2bc8627074d174e32d85d293ff0c3419a49fd8aae18e631c89fb8c9e19324fcc25b04ee27de08189f58bce27ce32d85b293e3040c4f7c65f0b6f188c2db46598cb619624f6c253035927ae13b89e98cb2196c2f349e7872a1d0a4f2c5ed0b5f03e42c3c5870b5d278e1ca825b0201278645082ff10fd) (ReplayFast.packedGroup 6 0x12c14188ff121600b41a6419d82d201a20bec02b021a08e412581ab077e0f6c0be847e806303cc07a83b6801f00ac00f819d0062058445c890b001e11242058409080e23b4481891f00922b4c3204449917223fc48584c307b6111c15c890300960d36032827b8b1a162c5178a7b153e190448d853b123d003e0ce88ff0062058400f800f002200ac1ed88cb120e29e416b85f904f612ec1a6427b921623fc13d83db06ea091c1c1891702fa111c491853f0a7a246c19884df123e0f5418f835b09a60f141fc86bb0be6112431345f9833a029e20482be806322e4018840500560f6c0078011089e0f1425d890b033a23fc05382b9120600041ffc04b0b1a162c5178a7b153e0ffc48d84d7123d029e48588ff11960dd41c1890714f20b5c310848111ae0104199812306421dc2018c90b033a23fc46588b9014e241c16b862111ae17e40184621803e00ec47486210bf317ec1e8c5950001029e45c891711960ae448180a715aa23420cec02b1196092c11c803f035622e41ed8297056e240c56b8aa9122d05f62608922805705f448988cb033a23fc45c803f11d20a4455b802a852305bc47d419d9196244c0be801f07a217e40ce88e9007622e446b890b052217ec2ca800100ca05840258049008e240c47688dd146a0abc075815c8bf30dd41c3828b05f2232c48982db02fa08e412581b10bf200ec46b828b06ea0e0c33f890a8bf3232c489817d003e22e447482db07a223ec0b7802b0b7617e4147467f86660c843d6466f872a2d1a1d7c40b02b505f611c824b03620e1c079837501ea244c46583af11d206740be82f905061a0c00e417d91d2067407980f50cfe0b6416d890711fe0a0c00e810f11da0aec45c817d02ca19ba1d7c8cb122608e412581b101e603d4086859f075e007447f8161050a0b6c1e8802d12060a3c2fd88b90b2a2d721d7c0f301ea04d408683af00391a0612d82748cff03cc07a867f0d0200725aec04b00cd15fe1a0857f07fd2b1620b806115892d6e04380f896b305240bf4b5781a203c223ac46f08ea0f125aac289050a0d52088c111021e0722069c0d309ee0cda5a9c305052e0b125a8c30d06652d3e0c981ce969b0a0c14382f096970b1415f840914712d261bf837906ad2d1e0818b458b660e7a5a1c393072a1cb2580c2370466052c5804b418a3611042a441d1829605ea0e6c1d1047e073259fc49b0ad12cbe2978b2e967b120c4eb4b3b82922ce60d981ca966f0f8409c456984de15a24f4c9e90ab92cd620a815896670c5405c4b31891a2cb2597c0eb043d2cb6134839b0abd2bee05d8afa9493025c52445cd8bbe17340d0413387ce04ca595c51d0acd07ce27481f2965315b424d832a964f11040c04b2582a6270a591c581074d2c8623b847107892c7e2708554963b09742ae4b1b89d2155258cc12103b207f258ac08f16292c5e246855e962b022c00e4b13824205ea588c37905ed2c3e2e38554961b09cc2df855696170cd42f2c37f05ed0b762f282dc9613034419a41f383e61552583c49b04de072c02c81ce960b0c4405c4b0382ca2682580c0a103912bfe22c855695fb0c341aa4afb89c2080257cc479012606c2329c6530341194613489f10ab907ce32881f295ef09140d64af58a1a1572579c1d30bbd25ce20581588bcb179432a495787d604ca4a6c0d50a0a087a4a5c149039117f61f0813280a317f4028805500a6252a028c5fd12ae01444a645fd808e012402589728807012420180690bfa0ab2059c0b300392bc62018144953b016454e4aab80ae2aac0764ab78b76168e11180008a23008c55b85110b45185602c861495df0fdc539429180460a42576c5e704ed2b161f6803f15892bae01d83eb03f604da574c34f14712b9e1f6803f05412b1e010804500cd07b60bc8ac6823f07b408f4a8987b20a3a1ebc3fd00422a2208fc3d7023d18861ec862095cb0fec0108a8295c703441004ae18592115a56fc1d7043d2b761fe8049151306e40338a8902892b6e02e8ac695b3105c0ad4ad580422b5256bc3fb00960084154cad305512b56022804f15a717f40324ad18aee165c0444acf83ae09ac10f4acd86da0d5a565c25314212b2607280b88b070f8409a41eb80660f6414881eb0bf6160c08f429186420a42563c40b07c22b160ae815b026e281409a4ac387da04da31dc3ed02690aae15583430aff15fc2ff42fb809205b455b42f585ea0dc417d4031806218ea560c47909952a760e38411148918560e386148557014c15549938966264a542c1950789295e19782a0938b288c20d4617881a185a32dc4f70661193e29e89988c8f286c53f4645880a0f6c25d84468c870f6c223463b86420a3231bc3dd080e14ec223463587fe0d042ff8a4b06c918b62078a38828f01440a3462b8baa169a314c0cb0171186e016861a8bb726341a289968b37176c004457b813a166c2bd442586660dfc1794423884a0e8c2114623859601ea310c2d7051d186e16b8a748c33152c26b85488c2f287429846158822056a309c5a10011170e02a85c2863318e418c420d87ee0832176c05505d917c6141863484fb09f45424105820a295a08dc1050235047e082811e851b09ec1464145820e0512156c27d055916c62f885b08b97188c2e546058c4618822f2c6230c0916562f28594858f186c16345818c36)) (q (ReplayFast.packedGroup 6 0x2b4e0ec801c958f13d42a3490387160a4c4818330957711b42ab86550b0e2d6a51bc52d146d2ade0058ab394720b0a554c1cb151a073a551c03905892a165098a8504a12a3e12d82570e352a3602c815c95132d541e24a83887e15b426740fd81be03f2540c12f035d27964f2827494f3283407c4a5b80720a8252bc49f078928de29383c4946b13842a349c584ae171a4d2c5550176138419b494b8936110c265492380fa03e248fc3990205246e12d8102922f1274570491389361322487c58904ed242e22187ac920f037c1cc810092070dfc17848ff81760cda47dc4630aad23b614988dd81a20cda46bc293066d23461e288cb02aa0872467c0bb01ed232e28b8521078922e6114813d13491eb609081808ee3094c097818d03591aee24a849907890676024819c8d0705e456d467f84ce2c5a33cc26d165d19461cd865083ab042c0ea418b8212062a2bcc1090af115f6084857c858f09fc16344c38736130a251c2630945015602a8af08c8b103c574427d80a609f231dc5c70aa5091e1f38246807b0fa401e45f3850a17ca310c03f0c750c3e01f830e8c3709a44f986590736130c080850501aa0d5a2e1c26f093e053450f45bb85fe0e822c1c6570a23162453644c384d2157225eca0d13f603dc57d8554894b05244e144a3872e2bd2240c5170a4211d2200c39b13e61964080820f0ab90ffe1c8839e87fb08a413c43bd80de00a41de43fb873e296c2ae43d784d6252a1bbc36d06ee0e8e27b8b0886fb094c57b81fe869b08fc119847903610ba628d8544855309bc24d856484f714645474247806e06a409c421385be0bac1c441eb87c600aa0a2c3cb138a2a7a01ec03d14ad04b620784a0820b0a4c162403385ca11f200ac0151171007e01983d914ed005e00b8a8c802b0414489814512060054123890b057e007c465802115ca0d3448b891f097610145598922803f244c09681451206012c12380f5003e0bbc04a8199035223a4033858d0b7a29dc1d18a82820b244c09681451206012c00a83db048e03d426182bb11fe041448580271206012c1be8383001e019c1a6858b04f60ffc48f84a914f6101c2e1844711da053c02e83550a6905160f5805b11a20904142812d0be6092c0e488ed0092005420482471226051446583d7042505160f58241050a04b42f9824b00b607244768049002a10244898247003e01a42c584a9028a084e200891683d70a1409685f311da012400a8247122603cc07a800f003a007c15b810d11fe23a41ec80690b1a28bc2de8a8914ee0b44109412d8016003c01a88d7006e23a401c88ff048e23ec0f5890a802b0054487410585d202540cc81a9090223a200ac015020a00e401a824711fe235c05288d1008a14444854105802a0aa4082812d050a17cc12384a31226163451783fa820b04b414285f30552005412380f5012a06641fe81050b76088c251c0670092011405288ce87fb244c07a8095035223a2154c015003e244a096c015048e244c07a890300960fd400f80670b1a088c51785bd0c660aa41fd8095025a107c25683aa87f70b441778a7511fd0aa61238913033206a408288e8803f03d400f42138332025200fc01f004e009447f88e905de06a404a4015802a240c48782130042232a109c3f5048e2a0a0a2c3fd028a06e446840158482003c02d824b00c20724021824712260054109891711da23441eb88ca8427113c20784bd09490056120800f00b6092c03081c900be0054123891311da234448788cb11ba241c1fb802115ba2b1c48b858d0b16088c227840f145e12a4319861b042623fc48f85f112360f2420f84ad094615844914291946e155a123c9131172091c487817511f5091e0b083db052204342fc800f002e091c20382a9089e12ec55186448553245c0b082910bf222e4007862100c2240c1fd8161052217e445c88cb0042003c02182a8848f091c0b082910bf222e4007805d0c41091e12388b908161882123c16107b60a442fc800f001604dc00b88b9021a092c12082470706087c2c1862100b205640e7844f078a13bc26f462191da05a447d4583848e0e0c14881610bf2003c005858307b6005c086844708e20f1426f8aeb01e117e601b85f8852322e414888e88c2723b44748165117117e61f381a9026917ce07980f5021e018400e448187b200cc2dc8a7688930e6c081440380b2028a1e6c06115b10f062e885ea877b184c06243b78a360d4a1c3c34308050dd60758523043d0d6e0bc8446869b012c540864082fb0c7c33c402f80960ab2015c44f1515003e01588cb001e243c48588fb117200840ba80010b1a088c51785bd0c6600bc141828511fe240c1fa8a72805f00bc47f83cb06b62bbc539817d123623b41f783f1123e0f8c26b810f1576245a017c0f301ea167c01788e9003a0f34087842107ee23b20bec3f3084104b61e583cd11fe00fc4744031825a06aa017c03f007a23a401788d6801f00ac1c380f306ea03d4007817d003a0a0c01882f3077a0f6c49184c108f900c646580f501e6003c0be801d050623fc016828512060ef4018802b07b6092c11c84c3069a06ac474848107b20b4414785fb0b2a22e447d804b02de01a21a6c28512060a0c47f890b005a0f0445c834d0096111c0b0817911f623b40ce8aa50b16247c2548a7b0b850d3614289031172) (ReplayFast.packedGroup 6 0x7fa514ca290aa91d463a5835f0ea10fee1c983fa8123024400e462983b218a24fbc1d9159126a612d8276934313c40b8499d84a608024c0c85316b61e9a437c82b120e21ba4b4ca0d16b50f961f28a5a92b309b42938c1e8b6716cc0804951872a2d14080417384b627da0b3c96912a2059c0b9895892a325440b6898092d326744b48165135104be09783dd06f92556622899f134205d44aa4c45988a25840b5895c988b05b40b489b0987b30f443740b983b2031c05c405780ae01645db4ad394262b4c12845bf8b7e09e2621c05701e13106270890f921e155261fc3a10b66040a36fc6df04521be261ec35f10cd292632c89f3031a09ac5244c3b97d22a1c4834a5789da295a61ccb6916b5173612e825b0ead140e23285cc82671884099850305e92bce50689fb01f2155c03e8af2942b28542ab4c3781ce054c1104c35845630d2510c3db144106ce0a481b307ad2f8e02e8a448ed32f8c3b48765044a1db261ac117130930ce1ce8568824f049c0bd44a581c61292618c5bf0c9930be27b8ae2985b05b44d141bd84d606f23e8c7cb044a1f42615c51506260d4a26ec41309b92f761308269108d1f0e0c282308b9f27ec47d41e78b9e08c40f381a08f5f1f0c23187ae8f872f743e149f593ea2f6a614c44102fd309e0d5844f08fb0f9c23e4a978a362a5a612c4450a8d2bce22c81ae84bf097c5794c238a5e2a5a610ca170bd1301e4398c071089307e0ef821c983b05244f7c26b13dd306e0a48c1984d6287a500c25d14010c5e18b84de96c708945b14c178a9e07841284c1593e619645244c13872e224a082c445020927fe07b8555017627fa608cbe914322c6a5fbca0d17ed198632e86610bdf2f942f74c0f8a4615224eac4a713a9303644f87e9091a226a605c1dd043d302632585a701ee07a42aa4c07844a206a602c19b0bbd300e182844309a130061cc88ae973b09b45ce4bff88120f125fec235043d2fee4fa890697f311140bf49ff89c227fa09dc13b012e07225fbc5e9028112960ee84a497eb054c0e4413787c204da0dec9f30cb225341228a48837706f411781ba97e7148c075833b079a0d625f8c3e1035d2fbe22c82f497db28ec1bf8a7089e713cc276840097d70f742804a8d88162a325f4c0c301ed07ce06181f297cf17a45ed4a17941a27ec50b4a4984d22922483c261120d285e07c8a170aad175e20385368b5700fc56141f18b56175c0f84be5941a27ec07b81ef0aa92f8e5f187fd0456209a5f1c2270452201252bc4f3078900de1448283066100d601b803503f916b62d685e68803127452b426384c610042d34be1873609a40804bdf84d21002224c26908910ce61c582f906fe0ce25eec46d110d2f6e12b827097b314145bd4bd787c20f741014bd58c420bd229ac489012e07321ddc3bb076614d25e9c30d14770a4c51d4bd18ad215941ce84150a692806500855e93e32cb4134839b13e12f3e0eb84f509de23425e6c30d07160a4c1984bcb87b6111c1d9847e97932f2402e81c88423098c1cd84c3042204025e4c1cf039210440ae494d873609a44f9865912992cae1368b2a8ab3118c2ac4b23833608c22d6c6590985068e2d681a28283097413b413f828204fc591419f830a067a5e3c51d043d2f1621f854a9787161c32f4bc188821342237c49308dd2ef61c0837306652c0e5de898f160625825decbbd02da05cc4bf4b2581ce2c925dfc965134605944cc4bbd929e059c4aa403985422b9c01c81aa977712245964add862614542778adc97732af41ce85750ad12a4e134839b15262cb20fdc0f103f6151a4f7c26913dd2ede0eb821a8b5f01f42d74bb58b6a04025d9c8bb176323f40ba8910975f07f45d6c4e1017617425d5c45917092ea647e88ef02d222ea5d3c0f7174b03545d244a3873209a425180df152507d60fa8250974b02ec07849ef831a072450f8097091211244f78b2c97470c8c2aa477188ee1dc25d0c2d90aad2e5e59a8a3302ae01741ac4b7f83ae2dfc502854f172d2c2e1c58b0a973f17a45364b9d8a5e15aa5cdc0d502012e6628284c28b5316a42f44b9783ae2814135855111a111be2378ae0972b13dc0688202972710fc1614b9188f206ba5c7c39913f1233e50688ce971b03a41588358929b130c4a6810097170dbc1bf82f8899311042644b8984b62da25c3c18d04de126c1548aa9082a287a5bec25d16f929265968a4908912e1603e8b838aae286407c4b8193f6283407c855700fa11645654b1186da2c42491c9fb141a094c4914b7f84a604bc27a81fe96fb192c32b84010bdd2dee21f854696f32da407b4b7789ea10cc2a54b75825e13d41014b73897a17a2195c56d06552dc61388b6f93ea04025b6c2650205280e07981d91405174607b8a190aa916b62e885ac82b701740ad4b6b887e15b428e854896d3283c13b4b6788862d625b2c9f315d92d8e2f4827896c3080c5afc621066d2d5606a80f0968f096412d8702965f094c12281f503552c5e4fd8a0d12472bfc49182450979248e49181b09613075c25e4afb852a0b1257bc245046e092c5424af5848a08dc0ff4af182520602577c2c305ca0b02574c4450a952b760ed84de958f10e4563413583fe080401d813495b7111452847af88ca1eba530c1db09de298256ccb1f0a8d2b562ab890f921e195a55ec51b1579))) (q (q (ReplayFast.packedGroup 6 0x23f4027802f002216ac0198aeb0036313c310824d0476001c57382e70361001e0f1823b0a9a092418d84f7000e1dfc3c18393074212f430f400782ea05ac45a88bf116e001c20a88c480a3004415d8910809f00cc01780110b56014427b854d0616013a028c02f002200cc4958aeb15ce0aec15a82e705ca23044a0893d128601ac0ba812c809f15bc4a34033802200bc310824d047600cc57382e705ca06c2019c02f002216ac11d824915c5006e45d801b0022313c0198417120900ce00d803304362412019c01b120a004462783ed050615441c2824f06f60dcc08684dd081e013c47e88ef00920834490401b85460bf4008801b189e00b620582c2803722ec025802d095a006c0088c4f005e153448a88ef0bf2233401080331222013c5d880670b1612a402a84a68067101448c8ba915c900b600d8011189e00bc01688bb122a24442fc8405119a2b5c48c402d9176106400d802f00962ec41218067004202ca00dc8bb08b2006c17e8011189e00b4028840f099500b60088c4f08520bf4161401b85fa0044627801b043600b4161837b0702101c1a9890d120a24841a08894805b12c448884051231006e25a8419005e2ec43bb4011829a014400882fd058900460a6805112222424008802d003624bc49c8053097e24ea00dc02d1212006c00889050aa21534461840f0065006e0a68285005a242400d85510a9e04340a283ef078a0fac20c8bb3004e0d741c3414588322ecc00d8145145e18c454c4145850a15442a7810d123224342078a9f078a0fac48e402d9212006c1e38419095e0fc40a68901117623f45d9802702fa107c5178633044624340a28abf033a2474017810d07d62bac016417d87e212bc1e38631083505360088904805b053446a401b802224140288911050a15442a7854d021a006c20783c509420f9c25f894880370434016801b05da053200dc01b11dd00b6480802d079624641f88420805b00bc3188a2f122a17e4466802d14ea0b4409bc137098a249209bc55108f902ce46685f91229004600882a30581001e1a080070afd006e0b588fc802f0d4c362401187c205f400883f507020dcc198837b054614141a98901121a09f448e401186f60a8c1c0850506a60f8401785510a9e0dcc086842d078a005c00d8011026e02cc480890d06821b44190831f11b22bac48e417d87c200bc2a8854f06e60434215842d078a005c00d8011026e02cc48081e3124214ec1558a47121a24745d4817c8557243448e88df07aa0c7c155442b92020e041b983e107ea0cc42a8854f021a248420383c5121a247418f86d887eb00bc2a78aeb177a13ea13ec31f0682229a10dc91100a304341f0821a805f00bc482827d117601440bc8161021a105c0a683e707d624441fa835d12290fd60138387923a108c48685f50c610d762a8854d095a12bc250891884fb24040178051021a0fb413e42ed87ce245213ec905029b15442a78285188d00ce25084bf118d00be45d805102f2244402881610aa2153c1fa82ed05060fb4545802f1532108c256804f0aa224540198908809f12cc48c402f80a20bb4627841502a205342a8854f07da0a0c54583f50c5e29ec017833d1242246413e804f11be2aac46942ed92020f2c01381610b25090e1118633084501460bf8431021a0f8410d80510aa2153c1e282ed124211142a682430dba0dec1c0850d06a61b6a121c2490486087435542ed888a153c2a6853101d614ca10dc5510a9e0a145ff412d878e164a035c02100462322029c5510a9a04b2028c2490486086c0b0837b070204340bf83e10a6e0e1c1f7842f08561014204835d00a2231449688f911ce24fc176894480a301441218249043623f4482824d0486072c2a6805311b623dc10783470faa210c246884080a701ac2e0860100a6237a1c3c10d0492090c10d817f07c214dc2a8854f189e0f1414282490486086c0b084450d4622f447888e1125624a41c389268d470dec1c0828506ba238c46d88f311ea23e41a0820f0d45238e1428a8911ce239455288e29513082c3554387804e0e1a29bc5510a9e0dec2a68407151214da627c5510a9e043414183ed07890a4617f846305210ab61fb842080a7014c1a382ac987f14ec27e49e9861211e426649a784b60e54534499b88ca0a4231ec395187d182e2f485ed074b28344fd860506c729942aa42ab85560d0c1d2836309d618f430549838a7a26da02ac1b500a9259e274890e92b70d7c1ff495384ba0e5c4f4814086e30dfc1b8833082c7260c4a9896702c6256a4c1c99b02de05a44c1499b933605944d34c4d87160cc20d7c093035d18ee232863a97df187c50689fb01f2155c03e8bee950f03dc5438100946b0e4c1d0861d0c3e19644fd8b1d0aaa141451a4c1783ae2b8a609c46515a9245e13785648c8b099c1fd40fd84c203f218bc393182506560ca891683c3078418b424b80be191211cc24b002a116411c81b094bb03cc60b465b8b0629aa069c39314ba0e7a059c4f7006e034c32d80b3066d312e12e825904ae1f5a5afc0d109ee2d7c5ca40138026002c04a49f7818e27da624c393072a0e443a945b38b660e82623c417078931163c884a30f410f9617783e4832f065c22b4bb786fe0dc419a4b4587262c72314c3110c5126860ed89a093ef0c544fb4ac981d62eda52dc3dd07c2) (ReplayFast.packedGroup 6 0x884332868b0d3a0354317456f8ade16162c286768d77118c58646b984ae304a355c22b0d351a9e535846d0ca519d62a6826d142519ce310803b066d16de267844f09a1166e055804d0aed15ee026806f0af507b603081ec85bb145c0ef821e822303cc1c3823880e706341eb876b0d4e09ac088818d0392054c16e83d700e6166c06a821f0a3a1de22cdc775067f096c121cb6513c507965b28b9a80e709ac088818d039228f4121815305ba12241eb81e500e61e0a0f2c25b040e2a4c596894d0cbe19842d385e70b6e19cc33a80f901ee014c224806f015600a4116804d0b3501ce1358111031a07240a982dd147a090c1eb876706ea1df43c0839904b606640da8b6500e62e9408040738732096c2e88a8701ee169c50685b10bd2187c32b827507420ffc2ab81e5067e01ca353c18d07ae1b92351c5ab05e908ee135854f0a9a28f42a8818d03920e1411d847714350b76135823503ba077c1c382dc8487094c1214695873a1a52350c56d06561474249849708fa151234ac0eb18451a0e21e8af0895f001c34141ed800e07b2171c4bb14410b3e13784ae849b0f7461f423f847e093209fc2e3059d041e083813e88eb09bc5e8442b84d611d2097c3db025d0936126842a8acf0e741d985668cfb077c26f466b837a179a333c093172118e613a8af30bd1094613782508c6b02940d54631872a27e2113c2270d2a08a4349462f891a2a4a300c35f12a117e612d85f5872a175630582768b83043413b85c1121d0aae28d82aa8b9f096c60945bf8b7e281a2e0c4e10bd2233c10145b3844a16b64e285548a6f14dc33e4535889214d459645a9872a09d44f285e70bda01f44f9860502060e8404b82fd0151164e1c9855e8b0b043c086817a8aff16b4029456f821e04345df45638abe12c41d0453788ca1a9a299c53d043914c64c2816912fd0596087810d130a267c0b2895c89e708945798be689bb074c0f94227844e08ac350433b81d60cea262c39d152d12fe1ca839b113d05ce0b98278897b048c0bd44af893615aa204c4091569003e07980f5003a003c088402b839e00ac0e444a1929e12060ba8984889b2ebc0ff424383ae00d42a78007048607ac0ff43eb87ba28921d9c52b0a4a0e0216ec18d147a072450882dd03550ce62d48052855b27cc4f1416d941a27ec07b8a090aa904761e5804902da2ae408e82ac85a70ecc0eb83b507520faa163c2030c420ce20c5c44f081e0e02039c9f30baa177c0818073089a0b4c163818a88ff10fc2a043bd81ee0ef407c42cf88a201d41674017802e2b4a23ec01714ad11d600b8bce8803005c2004431802e13ca216c017150910ae00b8af6883f005c5bf441b802e28da13dc01704f50fd600b84808057005c01541eb802e07aa1f8c01716410fae00b88d087ab005c35d43c5802e232a1dbc017147d0e3600b8474870f005c58a418f802e063a1c2c01715150e0600b83c4803b005c00e437b873a146c2b1437394520e7a142c39305090db61c9864b0caa1964302855f09660e821aec589068f08945ed433187b6130423f4325809618d218ec00711d50be653e827280af2da407c4035802e09ac0c681d7140a280c07a8239006a007402b8bf485db091411b81fc85cf00fc3108acb1585024600b808d01210b7600b83e700550b6e00b895908010b5612e839314cd0af61ce8afc850f0c2c14342ab887e1522144cc1514550a1e21f84ce850b16142ab4243849a090a141ca151659003e052800e84fb025c124c07d0151090e00381ac8477001c126823b0359086e112820d93ea241a0cec5cf0bd10536137814c82fb25a430f414d8936073a0a2c1d704da2f1a09bc5c7163504b621f84d08167099c069406b845609e2033c0d513c5015627b88dc809f14042a5401b803626ea01bc39504c216ca019c109021608c2017c2dd0aad005e365805500d600dc01780170506187c50689fb006603dc07c85550aae02ec03e84e108b20ce43614037802e00dc30f8a0d13f603e416d8556806f0154035402f80aa019c00b82830c3e00cc09640178d9a015414180b3002e013c30f81450d95005e01b8137002e015401786d2806f04dc05986cd00aa0a2401b85550caa161c30280f7017628ec3698145828a0e8201bc13709c21b0c1c58036826f005c183831b01661b3402a8283071a1b2c0a283a10c3e28344fd80f70aaa0c8c49b89350c7102ce02a828705060db41c786cb0742187430f8a0d13f603dc07c85550aae01f422c82f901660c742ea82d50d7102ce1438283071e01541b686cb0742187c4fd855708b2283407c807d05f2013c00b802f8d7a02cc18586d4802f1b2c02a828313be1b3400b8137005e0db40a28bef07410516142828907220e4c36283b70d9d005e02a828505060a2402782bd0c3e14f41d0838f0722005a09bc055050624c4499838d0c720e3c1d0861d0c3e28344fd80f701f215542ab813705aa175418e86c2826f155407b805505061af419189dc825b013c35e40b3852223ec231836905b901ae1d083950cd5019e1d083950ccd015617e828505060afa029c25d04e9014650689fb174203e2027ca0d13f6269407b4033941a27ec07b83250aa900be1438283169a2eac179401b938e0d1c4bc4011807e001c2f98ac4800f006c4848011005e0ad4003402f80220b9409b400780a2)) (q (ReplayFast.packedGroup 6 0xcae13386450bc6141c2858466825715b424d866506562e1a086c12b076d005e2a6826f14060634129814d160e027c08681630062005a11bc245046e0802233c1d50c05106e2b884ce82b7152410f821d0882109c0ad438d84ba2bb45be82110836155a127c38d049e00d2117cc130f55021e2338c39045e021a214c4990851210604f80a10039206e0a48bf8901729241b547ff95761bc23eac39d07660b3a0d1c2ff0e81021e5ad808703451bde06a8a868db30e4c3a2443794d61bda208c4771501054610f8221048a07740ef8151029e0cc436c43558822056a1a9c35506a510a621484ce86e30e2c1b841f988ee10da0fac1f903e919ce13586728c77094c58c40cf819e18ea28fc56d0a3d1ab612d86ac8b5f15b42d7477d831a0f5a1f5c53b07d507b62f981ec85a709ac169424184b62dc2007c241001d00d612980348eef096412e825b0e111d9e12c825b0e09197e2b6865f06f51d4e5ad879c8e3f217417f88488cbf16bc249865e8c57155426980f90aae0214040845d08d218aa2d0c5a100111b761ca8722825b0c2c09646db82c6282a36cc16303611b56246885c859b2b7427a810e832f0b340cb43f587ea26da369cbf3172d02ce24680b28da311e4601467581de010433a46cf8cea03c223ec3cd172e03ac23e46cd87b62fc2365c955079a0b0a364c39d17391b1616182bf07be29fa33ecb8b18991506294810e86270c4c2a0435582be0d522a0c5290cf90efe1df854086c716d44f98a0d13f618741b140b181e602c2361c12115ea282a1f3c4cf0b6e12aa027c619009d06ae0d883e70355136626c8bea8d83297423946bd946614f42058be306b1197e1df847e874b19741d2865e8d630e7459f44138826101c161447f8a3615b423f46ad84ba095c38f46ab941a27ec5d180f68d53304442b46a18726182c0a045ed873a17b221bc43709951a764348c1110151a6e11284dc84a315340c682508a030ea428085468d330e543974693901213a4433468b8a8e151421f857288f70dbc566447388f611cc08741f5800e07d233fc0eb159d074609081d08ceb03a433a467990962c6c3ff43a3861a0e2c1d1467789362af233ac0e5003919ce0a48c1e8cdb089c266466984f6245a070c0e1040b081400446658b86126c13784410ada244c2b28513066119260a58c28875b0eb4324463f88b22e2a31dc29f066d18be2b68bc484f32f9413c462b8aa60e9a2f0c3950e7915f62be85e089d713ac31f86028c4f153c52a459b84ba096c3a9427f84fe166a2bdc27f0af50ef613f83bc820f09fc083400984fe00222bbc27f0aed178613f85e0874f09fc1d3460384fe180a2c0c27f0c4d154e13f858083cf27ec0f3855284e3096413885e908ca06140f3863a8c271104528460585fa10aa299c5330aa9171e2e38a06889b094c09081d7089912de12e89eb0cfd0f8e1f18a6c86db27f41b684b68b97013404c85bb941a27ec13f80f701f223ec055802915a1084613489f30cb208442ef41318262255c339456787c605020bec17d0b75098e13489e504c603e2218c23312990a5e14b8b4a884b0e2c048829f08490dae2d3861d0c9603e45d083a085030484593427f8cd21b241ca828104fe159c1b585cb086216c432a861f0aaa2994360456784fe0a0436483950b9619542b38b1f0c09159e36483950176159a302c60504fe0a0436483950b96195457f46058d920e5413f828106d616c407c807d176e10c430f83a105fa172c32a8a530aae1b241ca827f05020dac2d880f90862187c1d082d90d5a09fc14086c9072a11441b545f1886a134228fc4f71789145628f8515021d159e140827f0acd17b629782ce8ba30c1c5f6441f8526107a1b8c293060e0dc417945c98b6a241a2e0cc3114d516be24b837a8b0b03545fe456f8592043a2b3c62b01ed0cce0fe801d053e0cca2b1c345098514de0eb867888570a4c21584e112060dc422c8b8514e114ce270855708b2240a23ec52f06b111462c489a885f309740c282f8886309fc14085c8885f09ac59d442b871617442aa80bb0caa16bc212441f887e0c14162437d903613a4454412f885e04844f6812f06fa0644277810e883708bc0cd80568803096453443f592ca05a44d143f183ae26721f1c5ed0c0a179c32c825d0726158c56a43d584de287a1bfc46315a905c626f817106de0dfc17b8ae682230f8c228810e821b043408843c5821a159a1e1c10d0d41062e086818a876704341d942d3821a0b4a01ac10d00690246086809085b7043416d43bf821a11f21dcc10d08550ede086840087630434218438d821a107a1c3c10d083509ee086827a870304341fa4331821a0fc2113c10d07a907fe08683c483fb04341db4165821a0e320b1c10d070d044e08685f0821f04341c0401d803a04362b78585021e044c0868b030d6207f4119816503fe058c10e853d0cda096c2e04163821a16140878b03077e07f40b281ff0ade094c19881630d6208a4354843f0a6d05960b2858483ff07f411986b1021e16140868b030ade044c11582270a661a6a0fec56f021e16140868b0307620f0c08983b903fa07fc068853f09f50ee6358858507721aac0b243b9821a043c2c28b03087e15bc358810f0b0a0434581816107720ec4089844702ca14f429f822b045207fc3098ba90d321a4c509826b0cea) (ReplayFast.packedGroup 6 0xf8c487860b05da1d14191838f06aa1b9436988b90e29121e12c8c130de10abe39182af072a0a4442442af825e00a43918395055e0e8c42b8861074a2cc2157c265072a2b7428d89f707461abc42b815f060e2e34048840f140e15543ce83230dee0aba207c64b0caa27cc2c38ba702010fbe23288a6805300a444b415f84ca0e544a8866f073e013404c861f13f60fba014c12f0e86217c4508265072a269c5bc827705fe179c2f489f3141a040c4f180f90132026c055802902bd0ef62e7856e82bf17a430580c5077a16742bb86b7061a057a1f7ca070b750ef635f85a0869b0994243420f86fe1cba0afc38b02d9054604983090a5a1104614834d158202a454e852301d60dd411a8150825f1f24029c7eb02be094c31487d90eee014c2fa812f041e0ef41f781d7185e1fd43f784ff162e19742da84c3068a278a1f7c2530fae1f3c58b84f70cba2e6434543bd872a07ec3eb87cf081e0ddc186861b0f99083e2fa839504a615cc10785d70fea159c3f9420f87de1f3c3e983a305221f32097c7eb02be18a43ec877700a604bc140839504a62c5c32e85b50bd2278c34083fd041e15743b1412f8fd618a43ec877700a617d41ca812f09d61bea097c7eb02be18a43ec80530eee15cc2fa8b7d0aaa155c27084590a8a152c097850513062a54328822917be035c06d86710b4e0ef2275c7fb0fea0a441d187e687df303c2228bf280a718a43f5815f0fb21ddc12986630e120e4c34786ff01a22e5427b8c2f176e2dd40908c17048a076c37c86df161a16b40298a0108b2112c1e785e70912115c32c810f168a0fbc28484ea8d1f0e4c53383a50c160d7c5a280530e0214144fb8b8d02c60bb45f986de8c37186c1b5468d8c160ff2314c7eb0dfa1f6412d83950dda17e4347868d16ca278c31481028d1f1bf43ec85f90d1e1bee12d8b6513c6241c06a8b570fdd1a3e3f586fd0fb217e412d839516ca278c08180d501ae036c262868f17120ef2376c25b028a090e06a82428b5f2d9448342af969211ec1ac82f7055e11ca0afc7eb0ebe16bc5ca805509ee18840af86a38ae62ba22d7c7eb0ebe1bb42d787d90fda096c35146ed8fd61d7c37d87090eee1bb23c5cb9500aa184e310815f8c2630a40af8b568ddb1bec3768c130d461c123afc6fd072a1f6412d875f03cb07945ab475f8dfa1f641ca85af0ada0ba40ad85f90fde1f3c48380df0b6a090401b89fb04520bf42ab875f08b22f020adc56d03ae1474136815a8b5f1f6412d85af0bf21f622d7c78b18261fca178c51b06b2151c5a4847b056e0bc21bdc43f0c190ba62d782e906f6124c16641fb8a4603ac5f9844103f62c9a332c5f1020519164f9806780ce03c231fc309161518a65c485f1809a199407b450d872a27cc5ef89e30206279419c80d70a1906ee17f81ba8b270e74421450d805215ea0ddc0df006d050e0a181ba89570d7c42b448f886a2bea208c0f90aae01f431f440d860a17c21aac51d06a9101654e84ca858f27ec50680f901ee155c03e80bb08b20b1a195c305085502b6133818507fe034c32282850c3a187c312848f0a1a11ac2ef8a0d00660cac05680f685b302b423340cb8c52032c05b8aac83230c1c215405780ae2b5416c8a6882e3024c129847906122be42088245032205c424484ab0b261034202865d09a227ec56c8570881f024c1298af9082209140c881710912103c2c9417181260c2423c82f50cce27a45608571084e14f429f8171021d211e12c8a668f8709dc36dc9230bd11a8e487814109c2179c32c8bd91689175e27b8c2f182e152c2a281db0bad19ce487895309c22f62296c309012611e435186668a4f2af41d88bcc88ab14b4293816508a919ae2b6849b099d18ee18582c4839708fc0e5462395da2c3460289e48c1b0c2c161433387160cca099c309026517ae0718c0a8b8b0e642b7c25b14da179c2f489f30206172c080455384d6253222ac2f514a60a742b741e783ce17a2006c00d001603b21bec37d13b502fe2f385e913e628342248be101f203dc026808300fe02fa1c2c4550709135604f8b4e83bb07740648b04887710ec44f4491860e02a221dc48d0fd10bce14f82f2874f1574449850d106d0e6e1cd8c0081c3086c42340bf817e03820eac3991125074604c87e8837307a43e141b7819207f404886228343061453683c1034105de11e802b848a076c015411988822d62063c66b04e902160e880c70c7500261cd825d04ee2fdc2f385e90bd603e407b89f30cb21714040808517c2040c59684c30156013413f8491091e06dc0dc85530012162c118821109aa0e9c0ea8119045601940bb4125887604940c044bd8292129425e877c8ad71ba4114871a825f04bc3d641b386fa2cf2086c51d186e06cc0a484a502f619cc217809f021a007225ec0a1013e12f400e41d1831a07421aac26d0c1a2b7c1aa856a819b031c066801c8ad3304c3da41d183a21b6a2acc3b70ad106262748be914321562083c1d3017a13940f784e7046208540c48106916f2fec4d445a18b42031245ac1090216177a454c1d50011229e2468282912b126c15485191551210e2b68b2a8d8730843404477886611dc26842ed8242282c3618bad05d90be611281d305f1103e58b865c839b103c20b80a50399029e05382c48ccb02ac1de460384561a022f1c433021d)))) (q (q (q (ReplayFast.packedGroup 6 0x187c50689fb01f2155c03e8459032a2c4417a84cb04ee0b3c1ef8257070e1c721bfc49b04de1c84395830906fd082608580d30e4608241c683910e7a16843a086b90e290e361cf861f060b27ec50387408413034c3a1419b893615b426640d3860a042c1ca839f0c3e27ec506861d13e6078c07c80f716b601f405d85550aae138422c819b09fe0e341018237074a0824228826907f6034c5f080ab079d114642a882d07730c2408c8bd487670e541cf861f0c3a254433780330bbe01344544209872a0e7c30f8a0d13f6155c07c819b0c3a09844a885df041226ba1d2c26f093615b459484c911290e361ca839f0c3e283427f80f900fa2d6c1c6857113910e361ca839f0c3e27ec2ab84590c3a27cc24d88530612065458884cb05ea0b3c1ef8387076621ba166cadd0a362af424f849d076e0b345eb8546860b042c1ca839f0c3e27ec27f8a0710b9042e1c6810b060a1cea1bfc56d08cd0c1655d835f06fe0ee41858b93086a31243938731060a182c38c83fd074a1b9a21ac30b087e0b145c989f70b420ac422886d90e421c4c573860b07fa060437143b98e561a843ad437f89360dfc2b6828686ff1d4439b830906fd0e36085838d07720d343a686570b12050439243b982160e341af874307723124393860b0b3609da1dcc5a10db2182c2a58722871b1cec3a1835f0ace1cf21bfc537073a0b3c292841302ca0e7416786b109360ee2085c38d02160dfc21a430585a60c121d2c649148628e21bfc37f074a083e12d820e874b078c1ca88690d6609a419ac487152a194419a84c286ff2aec1ca835f074a0d8c30589a9087e18341bf8871109a2f8429a808d01aa018406680f086ff10fc306863b13ee1684158845110aa2b9c5f08535030203541bf4451811a2d4c00e443582160e341ca84350ae2217c12d8aed13e619640818097061602a403e8b8308b213345dd88ac886b2aec085838d072a0e941b1860b135221dc61e88530986112418589f70a0a025c5c6809101511036185850882170e341378abb081a042c2b68677165229841548b770a3209ec11f846f0bae220c45b883082170e342068abb03c60e5421a825b15da27cc0808103012e05340c185df02162da42f844358936212c21a8c3c881b2aec137835f0bf211442b6867714c210344264451893630f44298435861214dc1ce86b1059e149429581650773252c265843507710e362d685d508a2215c12d85cf15da22ac1c68553107911461af845103ae09ac2d085e10b9e21622f0c86d1162096c4a68aec88a30e542f08a0708a2098420745e1872a182c4d4885c8baf21341af884a8bab0e542eb825b0b9e2bb44f989e301aa05142b385d5114a241c41e45d790ae0d7c2b388588b5b217c2e788a08aa7075c2a945a18a4619fa2b3cadd0a362af456383b68ac3052456444d38c3e27ec0688415963e2d820aec6d9073d00b6516802d02b90dfe516841502b908e61ca86d88357073c0e4849d02f209ec2a3402b8a9a09bc5018253012600ac11c82508057094c0c68093011a00c40d881ab00560072182c43f060a151c28b838106fe132a14ec49b07160e7452c85250a5605940ca83b309f20a74518446794c20bc2225c4290bda1c521e7c3f913f6155426989fb0aae155401985df079e112c2334451940e195c22888228a971ab413b408d8326027c165808d00f513d61838a708057028401544298722178220ac41506b10ee613785610a4a10a2169c2d309ea13bc1dc823f02ca089c57044db95620b0a267c4db1569123e1b785e4885308fc554442792ca30b44e7413594b604d2206c30508520594206866c86ff123c1134031831a094c018434d8e92281c3794335978617c2178c4cd099e109c0b240bf84a62c5c5cf4055872a09645368aed0bd2182c4f98a0d0cca278a014c029025e015405f837f0e7902fe014885880ab00a402a887a80530154014812f066a0d3405f837f05e1015e12c805685d30ba413b42f1855e0f8c178434d817e05c4140876b087e0c2c36541fb95761ea205fc8490e5e0f8c0fd8395069a02fc1408879105e1a343b743e389ee034421f830b01e22dec1a882c2866b1d0c42f812f066a0dfe1328353872a015a19ac05510fd0bfe519835282e32aec3ce4055805204bc17f833506fe216413283e30a9622645ca805502e2184a2a5c8590a3e0f8e1ca83e31115142621f82c30a920acc078437f912e0cd619a837e817f0abc1ca81fb0a12160c5fb8555017e298c3d840bf84ca061453685e70bd2084401980bf106914261f1889086ff00a41bf812f05fe0e8c157885704ca0e5443083a509d71574243c505071f1a2c270840f0aa90cd617f8335025d0dfe09782ff10be0cd6132837f061a0e2c0688c4106690dfe132839506fe040c4f18a6d0bd2182c50686bf0be10dfe4f985e714d90bfe39e8743074600a43a1812f0e460abc178ca6d05d31cec36c860a855f15b4174422f84b20dfa014c029025e1cf4132820f10b100a6097802910ba1d0412c820f96f209dc05d86450bcd00a6014812f055e0bc4107839504b208bc0cc89a705fe1adc2b7422f934e0bfc117420f84b2083a1aac2ff0e5d0bc61aa839504b20e8c178838f07c7182c53642f1934e243c56a8b6505fa138422c89e301aa0bc21c7c3e311210d561d18259090e024c39d8b7904ee) (ReplayFast.packedGroup 6 0xcc02a839101a213dc5ca8bb70a3e0454062825914da29a40d080d30bd20bf422c807d13f6294c60983b8818b1a9c46b8720815b1c9412c8b7914d2304c05d82fd0e9215b4284409d83c60134029803300520e441cf86250b12032a041c0670066078c02a804d0052014c05680830f160d7c04e408383c6013401480530066019c05680550ae604a404140ad8722078c1cf86250b1229b4056872c813b020c392874d04b219ca041c33d06be08243a6834d08ca1234133836c80cf1bc4019c09d0066020c0f1804d00520d7c029826500aa0e44033851f16ae035408085b513e627ec2f3861d14da0e8417e83de80cf09940338555140e13840cf862f10c9020e01981e3009a014c132805500520e444a8839f01aa037c31281450b1229b44114033813a078c026805300520314103808303c60134014835f00a6061413283911576019c2aa855709c211ac22f819f03c60134029826500520e4406c885716ae03540808a95150e16d4285850700660b6411840d990d223b442a408387220e7c30f89fb141a1874132895101b219bc04c818501f2042c041855509c60eca062c09d00aa078c026802900a606ec3c5810506be03120ddc1e3009a00a4029809d020a0d7c02a857302520316062819f94da283c156410584ca0e444a8839f01be18942c48a6d015a20b204ec1e3009a014c132805500520e4419e809d020a051428e80d512a204044f985e704ee0a1456d8b5e820b078c026805304ca01540148391067a04141af819f0f160b543428334833f15cc0cf812905aa12dc3dd419f82520a12082c09d03c601340148391073e13fc30f861d03ae1ea4059c431161102760f1804d00a6099402a8029072202740cf856d01660d7c0828bc4833f078c026805304ca01540148391067a02cc0cf80d109ee079446b81ba833f0d7c19e82850b5e1e4a059c265072225441cf80df0c4a14443c8409d80aa078c0268029067a084404e878b016613fa04ec1e300aa013401480530ae60274094c4f715d22d7a04ec265067a02cc1c3809c818b0e3441240b3867a0dfc16a409d8f2e02cc3cc405580aa03140f1804d00a604a455d87370e560964609809c82531bc402ac1e3009a014c13280c50f6e04a453685e7116a0152094cabb0322214a082c4e100ce1552069ca6d0782067a062c1e3009a00a419e80c50ea20ffc312858900a6032e5368722818b078c0268029067a014c062835f0dae015461e40c583c60134029802907fe18942c48a6d10bd0136069804d16be2e5409480d109ee2edc11b80c516ae049c0828a4301da032c2228ae914a207ec51c860c83f715cc1d5827b0a260edc22b409d86561d62026c74301a60e540268b5f16ae03545218105013a278c4f9861d018a0e8422282fd1565031627b80d107c60b34351409d81a601345af810516ae035409384f7018a027407680cb088a29442828a95047a147c0fd8854847b0e5419f871f0741041606884f7046e02840a58b01039208f4617409d96ae03541ca83e3013a0f3c1d040c581a601345af8b5701aa049c1bb8791006e0bf404e8211074a04140dd409d87460f8c38f404d809a034c12d824316ad0136069804d072a1e9c55d80c509a6034a033c64b0caa27cc2c383d6809b034c09387a700ce0e5404e8abb009a03161d082fd0189013655d80d10636078c30e861f13e628344fd80f901ee15542ab807d010601fc2708459009a098431f8820813b034c09387a700ce0e54068830d01e2035455d809d020216d4506816d0716260204ec26904c220b414e882080cf0b1c0f180d3063606d404e82c703c6034c12d8067072a0c6c5b289e302060fec34485f0858f034c1ca82c707420bf4215871e858f034c03387a70c3e27ec2aa8a0709c229ac1638850818b10ac429404d8206040402680ab018a16742bb869f01be1ad2156c25b072a2bb408582ac87f703442d8865708290f5e080810b93e6040c45a85f080cf034c068810b024e0fec12d8b6500cd049e0eb8149094a2c94093801d013e064c1eb43fb872a1e9c19f83a105fa03c406a83df0c9627cc080826110550f7e5358a070a66214219fc61d0c3e27cc4fd8a071052241c436410b81a6034408580f101aa0cfc06983cf0aea0c341ca80d107420f7c556871e87bf138427c84f10aaa192c4f9810117c20984416839d0ab105f60be8848879f0e5430e861f13e627ec4f1810104c220a45038790877310dc39a43a58ada2cfa1c6c2610946037c3008868870f128c06f82d512a106ee3d287910f3606ec3d0437f86be128c3c942d58f7a0d7c3e042858f3e0d7c3d04211988a1ea2104c74906be1d3a084c25b0a1a0424108409d84b60e5413b8b790bce17a44f98a0d13c6040c07c804d0156020c03f80c5013a16642ce410b84d61582069c0d30de2034c08585f90f610576207855682171e74069c0d3021608241bf8285070e057455d861f0c4a28344fd858901f203dc2aa855700fa02ec270845905aa152c10183b90e710e1e16a875a850b0dfc1048abb01a6042c39287210e561cb45a18309050a0e7c22c861f141a27ec07c80f70aaa01f405d84e105ea080c3108bf9086a2ac45c9437f84122aec069810b06fe0e1c33b8429073e187c50689fb01ee15542ab80bb09c2116411b83a4870f1cec24d8abb0e6e279c184839f0c16)) (q (ReplayFast.packedGroup 6 0x40c15f81670b690776020800f0ae20774368810883bb0c2c3a18395001e01040f2814510be07e440b8253121607fc0818097015201f40ee883883ff285c2da41f98b52089441c41e58e860e540078041097a06ec061877903ca2044405881e83cb031412d822b0b5107762d4826304521e0a0eac00f00821d0c0dd8395061617b40618693187a0dca0e6c87505222152097c30b018709ac0c680cf018604ba0ddc253031a00d400386350475020e049808d010612420d0cc33093a0f1202cc18d029a126c13780590886252c0fc82c308e21f54267412f815207240a981628187028404f81fd019e210414d8b4b066e0b140758b51049a11ea020c04110be003c3a187eb04ca1f0a020c8170fd6010442f874304ca003c4d389e116f2024c05d80c30ba2223a020c12f0fd6217c3a18265072a0c2c0d085a9045608943bc88390082110c34a84db02fd04be40b87430fd606ec42f8395025e228a0ddc8a310be1d0c03385a9044a08ac1858bf701f203dc3bc883900fa02ec22180a901e2310c20d82c301d618b20dcc61f0bde18920d0c64b0caa27cc2c3810302fb09f407c41718e3e297c36a87d882cf2b9c579414584c2096c415413387260a22097c4b7114104665c08710821311e4333808f01262b2a082c26b1671023e296813280cf096c0334031811e00c2014c33d005103d61ca839a81b30e540ea40d3825e1f2a065c199001d02b60f18028813b058436540838526079415f84090589016602c802c80eb10fc31d406b8456089437040578aaa13a44324041902e2c6c4474033852a07fc041400f801e015c009400f80820c24215806b00ae003c04b803300ea1aa404e40758066015c0078097015a1a740208075037603166088866815b00cc13484490cde16d44f98a0d13f603e40568be90f3e30245918556815b1aac401409d872a200c097836316d901fe1ca863d0742099430f8a0d010d019e13482650fbd010602b86dd00821c7c1d0861f141a019a020c05710ba01fc0358057001e025c01988011822215c302863d013a098413287910f0a033c04f80a10f4e02440fe8040813b015c36e899a810f04bc5f487da80ff01ac02b885d00ae1b74007809700662004608807f05fa10ac42b407f933618f413487a880d71c8c02bc00f012e18c4378805700fe01ac397865b0df901ae37880c5010e01ac2f48a0d16b61cda035c34700d61c545b38abb0dc5021e04385e9141a05f2043c34700d61c5440d86e480ff021c02bc0ad013a01fc37880c50196015c06981450bd1034e53687068197107c02bc0570bd2187c1a38a6d020a256c37f4057941a2f9407b8be90dfe096402b890e813b02b4007809f01420274378830900ea031406585e9141a2fa43a5805301b1032e1848075018a00cc07a8347019607f4069871481b30e2c50680f900fa1c7422a80cf059e00741bc82f281970d1c13c861f073e1d442f68c110e2d027637880c5019617a450680f701f202ec03e85d1141a03dc4fd809d17ca097402b855481a7033c212801c819f038c0ee40cb8e8601ac0a0854b02321baa056c6f1015a031406c81b8815b1bc403f8743015a0c142f440ad80661c341a3806b0e2a0434372407f80661c3403f85e9141a03dc07c8be9017601f42e8873a80ff09e406940758ada0c2424d82a90a260bc2029c25700a5015e0f48622801f003c0d0801382e22122007c0cf01960684007801300ae01d412d835280eb1eac03a825b072a12b40198a6d134e2de42f385e9101a1adc06089f314f2278c081807f04fe181c181407584b604bc3c387e50786014c3e64057801e015c37e865b0de1015e0d0872e8027003c3bb81a1019e00cc1858013087e2e4c31d830f164e0f34056839500ea015c61c878880eb01d43b781670fc2220408487aa815b1ffc39740138e86004c3f5865b0f6d004e009807580662032009c3950fc222043d58109108d003e06780cb0342003c3a181bb04b616a4112822b10722d9c3bc400f861602a4009807d006610fc5c9863b154607341878299012a003c51c8b2700ea02b407c85a713e6278c06a80f1065a0cbc5bd85150aa20d22056c033015a03e450685e900d61b920ddc033102d05f65ad872e81eb112c1a3870c819f06ec42e81a101ea06ec3ce839502f90106046851d021a020c14f8041019d039e07380f081eb06ec3914055860e0a4c15f854d061a0e745e981e50562032407a80548377083c0dd41fb93c2269a0f2c293060e2f4c15f82b103f906e63b3870504ee2de42f481b9121d036606c8c128377021c0d0c1910195051650680f701f202ec03e85d08197032c0a28856833f27cc32c856317c1051606580330253304440041098212096c1ca8a6d17ee179c5bc80f913e6196445a80c1017a01fc4f181030aba0d1404d82051535042617c83470212179a085c49b0cd615b40cd83db0cd1014e0e980528197032c4d485e9134e283417e824901f1021e3a0872f010e1bc2082c7010e0e164c37c40d984b21bf2069c5e904ee09743a240cb818a304439d40c580661c32056c6ef15761c2a04ecc110e99020e61b826b0bd60072020c9570081019e3a9884880ab0e2c1c482cb0665014e1128622809b00340098a41012900ce01981e300aa0134014839100a6019c041809d06be02b40f1804d0052020c0298067030a) (ReplayFast.packedGroup 6 0x118427288b5141a2f9407c80f7136a01f405e80c103d2177c0c181870362022411a8597043a01b42bb85811562143c15289aa81fb003c5a387030fee1a441cc8c110fe203d41158be50ec216d448f8101081e025c06a88fb043e088407887e3048a053c0db40f5801e0e64120868101ba179c2f485bb13e6074448f40e1801e2d1c2b440d1801e020406880e101fa2072070c00f0b9a198404380f5074e003c07088ae81a3003c40984ad0ae6042400785cd1826021c08884bd01a226da088c00f0f69042600784ad08762752040c08101cf003c44d408f8482161436140818196003c4498009018a02041e180870436019a040c0c5001e22345b5800f0d3620da004c0090196304402cc00f11190026007800900b206444434059801e002402c8081103a1e04444852d011e30d43e34081801e032c081852d011e02043bd8c350f7d0206007808101ce1ba2040c00f0b9a0202081c00f10f9016602c80c481cf30d437a400980120312040c397081e2fdc0a0855501ee179c0f7819f135d002600785cd01ce04243b48103062e2aec07e866113ca0ce413a8a01161a2c3c58e808103d2179c1fc800908d2117427285df116a15f2084c00f113e032c00480ff001e173455d873f01a2031a07fc00f0fd1002600786c70e7e00243ba40e7801e039c07f8103903a22bc070875681ff003c2e6831701fa198458e850501fe13842a28547088215ca07fc00f0aaa16cc207871a81fb003c40c870f09461ff2073c00f113e003c2e68317019619842af8b1d091214142178059181903460078be5045616d43ae8073012e030a065c00f10250316007889c818712fc48d40ad801e120c1be40a7801e06ca050c00f10b5027607e813b0429026611586e8810f003c39f407f801e21ca033c00f106d016e007889e80af025c48d40518aea29ba01cc1f101ed00de0b284cd09a200c624985e28053088416e821f03d608d412281f7035900562f38602801f00dc007802900b600540188093060e02a404b8039005601060948856807321841ca844906c6215a018c037001e00a402d8015072a00c438f83a10c3e27ec50b82530cf223ec02b8806806300dc007802900b600541ca803102560c2c03a837b15ce2c9c579865d0b6a187c1cf809d10c22124158853506d6292401640378062003c01b8093007100de018800f0052063402d8015072a00dc38f83a10c3e28344fd8a1715e603dc2aa823304a6069c05d84e102662edc19b81cd053216ac2228bf90356151c0e3845704f500de007802900b600c4095805110c100a6033803700b600541ca8031001e0c1c020807f073e215c04e8c11005204a203fc61d0c3e28344fd808701ee15541328857064622d40af885c80cf003c01b8093007200c2028c01504d2156c0188395071e141454a84c301aa197446780f0806f016c018803700a2218403380a10e3d019e02d8015072a032c1d0807f0c3a187c4f98a0d13f6021c07c855704ca026404d807d08b2040445a80670b76217201bc05b0062014401b82fd0e3e01d421f829910c215b454185b7092e09ec1df40378062016c00a8395001e0e8430e861f13e628344fd80f701f2155405d807d09c22edc19b829b10c2029c4118037120e03542628858814f033c07880e701aa00740c780ff012e01ea033c01500620c2c09680a90ada025c033863c80a300c402d8015072a156c13480a7061610fc05684eb0cba014442440ad801e09a41ca83a114be18f430f8489012e2bcc26581a90151029e1348170800716ec07c80030af502862b6806a80b7083c00a4041812611e421f837b0152132c02d862d067a02b40a84039860e0a4c1b884f505ea029c2768110802b1c8c0078041006200540c8873b18221c34129824f010a285c38a80c50dc900be1c5808d012628344fd8a1715e605b40d3831108220b9c580859e802b00e40078041006200bc39787410e76062423182910e1a00545c182390852094c166807d165e0942017c72f0e82068c23188fb052219541b482390852161c0178abd01ee0a2c1d888fe8073003c0208031014200e439140a188f2024c1848109097a30a42208405015100e600780410062063403a80a10e76304438682530ee200e2050c00f008200c4095843f0472028406180d106d619643a2870d168a141452840d1801e00c438582530502093c50b86e30e2603162f483fc8187003c0f1812f0e5e1c540288b62814300c421f800f02560e8451a861f0232078c0dc812f0d5901060208723001e028437e825901861f0c38640c39822064439d40a181421a6437e822f0e81028637e874106aa100204ec4ab10b101ae0358bc48083003c0188041010715b421f837b061604b414384770c32062a035c075007a1032020c041006201ac06884f706f603c41598b7a80d71c8c3bb82e8808300c4007804102a214b402ccc2915620dea020c0410e4600c40078c4b00ea0dec5198c290b561c340358638808300c421f830b013a1b941bd807518522c9c55880eb0a463094573832f01e100c63a1800f008201640498307011a020c05480970142030c01881bb003a05144fb866f0c6230f2061c631018a202202cc0590e8607ec42f40598616003c02081dd09360f5402c84bd0212003c020818d03ba053404b801704de0c2c3a1839503aa17b4061825b099e))) (q (q (ReplayFast.packedGroup 6 0x53407a81d3134606740c9403f9826044200dc0a1055e006c16685370282039c60980ff017e044200dc0bb0ace14dc0a08b790141004e00d8343068225ea008c97700360d144de4007807e0fb403082b5009e004451980a9000e0a8400980cf02c5004e0088a33061e0fb401f80070542105c0308a4d16ad001e003803f0be60ad40278417015201840f6809301220bbc187807900260c5451c401385c2092c05c4011809e0ad400980770022113c1f680a903521212008c3ed007e001c15a804f002601dc15080110152091c0d4817700fa0ad405482a1029201345ab407d856a02a42f9813f012a1354119807d06520c9c100407d869e2d5a03bc2ef0151004e1f6803f03da01dc0e281c1002604e40278007007e0ad420b80610152022c0b18a39034a02c43674013800e0fb401f85f3002207b4027814900ee07140e082b500c21eb40fa80f1015218b403e824b06960d4417082a10026268452883b7034602f4131816680ef0ad403c404f807e0ad40f6804f038e01dc03cc4cb01ce2704108822080ef105c55a807915ce013c0df81c3000e00fc2f983ed082e032442080770272069c360407783b207d4599404f807e17cc0cb807915ce043c1f681ed0022084c0518a33082e100c03b82030242069c23984790c4e0c4c13684830ae6013a101c011000e00fc2f98ae705be0d2451982b502c207b418781e315be09b4101841702ca0f9c56e85708407105c55080e71466081c101822d0bba088c0008230832f105c55a410f87da00fc0f6807915ce084c05182b5082e2ad45198417014a123c58882f706ae0b242a040a394660ad420b806105d62ad423d852f0a52148c08780a3094e15c426840a3832e028a109ca3301cb105c0308a4c81930d2c1a7821280f3039401f80790192210203cc061000e00fc2f9823701ca0cbc0f680a3082e018451c80790692151c06240e581e200fc20b8061046a28cc42080e5147108de01f841700c20cb411b8841147203940784237882e0cb4519823581e203ac55a423192be258425989628423270425984b513a1080e4d889ad096626ca0e4c53f095e080a080c14302da040400b824f0db6152a080c14302da02fc0e640f997ca01b206ec54509b21522037c39904b62e3c13b85e70bd227cc45a8a0d020203e406e806f0b7505ae0a3816b083906760c281170a0500ae1f78210802f00ac00b80e70142021c0ce8102832715b4073407b83262d3c03d81c9143628741c2422f9326263a113c08f085908864e584b11399087e21385fd177d08762328814829f057c0a782250359079e12c818503ce193210dc4ad03ff15cc0ff89d4842b0c1c0f24211891a2cc454989f10b9619720cec19d135105060ea80d104ca05b2059c14103ae179c05985e8841f281c40a420988ca12e450341db81260bb2056c57503c202b207ac0d1027a06aa070c0e108c603d209ac51309de29840ed85430466110409a42058312241c0d5400f801e2d1a0ffc00f181907ee007843a83f3003c2b541f7801e0c920f8c00f0ed107ae00785cc83d3003c5ee41e5801e1eba0f0c00f180d077600787d083ab003c54741d1801e1a1a0e7c00f0f19073600787028377003c18041b9801e0d820dbc00f06c906ce00783668363003c3fe41ad801e20ca0d5c00f104d068e0078844833f003c4424195801e1d1a0c8c00f1075063e00788628317003c3df4189801e21aa0c3c00f0e65060e007871a82e3003c387416d801e1ca20b3c00f0ea9057e007884e82a3003c3c7414f801e203a0a6c00f1009051600787948287003c37a413b801e1e8a099c00f0f7104be00787c4825b003c33d412b801e1d92094c00f0ec10496007875c8247003c3744119801e1db2086c00f0f0104260078772820f003c3bf40fd801e1b1a07ac00f0fc5038600787f881a3003c3ee40c1801e222205ec00f1165027600787c6813309ac0a4809d18362d9c04c8235043a270c40d8b590d9a0b6c0758616813b02943be4099831a309c5084097844e08fc0e7408f8a9e1544087408987c20d6a039c00f0ee9015e0508039801e034404080c500ae00e434b88190e1e1ff41cc85cf041a15bc483878f0ed2034c2da85c3024a27ec50b8af311f615540d38b010246203c2708195011a043c13d81e1003901c606f89f30bb2027201cc00f01a200e41378057151e0204038818d00e61da4112871b107e03646088be5107616d448f8101081e025c06a88fb039203c4419814b036d01ce007807103322a3c036871b03a607cc3a38275161a17a4231802f0e6501c60078a8f00e2089438d85cf0f2901c600785c70dea01b634089e5161e2c342f385e909ca139c22d84630ba622d450680f7017a03040f485df00e202242cb85770af2160404d848b028500e6007808100da066402b8a8f0072036403982250fa21a942b74073801e036434085e7116a15bc07a87f68073003c54787030e3629b411281d309e616cc2f385e913ca04542ec825f00e200e405d80c116aa041a02bc00f00ae204a036c00f168e304c37a87bf0f1a1a1c2e24057801e031404080d10a3a01b4086809904da023c1158be50ef61ba403985b50732015a047c08701b2023a04cc00f0222173c04c85be80db0344062808101c2003c0cc8b4704da1474103855b01fa29b456a890f0bce17a422c845b08c6) (ReplayFast.packedGroup 6 0x32c6088abb1826031402c8103083e039a004c00f00b6021c059800f03d6021c02d8015019630443308059165a0e2c01080ff03f62fdc2c189ff0011008602d8c1d00e608ac0294015801e0664022808700b6031407f826b004206341278c15002a032a022c087001e03f402d8103097e2fdc2c180f70aaa01142bf8a01048205cc1fc80ab013618aa022c4e1017607bc1f880ca801f031400780a0805f27ec47d8a0702be00bc09d400f8036003c594815b0071003e022801b01ce003c02b804918260402024c9a90b9e17a4037892303150116073801b0072093c0548086807b006c028402d875607944e9400798522c9c16180070589009e5c282ec8047045c002402180e602640884005929e008c4b88985007a06040028207041625fc516802c800b253c4c2803d131e05d44c6802312e2011c00280690b1616442548a4b028e06dc4bf833d06862ac44c44005929e261401e898f131a008c4b88047000a0084013896b130e011419e834313120ad44c5804903660c6c1f28991078e12d403b8ab112fd01260ba80c8808b16940db403d929e008c4b88047131a00f44cb85db03ee26240db82b70c22261c2ca802700c900f64a78985007a05a44bf8161080e26343278045056e0ae451683cd130e262c10b802701a626541ee84d70c6e025c27d831b017a0b5c052896a808b00b44a7403d929e00b40118971129e011c4c682b7130e009c0698069132a16441ee8a4b018d008e4a7802d131a253c01e89870046263c15c805f004e01140258064808b02e40b0894f008a25b4011898f009225fc02f83af007a02fc04f8675156102fe01e8987017e253c0138065008a02944b640bf931a00f44c38591149602fc0d940b9931a253c01e805f0046263c15c80b881930f4430840b98002012e2c88a4b036e0cf45a5403d929e008c4c782b7005b02e44c44023929e120401686330046012a016c03d019e00b41498419063a23a4210842307920f1c4ca899115de0b9406482df05d6262c18c824b045d033e20c83f707e625fc4cb8181148d008e4a7802301e9012e3078223129e2634067897f036e01a419e8ab100962622067c94f009201a201ec02d05a2253c4c3803d0942009c1e58a7314460a3a016c94f083200b44c382c1019e04744bf40cf883206040728a2c807b106416083f30566265a016c94f083200b401e896f0172262415a898b019e25fc58182fb01ba088c1e386331322108c2568aaf045d033e4a7802d0172262415a898b083226140c08175148e265c1f980cf0842108c1e384ad045e2abc4c840cf929e05d42d18632805b253c20c89950792033c4c482b500be26140c0817501ba25fc527802c81bb253c1fb80f90841033e05c894e817f0c8407a40bd8366289c14640b9931a02fc05c8161019e037205cc98d017225c41a180dc817303a4077804b131a25bc01180690b22292c05e80b9132a0c8c0d940bd809625bc01180690b1629ec087898c817302fc20980b9130e044c15182c30a76162c25480bd07760cf406e40bd840e086405e40c789ae14ec06381b281d302e44c382bb01d1043e4b88343054d03a64c680dd068625c405f898f130a06040ba8a47020e25fc07480f98c66088c17d80f581de25ba074ca91132a14e44cc40dd8096263415385ff149606da05fc0bf1319034e18f8a9f0bee292c0d940b9804e012c05c85fb0b2a0192067c34312e2291c29840b985460a2c160898d153e265405c853b017f07dc4cb40b985460a2c160898d153e265415f80bf02c202e41ee898d088e18dc1da8997068219042ff8a4b0372031e18d84fa817f0a8c14582c10162110c08340bd87a625fa05cc4c7133102c62ba89988153173c03787b2814705141148124813b02742ab84650221027632b8589012b29b40504091827605140c5820d0285022e09d818b171e050a044c1250232173c091407d813a2aec06040378ada00da027c56d009d01de1fb816a80db15b409a406188160222029c269018d013e13788948053002c14b401b8052013c00d8695008100a6043825b003600a433b80e7019609dc12d85e9182603e2027c0290036014c293804100c200a40298527009e3044112819080c3006c0654053803600a433b80e70142032c0ea8061035a061c0a7805300d9018647d865706ba019a027c1d5005219dc07385c700da01840c1404d829a06ac26e818e8053006c026807701ce021c01480a1001e066402780d303ba01b203bc56d0555018600d8171044a074c0f981948053146c13686c901d62fcc34a80291849013e050800f009a066400d8a6d0bd203e4065404d8142013400d851b00c2054403b804f044a051203bc695182204ca030c04d001e006c030807d00ee05c44b3819480ef01dc2b68b4080fb197c34a80e70b9e060a030c0ff030a013400d839d0a36081c027822500c205c432f80778b9e039a030c06114660bfc6158359154e0dbc1c180e901ba291435e850080c330a40bd820f043a0454329404f935e26d44ae81f7135628cc5fc404d80362fcc0f88141009a013c0e78b0f161a1384232847f01cd013e00d804d17e605040f8847d04e617a44fd8111009e06c4095813d134615b4107404f97e6050400d81f1026e09c42e081e701ce11642b6865f087e1344184819e809b2fcc0a0847d003606ac08c80d10276)) (q (ReplayFast.packedGroup 6 0x2c00380e7001a00e4017400d8012002c00087ad04c200f400087ad000e00fc073400b800e039c0c181ab009200e2004c0090016001401d400b80120084137803903e205340d58119031201340e9800b00460242005c16d04c2001c073818d00e2192c47d85570aaa057c22c84e1012606bc173867c8013015c0398009000228b40ac8157166a0ea400582c30582294418382a0801300044aa4003800e006c0014005849e005c0104001802a00340b08007001215d403080b112ca26dc01280010b1a28bc2de811f13ae00444dc89c9000a0adc4ec81f7137d001621e8009000a005410c83eb16ae13f2008c00707b20a3c00f82d1033200b2006c007001215d400a80610816190c4e980b112ca00c40b789b6801300140078009000e07fa004c005002a054c135800f000e002400c808d013e00dc0b1807a801300542058439011e00140a9800d01e203340fe8009008100360a9800f000e03ac0718ab1003a00341838037006a015a006c00f000e0afc014829b006e00d401c8040800b00540098011029600841378033004e010c00680ed01e602bc05a80b7008a2ac44df8965000e00540bc800502c2039c0128b5d0b1a011c2de804b13a5011e00a800705c60eb42228474808b005421e840b000e15d429f853d0392137c12a8226808700540098179000a0084008826f02c2009c00380e7008625944db897d008e009403180450b1a275c2de804b13a60b8c1d685650a7611d2025c46108ca29da021c013000e11142ba401180660054009817902c2009c2058419000e28cc522804300ba001402b81e3009615d429e801100a2062a025c00701ce00b44b282d1004a018c2c6858f0b7a182408d81bb041100ce00a801302f210f40b080210816001c00d839d006615d45198a45171a25944db804300ba001457e83eb008a275a009c027004200540038973145a00ec00d8bb9002615d4362821513a500ee01d803d80a204ea01dc00701ce00ec05185cf03f100ee0ea800701ce171c0484027804200540038027031a09bc00b803b151a28b45e4803d00360af4056403d83e200e40b681ab0312037c4ba403b804e008400b8015087a05e4019803902da06ac0c48af30b9100ce003801b0aea00ca013c015081625cc5198a4500ba0084003803b00360af401380ac8077015c013c0071246009c0ed85e9012a0382015c007001e15ca00ac0150096001c007857307ea1114007800701ce0224086802b13de048a00ac04b000e003c00a803b03fe191c60c403b800e113425e803d00ad00560038575009600ec02b804b000e15d4027800f002a039a027c00701ce0fd4044403b800e039c01e826b159200ec10f8088807703ac01d80f08097001c02d804f02820084073804b00be01940f0806700aa040c35d80a080cf001c2ba80a680bf001c02780e7013a073406885cf039d012e02d804b00be0196003805b0aea2c4c1fa807280b7013c0a080210036015c02c89230bd209dc050405980b2008400d8057000e039c02881010116073c09d81d101f60ef202cc0210036015c0a0800701ce01440808059039e04ec0e8818b07320ef202cc92301b22ed2027c021009e016400b805b00bf0144097405b802e001c2ba80e700661a0c1f08bbf01110166003804f0aea00840258033087a0f845df8106809f008400380e700360144027803902da06ac017c1890082241c01785b480a3001c0738a070c9627cc028820502d9014600380e703aa304a027c021002e0442015c00701ce048c096812900560432019c26f034100c600380e708c6119408481af0249004e5e58007800e00c40504007800e0314185851f0025001e06280070036015a003c007006603140108bf300ad00ce02f80c50616013c0cd802100b2125424c8051011a0c2c21f8075156e00ca028c0c50616013c0cd802100b2122402f80a100ca016c043805105050196256824f01010166062830b009e016202fc0c50616013c02c80c5087e0314185804f0336008400384990a4609ac19d83750c2a151c0ef807507d2025a02cc43f00f1013e00380c506160164027802080b30284062805902aa054c02f826b06160e040b281df06ea28e401c82c305a613042a2405f80b2055413580c5095a017c12783310102077c1ba405f818a2ca422c85570c96017c03e81bd0ffd017e0628b29018206f40c34059818a0164290849902090166062826b00be016421984bb0395017e28b8c1e80b3001c4aa8072800f001c0624031801200860438003061602844d485e70bd227cc506817d0185000e073821b014200c40338087036a12fc07385cf004226a406d80d70bce17a44f988b5141a000c0614053810a00e2003c30b0882001a028c11108da040a01dc17b02fe00ec59b403d807a15cc53781fe806f15cc016403183d207ac0b6401380a6014400980c50ada01b426684d1092e00c2009c00f00a60144009856d00da01ac2b68037092e0bc2009c01302ce036422c807f03aa0572027c04f08a6042a029c013095a003c04081ab02da063c0c48c3b0299014604180c4809700e403f401380360312008c0130021008e0988022808b00942dc811e80432dbc2a54015824e086a004c0090222003c02d801504ba021c57684bf0cb22c74282825d15da27cc5f080d503ae2b3c4a680ff04662dcc536401584ba) (q (ReplayFast.packedGroup 1 0x2d6410d40098002001c0738089136e273c0ba8964800b015c003800503fd000e001800b0012000402b87ad00b1002e004800b02da014c02881428017) (ReplayFast.packedGroup 0 0xc50002001c07380030056003c60780050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18088 : (runProg 6 (evenMask 217) (s18088,get4 s18088 0) p18088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h62 h64 h72 h76 h79 h80 h88 h92 h100 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s18088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1356 u92 92),(R u49 Z2590 49),Z3649⟩,⟨⟨(R u14 Z256 14),(R (R Z5795 u39 39) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,(R u49 (R u1 Z1679 1) 49),Z2783,Z4336⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6456 u24 24) u88 88),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z2997 u126 126),(R Z5229 u79 79)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z7494 u108 108),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u109 Z2323 109),Z3325,(R Z5411 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5654 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1410 u92 92),(R (R Z2652 u36 36) u60 60),Z3762⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1763,(R Z2834 u103 103),(R Z4470 u96 96)⟩,⟨⟨Z920,(R (R Z6488 u24 24) u88 88),Z920,Z920⟩,Z2151,Z3034,(R (R Z5259 u79 79) u96 96)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R (R Z7572 u24 24) u88 88),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3417,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5694,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u93 Z1491 93),Z2672,Z3850⟩,⟨⟨(R u14 Z476 14),(R (R Z6004 u68 68) u108 108),(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2877,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨Z954,(R Z6632 u108 108),Z954,Z954⟩,Z2197,(R Z3099 u108 108),(R (R (R Z5288 u39 39) u79 79) u103 103)⟩,⟨⟨Z1187,(R (R Z7661 u24 24) u88 88),Z1187,Z1187⟩,(R u113 Z2518 113),Z3505,Z5498⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1565 29),(R u62 Z2745 62),Z3886⟩,⟨⟨(R Z536 u12 12),(R Z6252 u92 92),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1957,Z2946,(R Z5196 u79 79)⟩,⟨⟨Z989,(R (R (R Z6823 u24 24) u68 68) u88 88),Z989,Z989⟩,(R (R Z2264 u12 12) u36 36),Z3242,(R Z5335 u112 112)⟩,⟨(R u93 Z1299 93),(R u113 Z2552 113),Z3591,(R (R Z5551 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5605 u60 60) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1363,(R u113 Z2604 113),Z3691⟩,⟨⟨(R Z270 u8 8),(R Z5810 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u113 (R u65 Z1705 65) 113),Z2787,(R Z4357 u60 60)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6464 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u72 Z2072 72),Z3012,(R Z5234 u79 79)⟩,⟨⟨(R u29 Z1057 29),(R (R Z7503 u24 24) u88 88),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2328 109),Z3339,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5659 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1418,(R u100 Z2660 100),Z3769⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R Z5844 u60 60) u112 112),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,(R (R Z1788 u36 36) u39 39),(R Z2838 u103 103),(R Z4502 u60 60)⟩,⟨⟨Z924,(R Z6500 u92 92),Z924,Z924⟩,Z2171,Z3041,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨⟨Z1140,(R Z7612 u108 108),Z1140,Z1140⟩,(R u113 Z2506 113),Z3452,(R Z5463 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1495 93),Z2681,Z3868⟩,⟨⟨(R u76 Z489 76),Z6036,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u109 Z1905 109),(R Z2888 u88 88),(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨Z967,(R Z6688 u64 64),Z967,Z967⟩,Z2229,(R (R Z3103 u92 92) u108 108),(R Z5294 u79 79)⟩,⟨⟨(R Z1195 u88 88),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u49 Z2524 49),Z3521,(R (R Z5513 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5737 u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u29 Z1569 29),(R u62 Z2751 62),(R (R (R Z4223 u39 39) u79 79) u103 103)⟩,⟨⟨(R u76 Z547 76),(R (R Z6354 u24 24) u88 88),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1966,(R u62 Z2965 62),(R (R Z5203 u79 79) u112 112)⟩,⟨⟨Z997,(R (R Z6863 u68 68) u108 108),Z997,Z997⟩,(R u45 Z2303 45),Z3261,(R Z5358 u112 112)⟩,⟨Z1317,(R u113 Z2556 113),Z3615,(R (R (R Z5561 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5622 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1376,(R u113 Z2614 113),Z3732⟩,⟨⟨(R u72 Z286 72),(R (R Z5822 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,(R Z1736 u36 36),Z2805,(R Z4401 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6472 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2116 109),(R Z3024 u60 60),(R Z5246 u79 79)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7507 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2383 45),Z3355,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5673,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R u100 Z2664 100),Z3794⟩,⟨⟨(R u65 Z440 65),Z5859,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u100 Z1800 100),Z2843,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z930,Z6538,Z930,Z930⟩,(R Z2183 u108 108),Z3046,(R Z5279 u79 79)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u113 Z2510 113),Z3458,(R (R Z5481 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5721 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1499 93),(R u113 Z2713 113),Z3876⟩,⟨⟨(R u76 Z501 76),(R (R Z6122 u24 24) u88 88),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1924,(R Z2892 u88 88),Z4652⟩,⟨⟨Z971,(R (R Z6799 u68 68) u108 108),Z971,Z971⟩,Z2235,(R u109 (R u93 Z3151 93) 109),(R (R Z5300 u60 60) u79 79)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7678 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u49 Z2528 49),Z3531,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5742 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2764,Z4257⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R Z6408 u92 92),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,Z1971,Z2982,(R (R (R Z5214 u39 39) u79 79) u103 103)⟩,⟨⟨Z1004,(R (R Z7308 u24 24) u88 88),Z1004,Z1004⟩,(R u109 Z2315 109),(R (R (R Z3313 u96 96) u112 112) u126 126),Z5383⟩,⟨(R Z1328 u30 30),(R u49 Z2576 49),Z3620,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5638 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1406,Z2628,Z3741⟩,⟨⟨Z314,(R (R Z5827 u39 39) u103 103),Z314,Z314⟩,(R u100 Z1752 100),Z2820,Z4454⟩,⟨⟨Z898,(R (R Z6480 u24 24) u88 88),Z898,Z898⟩,Z2133,Z3030,(R Z5252 u79 79)⟩,⟨⟨Z1095,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1095,Z1095⟩,(R u45 Z2395 45),Z3382,Z5453⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1487 93),(R u100 Z2668 100),Z3827⟩,⟨⟨Z455,(R (R (R Z5982 u24 24) u68 68) u88 88),Z455,Z455⟩,(R u100 Z1850 100),(R (R Z2866 u24 24) u64 64),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z934,Z6556,Z934,Z934⟩,Z2187,Z3079,(R Z5284 u79 79)⟩,⟨⟨Z1167,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1167,Z1167⟩,(R u113 Z2514 113),Z3489,(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1555 29),Z2734,Z3880⟩,⟨⟨Z525,(R (R Z6188 u24 24) u88 88),Z525,Z525⟩,Z1940,(R u113 Z2927 113),(R Z4664 u60 60)⟩,⟨⟨Z984,(R (R Z6811 u68 68) u108 108),Z984,Z984⟩,(R Z2239 u108 108),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z5307 u60 60) u79 79)⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2532 49),Z3572,(R (R (R Z5534 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5789 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2776,Z4288⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z6444,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,Z1975,Z2992,(R Z5223 u79 79)⟩,⟨⟨Z1019,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1019,Z1019⟩,(R u109 Z2319 109),Z3318,(R (R (R Z5394 u39 39) u60 60) u103 103)⟩,⟨Z1350,(R u49 Z2586 49),Z3639,(R Z5577 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5601 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1357 u92 92),(R u49 Z2591 49),Z3668⟩,⟨⟨(R u14 Z264 14),Z5796,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2784 u126 126),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6458 u24 24) u88 88),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z2998 u126 126),(R (R Z5230 u79 79) u112 112)⟩,⟨⟨Z1042,Z7496,Z1042,Z1042⟩,(R u109 Z2324 109),Z3328,(R Z5416 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1411 u92 92),(R (R Z2653 u36 36) u60 60),Z3763⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z5836 u39 39) u60 60) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1765,Z2835,Z4492⟩,⟨⟨Z921,(R (R (R Z6490 u24 24) u64 64) u88 88),Z921,Z921⟩,Z2152,Z3035,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u49 Z2490 49),Z3427,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨Z88,Z5697,Z88,Z88⟩,(R u93 Z1492 93),(R u100 Z2673 100),Z3854⟩,⟨⟨(R u14 Z478 14),(R Z6016 u68 68),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2878,(R (R Z4624 u39 39) u103 103)⟩,⟨⟨Z955,(R Z6636 u108 108),Z955,Z955⟩,Z2198,(R Z3100 u92 92),(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103)⟩,⟨⟨Z1191,(R (R Z7662 u24 24) u88 88),Z1191,Z1191⟩,(R u113 Z2519 113),Z3506,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5733 u96 96) u112 112),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R u29 Z1566 29),(R u62 Z2748 62),(R Z4197 u79 79)⟩,⟨⟨(R u76 Z541 76),Z6260,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1960,(R u62 Z2952 62),(R Z5199 u79 79)⟩,⟨⟨Z991,(R (R (R Z6825 u24 24) u68 68) u88 88),Z991,Z991⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3258,Z5339⟩,⟨Z1307,(R u113 Z2553 113),Z3596,(R Z5554 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5607 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1368,(R u113 Z2605 113),Z3726⟩,⟨⟨(R u72 Z276 72),(R (R Z5817 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1712,Z2794,Z4370⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u100 (R u72 Z2075 72) 100),Z3016,(R Z5238 u79 79)⟩,⟨⟨Z1065,(R (R Z7504 u24 24) u88 88),Z1065,Z1065⟩,(R u109 Z2360 109),Z3351,Z5424⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5660 u60 60) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1424,Z2661,Z3771⟩,⟨⟨(R u1 Z408 1),Z5849,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1789 u36 36),(R Z2839 u103 103),(R Z4504 u60 60)⟩,⟨⟨Z925,(R (R Z6508 u92 92) u108 108),Z925,Z925⟩,Z2179,Z3042,(R (R (R Z5265 u60 60) u79 79) u96 96)⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u113 Z2507 113),Z3454,(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5718 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1496 93),(R u49 Z2682 49),Z3873⟩,⟨⟨Z495,(R (R Z6054 u24 24) u88 88),Z495,Z495⟩,(R u109 Z1906 109),(R Z2889 u88 88),(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨Z968,(R Z6766 u68 68),Z968,Z968⟩,Z2230,(R (R Z3104 u92 92) u108 108),(R (R Z5295 u60 60) u79 79)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7673 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2525 49),Z3524,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R (R Z5738 u96 96) u112 112),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,(R u93 Z1590 93),(R u62 Z2752 62),(R (R (R Z4224 u39 39) u79 79) u103 103)⟩,⟨⟨(R u76 Z548 76),(R (R Z6356 u24 24) u88 88),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1967,(R Z2970 u60 60),(R Z5207 u79 79)⟩,⟨⟨Z998,(R (R Z6947 u24 24) u88 88),Z998,Z998⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3263,(R (R (R Z5365 u39 39) u96 96) u103 103)⟩,⟨Z1321,(R u113 Z2557 113),Z3617,(R (R (R Z5563 u39 39) u60 60) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1380,(R u113 Z2615 113),Z3733⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u100 Z1749 100),Z2815,Z4422⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6474 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2121 109),Z3026,(R Z5249 u79 79)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7508 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2385 45),Z3357,Z5447⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5675 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1484 93),Z2665,Z3799⟩,⟨⟨(R u65 Z441 65),(R (R Z5867 u60 60) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1817 u103 103),Z2846,(R Z4525 u96 96)⟩,⟨⟨Z931,Z6540,Z931,Z931⟩,(R Z2184 u108 108),Z3047,(R (R Z5280 u79 79) u112 112)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2511 113),Z3460,(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5722 u60 60) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1531 93),(R u113 Z2714 113),Z3877⟩,⟨⟨Z505,(R (R Z6124 u24 24) u88 88),Z505,Z505⟩,Z1927,(R u49 Z2895 49),(R Z4656 u112 112)⟩,⟨⟨Z979,(R Z6801 u68 68),Z979,Z979⟩,(R Z2236 u108 108),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z5302 u79 79)⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2529 49),Z3536,Z5528⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2770,Z4261⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1972,Z2986,(R Z5215 u79 79)⟩,⟨⟨Z1005,Z7323,Z1005,Z1005⟩,(R u109 Z2316 109),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z5385 u112 112)⟩,⟨(R Z1330 u30 30),(R u49 Z2577 49),Z3632,Z5568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5644 u60 60) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1407 u92 92),(R (R Z2649 u36 36) u60 60),Z3756⟩,⟨⟨Z317,(R (R (R Z5828 u39 39) u103 103) u112 112),Z317,Z317⟩,(R u100 Z1753 100),Z2822,(R Z4458 u60 60)⟩,⟨⟨Z904,(R (R Z6482 u24 24) u88 88),Z904,Z904⟩,Z2136,Z3031,(R (R Z5253 u79 79) u112 112)⟩,⟨⟨Z1105,(R Z7517 u92 92),Z1105,Z1105⟩,(R u45 Z2398 45),Z3385,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5688 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1488 93),Z2669,Z3830⟩,⟨⟨Z459,(R (R (R Z5984 u24 24) u68 68) u88 88),Z459,Z459⟩,(R u100 Z1856 100),Z2867,Z4593⟩,⟨⟨Z936,(R Z6568 u64 64),Z936,Z936⟩,(R Z2188 u108 108),Z3080,(R (R (R Z5285 u39 39) u79 79) u103 103)⟩,⟨⟨(R Z1171 u24 24),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u113 Z2515 113),Z3495,Z5490⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1556 29),(R u62 Z2736 62),Z3881⟩,⟨⟨Z529,Z6244,Z529,Z529⟩,Z1943,(R u113 Z2928 113),(R Z4684 u60 60)⟩,⟨⟨Z985,(R Z6813 u68 68),Z985,Z985⟩,(R Z2240 u108 108),Z3211,(R (R Z5311 u60 60) u79 79)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7731 u64 64) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2549 113),Z3585,(R Z5535 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z5790 u39 39) u103 103),Z244,Z244⟩,(R u49 (R u1 Z1669 1) 49),Z2779,(R Z4293 u112 112)⟩,⟨⟨Z742,(R (R (R Z6450 u24 24) u88 88) u92 92),Z742,Z742⟩,Z1976,(R Z2993 u126 126),(R (R Z5224 u79 79) u96 96)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z7341 u24 24) u88 88),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u109 Z2320 109),Z3321,(R Z5403 u112 112)⟩,⟨Z1353,(R u49 Z2587 49),Z3641,Z5583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5603 u96 96) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1359 u92 92),(R u113 Z2602 113),Z3677⟩,⟨⟨(R u14 Z265 14),(R Z5797 u112 112),(R u14 Z265 14),(R u14 Z265 14)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2785 u126 126),Z4341⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6460 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u100 Z2068 100),Z2999,(R Z5231 u79 79)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2325 109),Z3331,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5656 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1414,(R (R Z2654 u36 36) u60 60),Z3764⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5839,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1785,(R Z2836 u103 103),(R Z4493 u112 112)⟩,⟨⟨Z922,(R (R (R Z6492 u24 24) u64 64) u88 88),Z922,Z922⟩,Z2156,Z3037,(R (R Z5261 u79 79) u96 96)⟩,⟨⟨Z1138,(R (R Z7581 u92 92) u108 108),Z1138,Z1138⟩,(R u49 Z2496 49),Z3430,(R Z5460 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5699 u60 60) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1493 93),(R u100 Z2674 100),Z3861⟩,⟨⟨(R Z483 u12 12),(R Z6024 u68 68),(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2880,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨Z959,(R Z6648 u108 108),Z959,Z959⟩,Z2199,(R (R Z3101 u92 92) u108 108),(R (R (R Z5291 u39 39) u79 79) u103 103)⟩,⟨⟨Z1192,(R (R Z7663 u24 24) u88 88),Z1192,Z1192⟩,(R u113 Z2521 113),Z3512,(R (R Z5500 u60 60) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z5734 u96 96),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,(R u29 Z1567 29),(R u62 Z2749 62),(R Z4202 u79 79)⟩,⟨⟨(R u76 Z542 76),(R Z6268 u108 108),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1962,(R u62 Z2953 62),(R (R (R Z5200 u39 39) u79 79) u103 103)⟩,⟨⟨Z992,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z992,Z992⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3259,(R Z5347 u112 112)⟩,⟨Z1311,(R u113 Z2554 113),Z3613,(R Z5556 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5617 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1369,(R u113 Z2612 113),Z3729⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,(R Z1734 u36 36),Z2796,Z4373⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2110 109),Z3018,(R (R (R Z5239 u39 39) u79 79) u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3352,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5662 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1437 u12 12) u60 60),(R u100 Z2662 100),Z3773⟩,⟨⟨(R u1 Z414 1),(R Z5851 u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1791 u39 39),Z2840,(R Z4519 u96 96)⟩,⟨⟨Z926,(R Z6528 u92 92),Z926,Z926⟩,Z2180,Z3043,(R (R Z5267 u79 79) u96 96)⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z7635 u24 24) u88 88) u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2508 113),Z3455,Z5474⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5719 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1497 93),(R u49 Z2687 49),Z3874⟩,⟨⟨(R u76 Z499 76),(R (R Z6056 u24 24) u88 88),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u109 Z1917 109),(R Z2890 u88 88),(R (R (R Z4640 u39 39) u60 60) u103 103)⟩,⟨⟨Z969,(R Z6770 u68 68),Z969,Z969⟩,Z2232,(R u109 (R u93 Z3147 93) 109),(R Z5297 u79 79)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7674 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2526 49),Z3527,Z5523⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z5739 u96 96),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,(R u93 Z1592 93),(R u62 Z2754 62),(R (R Z4242 u60 60) u79 79)⟩,⟨⟨(R Z564 u79 79),(R (R Z6402 u24 24) u88 88),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1968,Z2975,(R Z5208 u79 79)⟩,⟨⟨Z999,(R (R Z7083 u24 24) u88 88),Z999,Z999⟩,(R u109 Z2313 109),Z3295,(R (R Z5368 u96 96) u112 112)⟩,⟨Z1322,(R u113 Z2558 113),Z3618,(R (R Z5565 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5628 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1381,(R u113 Z2616 113),Z3735⟩,⟨⟨(R Z298 u78 78),(R (R Z5824 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u100 Z1750 100),Z2817,(R Z4426 u96 96)⟩,⟨⟨Z883,(R (R Z6476 u24 24) u88 88),Z883,Z883⟩,(R u109 Z2122 109),Z3028,(R (R (R Z5250 u39 39) u79 79) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7509 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2386 45),Z3359,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5680 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1485 93),(R u100 Z2666 100),Z3800⟩,⟨⟨(R u65 Z446 65),(R Z5964 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u100 Z1845 100),Z2852,(R Z4529 u96 96)⟩,⟨⟨Z932,(R Z6542 u108 108),Z932,Z932⟩,(R Z2185 u108 108),Z3049,(R Z5281 u79 79)⟩,⟨⟨Z1148,(R (R (R Z7641 u24 24) u88 88) u92 92),Z1148,Z1148⟩,(R u113 Z2512 113),Z3462,(R (R (R Z5483 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5724 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1552 u78 78) u96 96) u126 126),(R u113 Z2719 113),Z3878⟩,⟨⟨Z512,Z6184,Z512,Z512⟩,Z1934,(R u49 Z2908 49),Z4660⟩,⟨⟨Z980,(R (R (R Z6806 u24 24) u68 68) u88 88),Z980,Z980⟩,(R Z2237 u108 108),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z5304 u60 60) u79 79) u112 112)⟩,⟨⟨Z1278,(R (R (R Z7684 u24 24) u64 64) u88 88),Z1278,Z1278⟩,(R u49 Z2530 49),Z3559,(R Z5529 u60 60)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5749 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2772,Z4263⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6424 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1973,Z2987,(R (R Z5217 u79 79) u112 112)⟩,⟨⟨Z1009,(R (R (R Z7332 u24 24) u88 88) u92 92),Z1009,Z1009⟩,(R u109 Z2317 109),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z5392 u39 39) u103 103) u112 112)⟩,⟨Z1341,(R u49 Z2578 49),Z3633,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5646 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1408 u92 92),(R Z2650 u60 60),Z3758⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1755,Z2828,Z4466⟩,⟨⟨Z906,(R (R Z6484 u24 24) u88 88),Z906,Z906⟩,Z2146,Z3032,(R (R Z5255 u60 60) u79 79)⟩,⟨⟨Z1114,(R Z7546 u108 108),Z1114,Z1114⟩,(R u109 Z2420 109),Z3412,(R (R (R Z5456 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5689,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1489 93),(R u100 Z2670 100),Z3843⟩,⟨⟨(R u14 Z465 14),(R (R Z5988 u68 68) u92 92),(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R u100 Z1865 100) u108 108),Z2869,Z4596⟩,⟨⟨Z941,(R Z6576 u108 108),Z941,Z941⟩,Z2189,Z3083,(R (R (R Z5286 u39 39) u79 79) u103 103)⟩,⟨⟨(R Z1173 u24 24),(R (R Z7658 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u113 Z2516 113),Z3496,Z5493⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1557 29),(R u62 Z2742 62),Z3882⟩,⟨⟨Z530,(R (R Z6246 u24 24) u88 88),Z530,Z530⟩,(R Z1945 u46 46),(R u113 Z2933 113),(R Z4728 u60 60)⟩,⟨⟨Z986,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z986,Z986⟩,Z2241,(R (R Z3234 u61 61) u64 64),(R Z5322 u112 112)⟩,⟨⟨(R u93 Z1292 93),(R Z7741 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2550 113),Z3586,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5791 u39 39) u103 103) u112 112),Z247,Z247⟩,(R u49 (R u1 Z1675 1) 49),(R Z2781 u126 126),Z4322⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z6452 u24 24) u88 88) u92 92),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z2030,(R Z2994 u126 126),(R (R (R Z5227 u39 39) u79 79) u103 103)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u109 Z2321 109),Z3323,Z5407⟩,⟨(R Z1354 u92 92),(R u49 Z2588 49),Z3642,(R Z5593 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5604 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1360,(R u113 Z2603 113),Z3689⟩,⟨⟨(R u14 Z267 14),(R Z5807 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2786 u126 126),(R Z4349 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6462 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u100 (R u72 Z2069 72) 100),Z3011,(R (R Z5232 u60 60) u79 79)⟩,⟨⟨(R u29 Z1056 29),(R (R Z7502 u24 24) u88 88),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2326 109),Z3337,Z5422⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5658 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1415,Z2659,Z3765⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5840 u60 60),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R (R Z1787 u36 36) u39 39),(R Z2837 u103 103),Z4498⟩,⟨⟨Z923,(R Z6496 u92 92),Z923,Z923⟩,Z2170,Z3038,(R (R Z5262 u79 79) u96 96)⟩,⟨⟨Z1139,(R Z7583 u92 92),Z1139,Z1139⟩,(R u49 Z2505 49),Z3451,(R (R Z5461 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5701 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1494 93),Z2676,Z3866⟩,⟨⟨(R u76 Z488 76),(R (R Z6028 u64 64) u68 68),(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1894 u39 39),Z2883,(R (R (R Z4629 u39 39) u103 103) u112 112)⟩,⟨⟨Z960,(R (R Z6652 u64 64) u108 108),Z960,Z960⟩,Z2209,(R (R Z3102 u92 92) u108 108),(R (R Z5293 u79 79) u112 112)⟩,⟨⟨Z1193,(R (R (R Z7671 u24 24) u88 88) u108 108),Z1193,Z1193⟩,(R u49 Z2523 49),Z3517,(R Z5502 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5735 u60 60) u96 96),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u29 Z1568 29),Z2750,(R Z4220 u79 79)⟩,⟨⟨(R u76 Z546 76),Z6288,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1963,(R u62 Z2964 62),(R Z5202 u79 79)⟩,⟨⟨Z993,(R (R Z6834 u68 68) u92 92),Z993,Z993⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3260,Z5351⟩,⟨Z1316,(R u113 Z2555 113),Z3614,Z5558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5620 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1370,(R u113 Z2613 113),Z3730⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,(R Z1735 u36 36),Z2802,Z4393⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6470 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2115 109),(R Z3022 u60 60),(R (R Z5242 u79 79) u112 112)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7506 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2382,Z3353,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5672 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1474 29),Z2663,Z3793⟩,⟨⟨(R u65 Z434 65),(R Z5856 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u100 Z1799 100),Z2841,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨Z927,Z6536,Z927,Z927⟩,Z2182,Z3044,(R (R (R Z5277 u39 39) u79 79) u103 103)⟩,⟨⟨(R Z1144 u88 88),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2509 113),Z3456,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5720 u96 96) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1498 93),(R u113 Z2708 113),Z3875⟩,⟨⟨(R u76 Z500 76),Z6118,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1920 u103 103),(R Z2891 u88 88),(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z970,(R (R (R Z6794 u24 24) u68 68) u88 88),Z970,Z970⟩,Z2233,(R u109 (R u93 Z3150 93) 109),(R Z5299 u79 79)⟩,⟨⟨(R Z1198 u88 88),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u49 Z2527 49),Z3528,Z5525⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5740 u60 60) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1594 93),Z2763,Z4254⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z6404 u24 24) u88 88),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1969,Z2976,(R Z5209 u79 79)⟩,⟨⟨Z1003,(R (R Z7203 u24 24) u88 88),Z1003,Z1003⟩,(R u109 Z2314 109),(R (R Z3311 u112 112) u126 126),(R (R Z5382 u39 39) u103 103)⟩,⟨Z1323,Z2575,Z3619,Z5566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1404,(R u113 Z2617 113),Z3739⟩,⟨⟨Z300,(R (R (R Z5825 u39 39) u60 60) u103 103),Z300,Z300⟩,(R u100 Z1751 100),Z2818,(R Z4449 u112 112)⟩,⟨⟨Z894,(R (R Z6478 u24 24) u88 88),Z894,Z894⟩,(R u109 Z2128 109),Z3029,(R Z5251 u79 79)⟩,⟨⟨(R u93 Z1088 93),(R (R Z7510 u24 24) u88 88),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2394 45),Z3372,Z5450⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1486 93),Z2667,Z3823⟩,⟨⟨(R u65 Z447 65),(R Z5980 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u100 Z1847 100),(R (R Z2862 u24 24) u64 64),(R (R Z4589 u39 39) u103 103)⟩,⟨⟨Z933,(R Z6544 u108 108),Z933,Z933⟩,(R Z2186 u108 108),Z3051,(R (R Z5282 u60 60) u79 79)⟩,⟨⟨Z1164,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z1164,Z1164⟩,(R u113 Z2513 113),Z3465,(R (R (R Z5485 u39 39) u60 60) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1554 29),Z2731,Z3879⟩,⟨⟨Z524,(R (R Z6186 u24 24) u88 88),Z524,Z524⟩,Z1937,(R u113 Z2921 113),(R Z4661 u60 60)⟩,⟨⟨Z983,(R Z6809 u68 68),Z983,Z983⟩,(R Z2238 u108 108),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z5306 u79 79) u112 112)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2531 49),Z3566,Z5531⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5751 u60 60) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2773,(R (R Z4282 u39 39) u103 103)⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z6436,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,Z1974,Z2988,(R Z5218 u79 79)⟩,⟨⟨(R Z1010 u24 24),(R (R Z7334 u24 24) u88 88),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u109 Z2318 109),Z3317,(R (R Z5393 u39 39) u103 103)⟩,⟨Z1342,(R u49 Z2579 49),Z3637,(R Z5572 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5651 u60 60),Z35,Z35⟩,(R Z1409 u92 92),(R Z2651 u36 36),Z3759⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,Z1756,Z2831,(R Z4469 u96 96)⟩,⟨⟨Z907,(R (R Z6486 u24 24) u88 88),Z907,Z907⟩,Z2150,Z3033,(R Z5257 u79 79)⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R (R (R Z7567 u24 24) u88 88) u92 92),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3413,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5693 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1490 93),(R u100 Z2671 100),Z3847⟩,⟨⟨(R u14 Z466 14),(R Z5996 u68 68),(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R u100 (R Z1866 u68 68) 100) u108 108),Z2874,(R (R Z4621 u39 39) u103 103)⟩,⟨⟨Z953,Z6596,Z953,Z953⟩,Z2193,Z3089,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112)⟩,⟨⟨Z1186,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1186,Z1186⟩,(R u113 Z2517 113),Z3498,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1564 29),(R u62 Z2743 62),Z3885⟩,⟨⟨Z531,(R (R Z6248 u24 24) u88 88),Z531,Z531⟩,Z1956,Z2942,(R Z5194 u79 79)⟩,⟨⟨Z988,(R (R (R Z6821 u24 24) u68 68) u88 88),Z988,Z988⟩,Z2243,(R (R Z3235 u61 61) u64 64),Z5333⟩,⟨⟨(R u93 Z1293 93),(R Z7747 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2551 113),Z3589,(R Z5541 u96 96)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2782 u126 126),Z4334⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z6454 u24 24) u88 88),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z2044,(R Z2995 u126 126),(R Z5228 u79 79)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z7489 u24 24) u88 88),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u109 Z2322 109),Z3324,(R (R Z5409 u60 60) u112 112)⟩,⟨(R Z1355 u92 92),(R u49 Z2589 49),Z3647,(R Z5599 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18088 ok18088)
