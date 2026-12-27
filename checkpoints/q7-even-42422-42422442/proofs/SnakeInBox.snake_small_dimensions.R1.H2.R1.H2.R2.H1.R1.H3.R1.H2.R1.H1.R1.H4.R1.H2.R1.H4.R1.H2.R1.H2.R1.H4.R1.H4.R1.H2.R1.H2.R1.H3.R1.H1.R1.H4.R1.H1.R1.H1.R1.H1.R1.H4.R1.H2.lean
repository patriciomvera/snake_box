import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 1071946878650023972) (lf 57349)) (node (lf 11342749833) (lf 105565330604086) (lf 11342749833) (lf 11342749833)) (node (lf 8486466154191170060422) (lf 963875879145553984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 1099008061853302892) (lf 16711983273) (lf 16711983273))) (node (node (lf 4899020807) (lf 3449251) (lf 891820483057057840) (lf 4899020807)) (node (lf 3288703017) (lf 774706002963824670) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 137997836746760) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 17047249022) (lf 9076861042636729712710) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 738675561106538518) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040055) (lf 675618014800035854) (lf 2040055) (lf 2040055))) (node (node (lf 303139) (lf 92369580261406) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9371765740242601426990) (lf 8523358271) (lf 8523358271)) (node (lf 15101305049) (lf 138003205521456) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 1071957876316946452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3359055) (lf 8707755005684329529380) (lf 1597579)) (node (lf 33538393350181) (lf 136352327729216) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 8265105225299742343240) (lf 14564270279) (lf 14564270279)) (node (lf 15772246187) (lf 7231763262812585050120) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3506559) (lf 1108004263508508720) (lf 11476787339)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 747682759690207244) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 9002983960264349253640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 878297596391964716) (lf 5838659603) (lf 5838659603)) (node (lf 1116994424628740264) (lf 1134999473396285480) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810643) (lf 1098963531296833558) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 78070694674446) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 95668786282536) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 1144009971320078382) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 138004548485228) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 738672805482364950) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 91264834207782) (lf 11074084997)) (node (lf 1062952877763674252) (lf 139651667968076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 1117010363385823310) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 675614716265152520) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552835717) (lf 13087703092) (lf 134152767570000) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 1144001175227056158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 698140415144149006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113038991888536552793096246) (lf 7231862344203410636812) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 819742003734659206) (lf 107214061289518) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 828744804740546580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88858040197222780681601030) (lf 109962706092076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 963869282075787316) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1107993270875504708) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 972878684648833046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 972868784883367974) (lf 4764852231)) (node (lf 131404458746023) (lf 136354475212896) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 698140414741495816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654017630382) (lf 8707610875103090622472) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11745353871) (lf 14362001443) (lf 1071964470836330564) (lf 11745353871)) (node (lf 11437512784544503480342) (lf 7895981175048344272936) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 698140415546802196) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 882782498147827724) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1008916278633300040) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 963864884029276204) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 1062940781927301158) (lf 8523604047) (lf 8523604047)) (node (lf 16980385985) (lf 828753600833699860) (lf 16980385985) (lf 16980385985))) (node (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 918834384776822838) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798631) (lf 138003205521488) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 1107967979624726550) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 891813892295540772) (lf 90119)) (node (lf 3154485291) (lf 12214501430) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 1116998268757901376) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750888) (lf 1108015258960576620) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13490004103) (lf 3375485) (lf 972886377069330480) (lf 13490004103)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 1062934733338279944) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 9076680864566774104072) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704425491) (lf 107212987547678) (lf 1108004263508508752) (lf 5704425491)) (node (lf 106115288719541) (lf 7896107275837910876200) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354006221000) (lf 101165472858134) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130745) (lf 7231862345302922264590) (lf 16712130745) (lf 16712130745))) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 9371810776238875213870) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 138004682096688) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 8707745989688981749780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3178833) (lf 972867685371740196) (lf 1089541)) (node (lf 59926403915789) (lf 13422411848) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 1135019264605536332) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389501005) (lf 8781289765007005958152) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 10603749406) (lf 1108016358136594480) (lf 1155085)) (node (lf 11363716799950764670996) (lf 864777995511398430) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 138001058463756) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 639588118269378572) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 918828892922937388) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 7379481350381815316524) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 90170355744804) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 101164599869454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 112161460944936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9371954891426951331886) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 138005219573878) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 7969732112650693017622) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 882806693175001126) (lf 13221601413)) (node (lf 26941189316623) (lf 16643981390) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 1144052852273938510) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9076473698983914684424) (lf 1957999) (lf 1957999))) (node (node (lf 43433863536651) (lf 12886237248) (lf 1108004267937939544) (lf 43433863536651)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 137998239137806) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538391) (lf 8781388846397831544844) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 963870386419851398) (lf 819754099167117364) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 864785691690139692) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 17114783967) (lf 6125057704176870785044) (lf 17114783967) (lf 17114783967))) (node (node (lf 88859811120685952352403462) (lf 117659287601196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1144013269854961716) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 972886381565771846) (lf 1876133) (lf 1876133)) (node (lf 3457321) (lf 1107986673470193686) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1107976775717748774) (lf 9597689991)) (node (lf 1071961176664260774) (lf 139654620758136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097415308) (lf 1130494775062216712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315529777) (lf 74772159791112) (lf 7315529777) (lf 7315529777))) (node (node (lf 9597722761) (lf 15033172003) (lf 8781623064364780814404) (lf 9597722761)) (node (lf 105015777091751) (lf 7379481348182792060968) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 101165472841748) (lf 6510288983) (lf 6510288983)) (node (lf 9372063017957968232630) (lf 8707754992490189996044) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551960965571011592206) (lf 112155823800355) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 1098969578946330662) (lf 17114603743) (lf 17114603743)) (node (lf 1144052860462039232) (lf 101165002260500) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 26940786647049) (lf 139649654702126) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026932878448541828) (lf 1144014369366589494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892551) (lf 138004682096720) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 828753601907441700) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1071957877390688292) (lf 1204357)) (node (lf 11611234443) (lf 138550679928886) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 9372062987713613070400) (lf 48933166964745) (lf 48933166964745)) (node (lf 136354744303784) (lf 5460866824533992112136) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 110512261111941) (lf 3473789) (lf 118753162035248) (lf 110512261111941)) (node (lf 16308936883) (lf 810734799580200990) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1098963530357309448) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 9002902895471056437256) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966046916740) (lf 810740302842593320) (lf 9003083083436616695896) (lf 98966046916740)) (node (lf 136902151184567) (lf 9150503887250951602216) (lf 136902151184567) (lf 136902151184567)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 136905641107641) (lf 8707601871202370748430) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 24741763391493) (lf 10603839518) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575599) (lf 918829987132964910) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 138001864130628) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1062930883168305172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 1107975676206120996) (lf 4630585349)) (node (lf 95119232770189) (lf 138551887888456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 7305577260705321746440) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006484530044938) (lf 13087604776) (lf 1062957276547874884) (lf 1207006484530044938)) (node (lf 134702322573477) (lf 7896107270340352737310) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 137998105182220) (lf 1761367) (lf 1761367)) (node (lf 66528440377431) (lf 666609716033650700) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 47832447049751) (lf 94568939421740) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 6715425585324827770924) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 891790796914212878) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855906) (lf 123156577386536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223011888) (lf 819754093462863924) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990819) (lf 107762542051396) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 747680006884605974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 1071957877524906022) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 15033172052) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1144050653250650196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076637231) (lf 738665111048454152) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9961593097067773902854) (lf 13691543628) (lf 891820483728162884) (lf 9961593097067773902854)) (node (lf 65424633258023) (lf 9371954882630858309662) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440087) (lf 747674509326467084) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5972877321) (lf 1144013272338382900) (lf 5972877321) (lf 5972877321)) (node (lf 1466523) (lf 900814488709169196) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 101166211096614) (lf 1826911) (lf 1826911)) (node (lf 17114833145) (lf 7305649324896429572116) (lf 17114833145) (lf 17114833145))) (node (node (lf 100616656707719) (lf 139649520484396) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926090784102505085681668) (lf 9371954894725486215220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 8707745990788493377558) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3211639) (lf 107764488110128) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 756691604051656734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 138001058430984) (lf 61028331806735) (lf 61028331806735)) (node (lf 202317522141232) (lf 882806691161735176) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 9530605704) (lf 16644333688) (lf 9076870048736472842308) (lf 9530605704)) (node (lf 135802102669479) (lf 8264925063722461151272) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1130512368053829652) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1098955282677628940) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 123156241842254) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 810743595673223214) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 107762541953072) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 972858889278455828) (lf 3162371) (lf 3162371))) (node (node (lf 101716168335525) (lf 112162266251316) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 138005219033168) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 7969741127546529169444) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 7969876235535350530084) (lf 1204359)) (node (lf 15771984011) (lf 12885540928) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 963880277192065096) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091))) (node (node (lf 80396297311661228071944203) (lf 3383707) (lf 135247849717808) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 7084369466302363254814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1130484879725854732) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 1098953083654373384) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614280873) (lf 1116985074618318888) (lf 136901614280873) (lf 136901614280873)) (node (lf 1007711) (lf 137998776270870) (lf 1007711) (lf 1007711)) (node (lf 16711884985) (lf 747675608838094862) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414891845003001860) (lf 136350046027806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 95663149400110) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 16845832272) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 9002983966861419020308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 9076770951952484466724) (lf 4630683653)) (node (lf 130304812884109) (lf 117661435084876) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 136347495596110) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 9076464691784659927048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 11678277678) (lf 1107994372333289542) (lf 112711552835723)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 1071941932861472780) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260759) (lf 7969669056758351577100) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 7896017206044386557996) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 90170356006948) (lf 1663131) (lf 1663131)) (node (lf 16980484285) (lf 1098956382189256718) (lf 16980484285) (lf 16980484285))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 1581245) (lf 9298023803242437673012) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 1130522266879852612) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 972859988790083606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 8781532975879558823974) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 123159664394326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 9372062999808240975958) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663206) (lf 828753600028393480) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671480971) (lf 1597518) (lf 9002902928456405270596) (lf 10671480971)) (node (lf 11437260579116744491030) (lf 7379472340983537303592) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076770979996205891734) (lf 972862741193359374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 972854491231944716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 153937533648904) (lf 1135012670153392192) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056347) (lf 7896125292435443646508) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130512369261789222) (lf 6510338079) (lf 6510338079)) (node (lf 17114800321) (lf 8781388850795878055956) (lf 17114800321) (lf 17114800321))) (node (node (lf 8486322024707362447522) (lf 109962840309806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 7896071254737473241142) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1130538759688732742) (lf 7986864231) (lf 7986864231)) (node (lf 3506479) (lf 972859988790345750) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342711) (lf 129754720993328) (lf 13355901063)) (node (lf 35737416622121) (lf 9371702681051725103134) (lf 35737416622121) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 891787497707888648) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 1062950676256882696) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 16912449603) (lf 1098987168514834502) (lf 10134659219)) (node (lf 135802505322647) (lf 819747496795750440) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 1062934734143586324) (lf 6510288969) (lf 6510288969)) (node (lf 206716307144792) (lf 6051198666989325418510) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1581215) (lf 117660831105108) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 10402529328) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 12416524455) (lf 123157382692916) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497927) (lf 918839882334961728) (lf 118210990497927) (lf 118210990497927)) (node (lf 16711999689) (lf 1071975468972752984) (lf 16711999689) (lf 16711999689)) (node (lf 3408193) (lf 891802890870849572) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1098968476816900132) (lf 90117)) (node (lf 12416524425) (lf 109963377180726) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575395639430) (lf 1116998268757852224) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369576617) (lf 1130537662727225452) (lf 15369576617) (lf 15369576617))) (node (node (lf 4899282953) (lf 3539321) (lf 107757508788272) (lf 4899282953)) (node (lf 4362477613) (lf 9297933719155262193694) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 972852292208517128) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 878296495940796446) (lf 1062968266563715152) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7527172394363048755240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 747682760361295894) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130777) (lf 6125057700878335901710) (lf 16712130777) (lf 16712130777))) (node (node (lf 319523) (lf 94568603549726) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 864786791201767470) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 129752774836272) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 1107986673335975956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3408207) (lf 8781541981979301953572) (lf 1335443)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 9150593976835685220424) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 7305550239107557474312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3539327) (lf 1071986461069115440) (lf 13624270987)) (node (lf 11363464594523139899412) (lf 8264961087021922041886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 64327403610181) (lf 85221546786828) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 8781713103371979554824) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691241495) (lf 810742501865848876) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120780456) (lf 1144006672785244200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810635) (lf 1107970730551590934) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 972855590743572494) (lf 2056435) (lf 2056435))) (node (node (lf 99517145063557) (lf 98967321215016) (lf 99517145063557) (lf 99517145063557)) (node (lf 9371810785588483047582) (lf 1135002771931168814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 130854233006190) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7231862349700968775702) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 972868784883105830) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 688206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 1144031961552699470) (lf 51132727140421) (lf 51132727140421)) (node (lf 1067481769849749676) (lf 7969669054559328321544) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 135252279214160) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 1116979577060229150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 738675560569667598) (lf 135804653084887) (lf 135804653084887)) (node (lf 113039213253971785714155574) (lf 7305649320498383061004) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 963857191810515078) (lf 107214061338670) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 819749695416352812) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130533259848810532) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 675621313334919188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952419553314) (lf 112161729380396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 1008905279020580916) (lf 680003) (lf 680003)) (node (lf 1941733) (lf 108862053679174) (lf 1941733) (lf 1941733)) (node (lf 3260711) (lf 1062950677196406806) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 1062940778772955174) (lf 2617434119)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 738675560167014408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976913) (lf 101164196954120) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938911371) (lf 14362632278) (lf 1098986069003206724) (lf 96217938911371)) (node (lf 101717107957927) (lf 9297933724652820332584) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 738675560972320788) (lf 66526426882133) (lf 66526426882133)) (node (lf 135805189939383) (lf 7969876222341210996748) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 1144024267454660680) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1135001672419491884) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 1130533259983028262) (lf 6375989279) (lf 6375989279)) (node (lf 16711950529) (lf 7231871355800711905300) (lf 16711950529) (lf 16711950529))) (node (node (lf 26940786663461) (lf 123156980039726) (lf 26940786663461) (lf 26940786663461)) (node (lf 918844288368394372) (lf 7896125297933001785398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 129752774836304) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 8707836062781040951318) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 101166076264484) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 117659958689846) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 1135012667535818816) (lf 40136939708425) (lf 40136939708425)) (node (lf 126459139653800) (lf 1130538762238869612) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 110512261111943) (lf 3391869) (lf 1062958370958917680) (lf 110512261111943)) (node (lf 3691421747) (lf 9150368773764572102686) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1130533257969762312) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 891787498379329544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3556941829) (lf 1144021518340046878) (lf 1108015258624950352) (lf 3556941829)) (node (lf 101717107974313) (lf 9150485872852442087464) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454570696) (lf 138001058545686) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040053) (lf 7305649321597894688782) (lf 2040053) (lf 2040053))) (node (node (lf 1466531) (lf 105563719991326) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 900815588220796974) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 134150821412912) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 891794095449096212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3211601) (lf 1062939679261327396) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 13422461000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490495625) (lf 1144026463994495052) (lf 13490495625) (lf 13490495625)) (node (lf 8389500973) (lf 666607514862911496) (lf 8389500973) (lf 8389500973))) (node (node (lf 1206988890263601156) (lf 13087522846) (lf 891820490707484740) (lf 1206988890263601156)) (node (lf 101716973740197) (lf 7896071241543333707806) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 882790748511567884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982748852) (lf 5534689831825006821388) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 30238650327059) (lf 918841537910636588) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 137999715532836) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 1071957875914293262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565637) (lf 11274928168) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 9372062977818008420398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 891820483057057819) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8781388851895389683734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 101166210482214) (lf 11074183301)) (node (lf 61026184060967) (lf 16912449614) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1117010363385823316) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735119) (lf 738665108900970504) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863536647) (lf 12885450816) (lf 1071986466035187820) (lf 43433863536647)) (node (lf 9002857885867424645268) (lf 9150548917749667250206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 101165472792590) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538359) (lf 9002749775282748817420) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7896026205551422750854) (lf 864790095440904244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 864785692092792876) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1107975678689460260) (lf 15101305037) (lf 15101305037)) (node (lf 17114718431) (lf 738671705970737172) (lf 17114718431) (lf 17114718431))) (node (node (lf 100617059377319) (lf 123156845821996) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 1135006070466052148) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413)) (node (lf 3506473) (lf 7305793441184017317910) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8707836071577133973542) (lf 10134560903)) (node (lf 1071952929991475342) (lf 139654889193596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523139655) (lf 85221278351368) (lf 44535523139655) (lf 44535523139655)) (node (lf 202317522370640) (lf 972852292208689160) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1171597) (lf 15033720928) (lf 9002983993249698086980) (lf 1171597)) (node (lf 105015777091735) (lf 7527055300772736909352) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 138001058529300) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 972854491232206860) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 9150593961442522431532) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1107976778201088038) (lf 17114587351) (lf 17114587351)) (node (lf 139654889996480) (lf 882786895388868628) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1333091880732508196) (lf 100067638165556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1630279) (lf 963870381587464246) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 134150821412944) (lf 1892519) (lf 1892519)) (node (lf 3424567) (lf 7231871364596804927524) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1098979475154960420) (lf 1335429)) (node (lf 15772000427) (lf 139650191573046) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 918844280381472840) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 5534653800828964536328) (lf 1925227) (lf 1925227))) (node (node (lf 13490266249) (lf 3506557) (lf 129749620490288) (lf 13490266249)) (node (lf 12282388627) (lf 8264952079822667284510) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292552) (lf 1107970729612066824) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 112434676557187077582389332) (lf 972852292208951304) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10000416900) (lf 819747502097350696) (lf 9076870070726705397868) (lf 10000416900)) (node (lf 136901614297257) (lf 9298077839840896450600) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 82468741013526) (lf 761931) (lf 761931)) (node (lf 2040025) (lf 8781388847497343172622) (lf 2040025) (lf 2040025))) (node (node (lf 88253503491431971867082756) (lf 10603888670) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 9150503890549486485550) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 108864000450630) (lf 843811) (lf 843811)) (node (lf 3457291) (lf 1107966880113098772) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 8707836070477622345764) (lf 1409392645)) (node (lf 130303739125925) (lf 139651399532616) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 666607517010395144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1207006484530044932) (lf 11544059948) (lf 108863999836230) (lf 1207006484530044932)) (node (lf 103916265447589) (lf 9371846796239801221150) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 972862741059141644) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511255) (lf 7969660049559096819724) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615985488019) (lf 963877534184423468) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 16980549869) (lf 7969885230639977381902) (lf 16980549869) (lf 16980549869))) (node (node (lf 8412490009117514285188) (lf 136350717116456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 8264961099116549947444) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 138001863278660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 101165136478230) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3490145) (lf 7305793449980110340134) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 16643981396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 1144052852273938516) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 7969732104954111623176) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 13691805772) (lf 7969885260326791331908) (lf 9961593105863866925062)) (node (lf 65424633258007) (lf 9372062969021915398174) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 1130512367651176462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 101164465389580) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5972860937) (lf 900819991971561526) (lf 5972860937) (lf 5972860937)) (node (lf 2056371) (lf 7896107278036934131756) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 138001058676774) (lf 6510338135) (lf 6510338135)) (node (lf 17114833121) (lf 738671708118220820) (lf 17114833121) (lf 17114833121))) (node (node (lf 127005875314855) (lf 98967723868206) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 9372080995515052818484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 9076680872263355498518) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 108863999754288) (lf 11208351879)) (node (lf 26941189365801) (lf 756691604454309918) (lf 26941189365801) (lf 26941189365801)) (node (lf 43435743043599) (lf 882780298318929928) (lf 43435743043599) (lf 43435743043599)) (node (lf 202317387923504) (lf 891813890416492552) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1204243) (lf 16643981379) (lf 972886377069412422) (lf 1204243)) (node (lf 135802102669463) (lf 9371729708147047514152) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288981) (lf 85222083919892) (lf 6510288981) (lf 6510288981)) (node (lf 66528440393817) (lf 1107962482066587660) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12819095703) (lf 123158389325902) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 138001863180336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 1098959680723877908) (lf 3187075) (lf 3187075))) (node (node (lf 92919941079177) (lf 12080234548) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 9371954895824997842998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1062968269717995608) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 8707610890496253411364) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 9076680879959936892964) (lf 1335431)) (node (lf 8633859947400709554314) (lf 12885590080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 1144024264971239496) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 8707493781512778776584) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3408255) (lf 1062968266563715120) (lf 9597722763)) (node (lf 1482805) (lf 7379517371482252951582) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 698140415009931276) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 1107960283043332104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12080816260) (lf 107213658636328) (lf 12080816260) (lf 12080816260)) (node (lf 136902151184553) (lf 1144006672785195048) (lf 136902151184553) (lf 136902151184553)) (node (lf 778267) (lf 1062934734277804054) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 7969741115451901263886) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 138549069316126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 963865983540903982) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 118759605100632) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 9003074038853966594068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 9076861023945032040484) (lf 4630814725)) (node (lf 846771849111306380) (lf 123158993305676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 138546787287118) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 675614714117668872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988677) (lf 11677491246) (lf 118759604551760) (lf 11610988677)) (node (lf 134702591025301) (lf 9371864810638310735902) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 6125057699778824273932) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532423) (lf 900815593925050414) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 8264952087519248678956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 137999715794980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 8781623034677966864398) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581241) (lf 9298059832039456702516) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 1107967979624464406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 891803991053746214) (lf 4764803079)) (node (lf 96218744414351) (lf 136353804124246) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 698134917183275016) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 7231871349203642138632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 1335380) (lf 9076689904751377694788) (lf 11745222795)) (node (lf 11437512784544503578662) (lf 7527046293573482151976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 1062934733740933134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 882806691430170636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153937533632520) (lf 918844288233209928) (lf 153937533632520) (lf 153937533632520)) (node (lf 9224227824150015983770) (lf 8265060173910305767468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 91269867634726) (lf 6376054863) (lf 6376054863)) (node (lf 17114603713) (lf 9002749779680795328532) (lf 17114603713) (lf 17114603713))) (node (node (lf 8486285992611741450374) (lf 112161863598126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 118753162035227) (lf 7449927751) (lf 7449927751)) (node (lf 3522863) (lf 1062931982679932950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 130854232637488) (lf 13356032135)) (node (lf 3288719401) (lf 6641602572536254922782) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 891797947497889800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1071957875511640072) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 16913031292) (lf 1107994367903793222) (lf 12013707411)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 1130533258775068692) (lf 8120967257) (lf 8120967257)) (node (lf 16712130805) (lf 666610813397794830) (lf 16712130805) (lf 16712130805))) (node (node (lf 1843359) (lf 136352529055828) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 819750794927980590) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 16844980272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 101165002522644) (lf 3293443) (lf 3293443))) (node (node (lf 11342766217) (lf 136351522422836) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575462789314) (lf 7896125303430559924288) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16711999657) (lf 1130534362850115672) (lf 16711999657) (lf 16711999657)) (node (lf 3440961) (lf 90165322580004) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 1107975676205858852) (lf 286725)) (node (lf 828755251310133384) (lf 112162400469046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 1144019866924728384) (lf 1646665) (lf 1646665)) (node (lf 16711753897) (lf 1108015258624950299) (lf 16711753897) (lf 16711753897))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 972885277557686320) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 7527055295275178770462) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 972862740790706184) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 810737553727979550) (lf 1071975465952673872) (lf 1220629)) (node (lf 9076653869361651826838) (lf 900812289685913640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 85222217875478) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712130745) (lf 738668407435853838) (lf 16712130745) (lf 16712130745))) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (node (lf 1843417) (lf 138004547862576) (lf 1843417) (lf 1843417)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3457359) (lf 9002902910864219226148) (lf 1597587)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 963882476215320652) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 639585919246123016) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 13086916643) (lf 1108015258624950320) (lf 13624500363)) (node (lf 11363716799950764785700) (lf 9371765731446508404766) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48933972254741) (lf 137998104920076) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 9076861008551869251592) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838725143) (lf 864785697394393132) (lf 5838725143) (lf 5838725143)) (node (lf 1116998273120764072) (lf 9150548923247225389096) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1071934784022118414) (lf 2056427) (lf 2056427))) (node (node (lf 125905424130181) (lf 105564391079976) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 9150548926545760272430) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 138004682702958) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 7305649325995941199894) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 1062940778772693030) (lf 10000375941)) (node (lf 1062952877763625100) (lf 14362001486) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1144037459110920270) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 8707538817509052563464) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 12214362166) (lf 1062968271664152664) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1134993975838146590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 747682759824424974) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213249465437307715638) (lf 738667310071709708) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 963870386419851410) (lf 1116999921649516590) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 9297978762848117375020) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 8707538824106122330132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 11543363628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 1116991671688085556) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 138001997496390) (lf 2007269) (lf 2007269)) (node (lf 3309863) (lf 1071957876451164182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 1071947978161913894) (lf 4764917767)) (node (lf 131404458745999) (lf 139653010145376) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464460) (lf 1130493675550572552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976881) (lf 882780298319101960) (lf 7449976881) (lf 7449976881))) (node (node (lf 96217938911367) (lf 14362001475) (lf 1107993268392165444) (lf 96217938911367)) (node (lf 101717107957911) (lf 6715398561528040243240) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 747682760227078164) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968363734) (lf 891789697402585100) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1302559) (lf 112161125417036) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1135001672419541036) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1071947981182058534) (lf 8523603999) (lf 8523603999)) (node (lf 139654890193120) (lf 747678907372978196) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 22542605918217) (lf 136351119769646) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 100061195911222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958119) (lf 138004547862608) (lf 1958119) (lf 1958119)) (node (lf 3522869) (lf 9076861016248450646038) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 972878685588357156) (lf 1106053)) (node (lf 7181033515) (lf 123157516910646) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 9150548936441364922432) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117019166727536808) (lf 1099009161364930670) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 11342520453) (lf 3416479) (lf 1071965570347876400) (lf 11342520453)) (node (lf 12282405043) (lf 9371729702649489375262) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1071941932593037320) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 7969885227341442498568) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704425477) (lf 774711505823563816) (lf 1108016358136594512) (lf 5704425477)) (node (lf 136901614297269) (lf 9298059825442386935848) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007624) (lf 882790749182656534) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712114393) (lf 738668409583337486) (lf 16712114393) (lf 16712114393))) (node (node (lf 1351717) (lf 109961766567966) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9371846805035894243374) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 135250333057072) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 8707754996888236507156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1071946878650286116) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 123158724870216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270217) (lf 1117004865827668044) (lf 14564270217) (lf 14564270217)) (node (lf 7315497005) (lf 828743704423596040) (lf 7315497005) (lf 7315497005))) (node (node (lf 1207006482449645572) (lf 11275624488) (lf 107764488208452) (lf 1207006482449645572)) (node (lf 101716973740181) (lf 9371810767442782191646) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 891797947766325260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 94568939372588) (lf 47830836371475) (lf 47830836371475)) (node (lf 499739) (lf 783720898397323308) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 101166076878884) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 882783597659455502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436549) (lf 11274977320) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 9372080992216517935150) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 891820488761327684) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9076536757075279380502) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 972878685722574886) (lf 13221666949)) (node (lf 61026184060943) (lf 17046683726) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 1135024762163740756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 828752500516749320) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863667727) (lf 13087801408) (lf 1099008063799459948) (lf 43433863667727)) (node (lf 1499191) (lf 9371909846634584522782) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 138001058480142) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672215) (lf 9076536751577721241612) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1543675913) (lf 1008905283517022260) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 91269867372582) (lf 16980386013) (lf 16980386013)) (node (lf 17114718399) (lf 828752501322055700) (lf 17114718399) (lf 17114718399))) (node (node (lf 96218610196615) (lf 136350985551916) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 9150593965840568942644) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 882787995705966614) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 8781623047872106397734) (lf 11208302727)) (node (lf 1071961176664260750) (lf 6420223629252828135454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806791) (lf 137997836484616) (lf 61028331806791) (lf 61028331806791)) (node (lf 202317522370608) (lf 1062924286098276360) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1171593) (lf 15033172035) (lf 9076770969544670511172) (lf 1171593)) (node (lf 135802505339063) (lf 783718699374067752) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 882790749048438804) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 1062926485121794060) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 12349300784) (lf 14967038111) (lf 14967038111)) (node (lf 139654621561024) (lf 891794094777827348) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 1333088032240467976) (lf 105565196386356) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 47834058006599) (lf 1116992771199762486) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 138005084799056) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7305793448880598712356) (lf 1597573)) (node (lf 11745452171) (lf 109964048269376) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 918844280784126024) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 630578717843881992) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812293645844612) (lf 3539325) (lf 130849266335792) (lf 900812293645844612)) (node (lf 16308953267) (lf 9150395795362336374814) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 1062924286098538504) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12080816274) (lf 900827139132686376) (lf 9076897092324469669996) (lf 12080816274)) (node (lf 106115288703145) (lf 9371864816135868874792) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 85222218137622) (lf 761883) (lf 761883)) (node (lf 2039993) (lf 9002749776382260445198) (lf 2039993) (lf 2039993))) (node (node (lf 88255274414894044227608610) (lf 117658348077086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 9298077843139431333934) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 138001998348358) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 8707836061681529323540) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 8781623046772594769956) (lf 2483134469)) (node (lf 130304812884133) (lf 13690847308) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 9372062994310682837068) (lf 5302214667) (lf 5302214667)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 11543273516) (lf 972886383511928902) (lf 11610988683)) (node (lf 103916265447573) (lf 918821190637289502) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827109511223) (lf 6051207673089068548108) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532435) (lf 1135014320024813612) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 810742496161595436) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 16980549821) (lf 972855590743834638) (lf 16980549821) (lf 16980549821))) (node (node (lf 8412526037914533249156) (lf 138549740404776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 864790089736650804) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 972885277557686299) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 891795194289455126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 882796791798988838) (lf 1006706695)) (node (lf 91277957880799342247591950) (lf 16912449620) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 9150593984532266614870) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 8707601867903835865096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598986) (lf 1335374) (lf 8707755023276515573828) (lf 9961593105864873598986)) (node (lf 34638307581975) (lf 6420241649148895789096) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 85221681266702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 891789696731316236) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1261056275651919880) (lf 918841539252813888) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1400987) (lf 918828887218683948) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 882796796832153638) (lf 6510338127) (lf 6510338127)) (node (lf 17114833089) (lf 7969732111551181389844) (lf 17114833089) (lf 17114833089))) (node (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1098987171132375110) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 891795194960723990) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 12348686384) (lf 13355835527)) (node (lf 35737416622125) (lf 8264898036627138740254) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 882790748243132424) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990771) (lf 101164197216264) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 16644595832) (lf 1062958370958999622) (lf 1543675923)) (node (lf 100617327796375) (lf 7379508369780556333096) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 137998642053140) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988264583256) (lf 8707836057283482812428) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 105014031999119) (lf 138551552344142) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 9371756733043346669614) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 108862053597232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1107966880112836628) (lf 3195139) (lf 3195139))) (node (node (lf 11342766245) (lf 12080283700) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 900825483825446976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1062968267570511960) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 101166076002340) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 891802891542118436) (lf 1597575)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 963880277192114248) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 639585917098639368) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3441023) (lf 1071975465952673840) (lf 11476770955)) (node (lf 29140480991253) (lf 7527091324072197799966) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028021) (lf 8707836055084459556872) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 107213658685480) (lf 1237015) (lf 1237015)) (node (lf 864792845495992488) (lf 963862685006069800) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 104576584825608356753915930) (lf 1071941933532561430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 8781397854696597929998) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 139648580960286) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 1008901980485697582) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 138003206307928) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 9076861015148939018260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 101166210220070) (lf 9463472261)) (node (lf 1062952877763674276) (lf 136353133035596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 139646433132622) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 828744803935240200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 13087653934) (lf 129754720993360) (lf 13758472325)) (node (lf 103915996881045) (lf 963857187447881758) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1098963530625744908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 738667307924226060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9150395803058917769260) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 972867689868099620) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 25841275035655) (lf 100067101294636) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 918833285265195060) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 7969885243834116915238) (lf 1543626759)) (node (lf 131403384971431) (lf 138552827412566) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 698136016694919176) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 747672310303211528) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480967) (lf 688195) (lf 972885277557784644) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 774711500119310376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 1071941932995690510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 101164465651724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 109962102161480) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 9150503889449974857772) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 137999850012710) (lf 8523604055) (lf 8523604055)) (node (lf 16980582625) (lf 9076536755975767752724) (lf 16980582625) (lf 16980582625))) (node (node (lf 8486322021408760414342) (lf 11677581358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 9371810780636921724982) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 118757658394704) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 1071939182068891670) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 134152767569968) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 7527046288075924013086) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644899552838074382) (lf 1130512367248523272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 1107986672530669576) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 17046986878) (lf 8707836089169320017990) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 864783492666884136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 1071941933398343700) (lf 8120901705) (lf 8120901705)) (node (lf 16712130805) (lf 7969660050658608447502) (lf 16712130805) (lf 16712130805))) (node (node (lf 1843393) (lf 138551552344148) (lf 1843393) (lf 1843393)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 118757658394672) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163))) (node (node (lf 101716168319113) (lf 138550545711156) (lf 101716168319113) (lf 101716168319113)) (node (lf 963880284776317062) (lf 9298077853035035983936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503794345) (lf 1071986464089030764) (lf 15503794345) (lf 15503794345)) (node (lf 3473729) (lf 972867685371478052) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 882806693040783396) (lf 548869)) (node (lf 1400875) (lf 12214452278) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 963875879145603136) (lf 44535120453701) (lf 44535120453701)) (node (lf 136354878750920) (lf 1108015261108060268) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 11342520455) (lf 3219847) (lf 108857020432432) (lf 11342520455)) (node (lf 11215908654132681343016) (lf 783713201815928862) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465225) (lf 1130522262853320712) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 900809546275553310) (lf 1098997064119550032) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 900812290088566824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007638) (lf 137998776008726) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130777) (lf 828752500919402510) (lf 16712130777) (lf 16712130777))) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 130852286480432) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 9076689887159191650340) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 112163608428616) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270277) (lf 1117004865827618892) (lf 14564270277) (lf 14564270277)) (node (lf 8389501035) (lf 8707502788712033533960) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 1099009158747635760) (lf 7453250302387237781643)) (node (lf 11363716799950764785684) (lf 864777995108745246) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610133) (lf 101165472776204) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863540) (lf 6051171644292049518604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5838659591) (lf 878307491996762156) (lf 5838659591) (lf 5838659591)) (node (lf 516157) (lf 9371909852132142661672) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1107963581577953294) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 109962437656616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 9371909855430677545006) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 138005085356148) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 738672807629848598) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 1071947978161651750) (lf 11074117765)) (node (lf 1433647) (lf 15033172046) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1144050653250650190) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 8781325793804024987656) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603750411) (lf 13087719478) (lf 1071975470918910040) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 1144001175227105310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 85221681004558) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672243) (lf 7969732107153134878732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870385950048390) (lf 1144021519413788718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130534359360454692) (lf 8389369941) (lf 8389369941)) (node (lf 17114783983) (lf 8781325800401094754324) (lf 17114783983) (lf 17114783983))) (node (node (lf 88859811120682653817520134) (lf 11543412780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 1135006070466002996) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 972886377069330459) (lf 1876165) (lf 1876165)) (node (lf 3326247) (lf 1098979474215436310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 1098969576328790054) (lf 4765048839)) (node (lf 855780147877691534) (lf 138555109113976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 891787497708060680) (lf 7449747505) (lf 7449747505))) (node (node (lf 783713206178758790) (lf 14362894422) (lf 8707836088069808390212) (lf 783713206178758790)) (node (lf 135802102669491) (lf 7084333443002902364200) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 85222083657748) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957968363702) (lf 7969885229540465754124) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551816850382935736334) (lf 112163272900684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 9150548925446248644652) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1130534359494672422) (lf 15101321431) (lf 15101321431)) (node (lf 139654890193088) (lf 8707610881700160389140) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 26940786663433) (lf 138550143057966) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026930679425286276) (lf 1135007169977630774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023655) (lf 130852286480464) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 747687701318516772) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1062950678135930916) (lf 1138821)) (node (lf 11745468587) (lf 136351656640566) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 9371909865326282195008) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878521512) (lf 1130538762373087342) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 13490004101) (lf 3441021) (lf 1107994367903711280) (lf 13490004101)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1130534357481406472) (lf 6510223437) (lf 6510223437)) (node (lf 66528305913909) (lf 8707754990291166740488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704687637) (lf 783718705078321192) (lf 9076861052532334362712) (lf 5704687637)) (node (lf 106115288719529) (lf 918826688598081576) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 891797948437413910) (lf 778333) (lf 778333)) (node (lf 16712114361) (lf 7969732108252646506510) (lf 16712114361) (lf 16712114361))) (node (node (lf 29140078370853) (lf 112160789856286) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 918829986730311726) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 107764488822852) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 972858889278717972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 1098968476817162276) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 136352864600136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 1135019264605585484) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 7231790284410349322248) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 11274838056) (lf 972885284000301124) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 900806792127774750) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 85221547048972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511283) (lf 7231790286609372577804) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 47832446984211) (lf 107213927071788) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007677) (lf 8264925065921484406828) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 138001058660388) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 7969876223440722624526) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028272) (lf 7379517383576880857140) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 7231871356900223533078) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 1062950678270148646) (lf 13221798021)) (node (lf 25841409253391) (lf 14362001492) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1144031961552699476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448981879698046982) (lf 13423370312) (lf 1108015263054217324) (lf 9961448981879698046982)) (node (lf 30239992635415) (lf 9150593953745941037086) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 882790748645785614) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672183) (lf 747674507178983436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972877333) (lf 1116991674574110772) (lf 5972877333) (lf 5972877333)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 137999849750566) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 7231862348601457147924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 9298167918430513791028) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 7969876227838769135638) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 9076861025044543668262) (lf 13355786375)) (node (lf 1071961176664227982) (lf 7379454321087469649950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523106831) (lf 101165472743432) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260282928) (lf 1071931485487235080) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1155209) (lf 15033983072) (lf 9076861041537218084932) (lf 1155209)) (node (lf 101717107859607) (lf 7895990182247599030312) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 891797948303196180) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 1071933684510752780) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572064459407374) (lf 117660831105102) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 7527082325669036064814) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 16845832240) (lf 17114587295) (lf 17114587295)) (node (lf 138555109933248) (lf 81369229557780) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 1333091880732491784) (lf 109963242962996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 98530627489893313900199942) (lf 1144014369366638646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 135250333057104) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 747687703466000420) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 882795692287361060) (lf 1138823)) (node (lf 15772016811) (lf 112163071557696) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 109956800561224) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 630578719991365640) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3359103) (lf 134148203872304) (lf 1006739467)) (node (lf 16308920467) (lf 9297969747952281223198) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 1071931485487497224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966046916740) (lf 918826688060915747) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 963862685006020648) (lf 136902151184565) (lf 136902151184565)) (node (lf 778323) (lf 82471627128854) (lf 778323) (lf 778323)) (node (lf 16711884985) (lf 9076536752677232869390) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274378863047984037892) (lf 123155906297886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 9371864819434403758126) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 12349300816) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8781623037976501747732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 9002983975657512042532) (lf 4630618117)) (node (lf 130303739076749) (lf 13690896460) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 117653516222542) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 8781316786604770230280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 13087637548) (lf 1071965575314260038) (lf 13758472331)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440148023) (lf 675616915288408076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145171) (lf 819750800632234030) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 810742496564248620) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 16980484317) (lf 1071934784022380558) (lf 16980484317) (lf 16980484317))) (node (node (lf 8412526040113556504708) (lf 139649252048936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 9150449850652492824628) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 972885282054144068) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 82468741185558) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 7969876236634862157862) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 17046683732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 9371954913417183887446) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 747672308155727880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873598982) (lf 639043) (lf 8781541999571487998020) (lf 9961593105864873598982)) (node (lf 65424633159703) (lf 7084324435803647606824) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 137998239399950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 76971183046668) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 153937533648916) (lf 105564055699520) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056363) (lf 918828887621337132) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 891803996086911014) (lf 8523620447) (lf 8523620447)) (node (lf 17114800353) (lf 8707601874500905631764) (lf 17114800353) (lf 17114800353))) (node (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 864791189248278582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1107994370387132486) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 7969885235038023893014) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309943) (lf 118759604551728) (lf 11208417415)) (node (lf 3288719405) (lf 9150341752166807830558) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 1130511267736879112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 972878683709308936) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570224147) (lf 16912769148) (lf 1071965570347958342) (lf 5570224147)) (node (lf 105015642742935) (lf 7084369471799921393704) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1130522263658627092) (lf 8120901717) (lf 8120901717)) (node (lf 206716307161176) (lf 9076861010750892507148) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8191210140077751713934) (lf 139646433083459) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671898681516) (lf 7084369475098456277038) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 138001997414448) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1130533263338471512) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 882795691481890852) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 7969885242734605287460) (lf 1204363)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1117002666804412488) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 828740405888663560) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3473791) (lf 1098997064119550000) (lf 13624254603)) (node (lf 64324987412517) (lf 819741999237611550) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 1130493675819008012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 8781623031379431981064) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080563219) (lf 783720904101576748) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120780468) (lf 1116985074618368040) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 891790796242944014) (lf 2072827) (lf 2072827))) (node (node (lf 95119098552453) (lf 94569274638376) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 1116988373153202222) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 129754721378412) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 6125057705276382412822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 882796790993518630) (lf 10000343173)) (node (lf 1062944631225090188) (lf 138552156323916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1008923970718318670) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 7231799291609604079624) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758734477) (lf 12080930868) (lf 130854232637520) (lf 13758734477)) (node (lf 134702322458773) (lf 1116979577060179998) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1130537656284774412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113039213253971786519461942) (lf 828752500785184780) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 118209782145159) (lf 95668451000366) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130522264732368932) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 675621311187435540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003282983) (lf 105564659515436) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 98961684283444) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1071964473856475204) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 101165136740374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 8781541983078813581350) (lf 2617368583)) (node (lf 131403384971407) (lf 139652339056726) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 698139315229851656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139654017663150) (lf 7969741112153366380552) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745222791) (lf 1597524) (lf 1062957271447371844) (lf 11745222791)) (node (lf 11437512780695877238806) (lf 774711500521963560) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1130534357884059662) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 1062950676525318156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 109964249645128) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 9298077842039919706156) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 972868789379727398) (lf 6376054815) (lf 6376054815)) (node (lf 16980582593) (lf 747678905225494548) (lf 16980582593) (lf 16980582593))) (node (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 7896107283534492270646) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 118755510911056) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 1098960780235767830) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3424633) (lf 135252279214128) (lf 1122313)) (node (lf 35737416605737) (lf 774706002561171486) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 85221278613512) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 17046683715) (lf 8781623065464292442182) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7896071247040891846696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048137830297584173128) (lf 1130537656821645332) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554745) (lf 6051207674188580175886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15033958558) (lf 1144052856904466556) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 118755510911024) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1062950677062189076) (lf 3326211) (lf 3326211))) (node (node (lf 12416524453) (lf 139650057355316) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 105558754050112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711983305) (lf 1130534364192292972) (lf 16711983305) (lf 16711983305)) (node (lf 3506497) (lf 1062939679261065252) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p37986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa408d01d0bc6060c814805b206249c440c8811109222143e2878b038e021416b815300523e9c8f18f52a4ff0bcc93a527d9032498c0e2527b8b5219d432e85950c2a40b293cd0290bd649de80591c724eb05447d35273808a478a938c3bf0bbe12cc1f9526f8cee1b02936c00d0032044a935c3d524d345f440952678fea206a932c00d00320aec08b526390921f12003c52b08bd00162f68747245216a432d400180ee3fbc03c901d0bc601c47868003000200140038249249e07140b287c70fea206c1f984b1096605141799030a4c300b47a980f90006078480581f905e63fec7f7814102ca05c49278f0ca4bf092c0e2525d8c8216a43515201877a16f425183d48a531ce41ad44db878e107c90044d989b214a426d519780f6465a92dc67b0ba216ca89cc3c5227149662ef84bb07e5495e424878e860b01ac04a430386060d1c18252558b8a1c3430652538b8a1c3c306525180ba025c005524f830609240e280cf249b1f04925c8730f3d49262638400a48f00440068140a48b00340a146ff8cf61bfc37543fb878e0fea165c07507fd0b1e165833f058d45ee03d917a966713141fd414982922ee41b48b3282930d8c1af8361167d05160a4801902891aae1bf855923b51a9e348868d14a5191e355859b0d4d191632385990c89490e2a584688fa321ac3e852418412095a91fc5d5036d48f633d86a4a4770e5c17e52398b62009a91bc0f90285065e0c080350452065a91ac67b245148ce07c8116a4631c8438f87688ddb19ec35446e98dd2168c37641df8bea077a917c391231548b61e2854b07d148ae16e889d0fd722043f552298bda1d1c373522785e61352912c2ad0221488e0c48211004d482e02d920aa443006c2d9521f8bc60fc61df83f0a43b0efc03383f290db218c436521b851a0d6a90cc34306aa08ea90bc04d022548560c385f10b65484e890878aa42307dc2f8806d03b51ede04287b7241f221c3c647dd90e61f72906d1ef1051482e1df83f12413021440888850f15481e1078266a40b12ac4478833910220ca433c71b10cd480e1e284292403010c1f351ff8b661c8c33f853aa3fb0efc0c187bd1022071c35b83f2a3f7109c30351f98bca18228fbc18122ee066a445c37d07511e064458781109a15da43fc6f50f071e0c43f51f586c61caa8f9c5430e5147c61de83d2a3df221440851ed8a4e14e423051eb8302065a395c71b0e5547a6133865ca3cf1c6c1b3872a8cfb1c8c33e51e58f321ee233ec67d0a75478e07c8112889f10cc2a0844ea3b7476c2bb51e182ba0e14091816aa3bf05741c480cd02d946f61be91bc8c5f0da4317872ea3bb15e48edc3ad23b3214c42a87fea3af15243148866a3ab130441b87ac822b0454008811a83fb061402085d3057207f40da477780161ddc3ba440380f2100a8e9c5790e8a4746894884aa39f213c3d1c8810f45100e1e384d10be6100a8e6c39f0e9d472e2e383e0a39317240fa860aa38f061c17781f903b947162628400a387171430451c1852a0d6a8dfc28d05fd46f61b183aca377007c0a151b981f2051a3a7c7210e9d46de1e28185009e009a8dac41d235121be107823a8efb1df443751b399be337429d51b18baa013c1f251af909220328d6c8870f6d46ae14d831ea35317a48d251a781f60d6a053c163014d0ff61e383fca34b0f1c1ff518d830e46328cbc3c7232d468e0cf8026a31b17ac0ee47a9a31a1ea28d0c64904d9467e23c919d8f0a1eba3c4c7890f511ca638d8728a337185c32c51998e42077c2f885f50e9d465e2fb83fea32b17d40ee5193830e077a8c8c0ff0281463e07c8140a31b2264425518b841e09b28c4c3c70805461e8bc8578a30b0f1c2fb8402a307061c2fb81dea30320243ccc8730f31208644c8820a2ff19ec35147e58a9611823c3c7870fc945f64438806a2f717dc0ee48359096209644c88348f0b1e1441247cf911a1f3a3c4c789109615e28bcd133109920e642a8838906f1e0c41b5177901a21243dd51758a9e119a8b9c36d22b120f64038887107945c634683670e5945be30b8640a2db2194337516b8fc6220444751698bda19628b3c20f04d118462f386068c1f183c2cb8610a2cb168c2d48658912f165c2cc865890cb225c44c8864a2c719bc434c78510d145868948888a2bf1c742b0864b0e7d4576183834f04e1456e0c4818b06b545661078240a24b1c743259124a2af10e429d51558e3e0dd431e873aa2a744fc1d55151a27e0ea28a7c19d06e208ea3f0c88d0fc145361e483cb0a75452e24b84c0a2930aac8a0514780f20ffa8a2c28d2281450e1b18a30a283083c1b8835aa27f44cc3fc513d8f1220d4260513b85160b7289cc5d107cd44de3da9121910a1ef2330d121075d197e32f85a10cc121661d488018f0e20023edc7870fb51dce3b988590b291f5e43587d68fa722643e9513581f2009a433c66f0e5e219c899c88d111544b638e912ca2631fdc897c8990f5144b62b1815d0c960e343a2816d225722843d8c8550f6144a644c8896a24f0dc411e5125870215843a29123875a448644b88990fed2afe2aa8559157d3bbe7768ed70cca3bba1d8c4890aaa15e21d7c3b1064e0eba88fc15d0ab20dfc0b5511d84fa193c338457d886e117a2bdc57d0a1e15ea88dc37b075d4466244848f184d445e31183550a75) (ReplayFast.packedGroup 6 0x3b47fd8f0d012e0ba47f785e30eea09241f9811f24a22052174c065077e34ec69c81870bd607740ed82f105d20b8c123903124b2204c40a888710e6201c3cf920101a640bc23a82bb205a0c9412e83b506b549ae0328203077e02540098029008600fc01e90171ea63b1407a80ed1ff63c343ba8fef0bd60774306925305e216d48179031095249ac92c52c789620512933c5e300ce060c1df80ed1ff63c3404b8249258e0c8c0bc8141028a03cc258800b07e6499c3bf52c78bc6060c16682f3039240c43e3926724e14946439879f019d1aee35d92468eeb178c0338183077e025c12492510efe1dec3ba87f51092221c40d87c50f3a0fcc0e48131019d0f9e1e283e6a58b178c0338650a5870fc4960c0d3257f492c40a52bd8b32197295cc5310a56134a95ac34104cd4ac621592b4a3fb0f1402491fc90ef206443b86c0a55f0ad419252ad89920bcc0a252ab85760c92954c2f306450ab615a82ad06b54a9e15d8114a53f183c2e3842ea49317a41e3842124914a562d285a7004d4a4e1df82d724b24a5c931d263103149861e385c3009210748fec45d07c9471622d84550a751b0e2e392b08ca30efc32887c68b170f1c2f384212389046e08d920f0b164ab42c581e10b6a16de2f586088b17483c2c5458d80b649c22c5c58d0b0e16dc2c586c30b6e162c2f492ae90231ccc3b346c39fde0164953458b8b1a161c80e805b0b1617ac2f285e71fde40b4408928d010a1e3c42487c5255207122c5d01d0b6e1b0c2c58811255e3fba2c5c05b0b6e4a34042858b1fde47f47fd458ba062016c2c5928d010a1e443fa881b24b24a547d346c3a03a16dc2da86c320524a4c7f7860900b6161c7fd91fd010a05449308fa6a3fb16342c3878f10921f140e2824725551b0e02d85b5251a02143c8878f0fea212440d87c525263fbc940867b205e16f48fd90168b6f40ac2dc9017078a16dc2f486c28b6f40ac2dc90170b0e407402d85b70bd6179c7f7903110224a3421380850f1622148fe8a2e8b6f016c81585b9202e16dc817858b0b0e4ae481492bd0f221fd440d9271206219ec94f52bd810a05440a9802920163e9c7a992bb857648ca94fc58b0b0e1e443c787f51092206c3e283f3250212c425a929f1fdd4ae602d928d084e02143c886518fea206c1f984b10a11046e08d8650a5671074305411ba41e046a93bc7f510f1046e08d880d0bd64ab243bc84910ed20362e181e10c111df60c381dc8d2700c425192010d261df4406411ba55a046c9599276a56f17a420e92b58b8e1832959d27b0237407481581e12016046c956cfef2517079c7fd51c785761aa208dc05b077e061c2f591c703ba076c7d382f105d240c492c8813110e201c08d927982a240a208dc3bf251a05347a9811b202e0f4e2e3928a823734ec69c83d3087e112c76280450236044c8a286ed803e030a328d2790ca21bb4907c71520151bb62f486ed2062402c9078fef030601642f092a7a54e1e3c42487c5038a091c2f48ffb2557092c93f902ca41f170c95546eda4f640a42f483c7255a3fbc02c92a70f1a221c403900b0dda483a958c41d0c0d4ab62f49293830e402c0fc927585e20772328d2751fde19443898701102149fe30b865c8ca340742f1805b20161944016928d1ea640a4408927f02a23e9c930918f0d7705e419146518bc6060c02d83bf010a482c3c687910f1e221c3fa884910b6206c3e283f3252e071412392ad20621aec2ca86130ca24a4a956c5e30306071412383bf255949d62f592b120161c648e3927520514ac62f59279255f170c955900aa5170f1494552ad8bce4a042d486750b2a194432e902ca55707e430452a38cf61ccc351529f8dd60bec7d35279a05649e493d9029253e3fbc02c900b254e1c543c68887100e4a8c8d4841d202e0ef401883d507a6480425286ed089640bc7a990311d8a0aec16b804524663e9a954c24b1ff51bb61de86eca54f0f1c04280290062405c20e92a58b8e0f9a951c05903061e343c788871092201c3e281c70b22178481891a9083a405c376c03107aa480425286ed205e0aec7a952a18e8e197a94fd27b24ef40a42f49276a53b085c1ad520fa02e1b0e20e83fe8d7f483c403458f8d86163c35f529b80624802376c031240240bc2e286eca533060c2f082d7038d49ee2f483c708420ffa93cd02b203a49ec93c528b809a4a2a94bc1830bc6071a942c5eb238d49ee02d928d010a1e443fa881b077e49ec7f79285206249647d385eb252b471c805528580b64a3404287910fea49ec7f7881b0e0e4a14178900aa50b17ac7fd9285252a176c816874722c94a561df83f309621ba43a38665205949ee02d928d010a49ec81885e303060efc3c687910f1e221c3fa884910b6206c3e283f3038e071435d82470b2a184c30a9293a05a4a462f2865ca4f7178c0c1805b0e0e4a3c3c7927b10920b343e281c6a51f0214946c0290062405c1e285c72517109c1f3527b8bce49ea944c24903894a1e0e5865ea50b0efc3759229096240b42ed83f2a5030efc0c185e3038e0fcc16684b10dd549e6814902b201649d480e902924f23fbc408870905e64a04191815302f2463c7a95283848e039a940c2f30e12179c2f1805b24f64984042527b8bc6060c1df878d0f221e3c44387f51092216c40d87c507e60714258824724f6)) (q (ReplayFast.packedGroup 6 0xfce1df83f2838b060c0e241c38306070a3a0c71d0e811d0e38e87428e7f1c7439f48458e3645c2396c71b0e590fbe1df83ee87eb0efc1fa472f8e361cba3a2c71d0e89200e37d90168f67200c3d947a790061e9a3f8c8550fe11fd642a88528f4b21543d2477f8fea1dfa3c8c7f50f211dee424877a9033212440c409990d602623e4c86b0f911f8e44087e28fdf22343f74779911a1de240fc88d103d1fce44c87f28fcf22643f3484390c621d23cbc8870f2d1dc644287708b2b217c2ca484190ba165228ec8470a3920fe421851c8fe720fc28e47f1908a14723f7c8410a390cee3f9833a8f271fc419d47798fde0cea04cc7930131002e3bc800a8ee31dc4005477b8ef6002a3bfc77f0015497639985cb24b94b562d48640a5a7178c033846f07e1483e030920ea52f019c94b458d88221632165c3c7059548fe0c2923e832f16ec0cb521f80ce487a8efc56323bd472e1e291caa39317ac8e4410382c2040a342c7230d09086e0c4821a83b7061c0ed41d9830e076221ec3c9087906de0c281b6836b06140da41b1830a06c20d9c18503650f8e1e283e287d30f141f446238e4a188a200c3c708010a660c58298893f0f2c24f41af830a06ba0bbc15f02ed1cee38f873a87cb0f141f243e1878a0f828bdc07722f54b262f992c8a50b01dc942518380f6460a8d8c3c5236145562a79154a5a301840338f02a59f0d3c1a482fea59b098c32f52cb8f36201237fc0d9004d091617986fe847f08fc1a08244a55f01bc8d252a5812e034a951c5ef23494a3630b863ea51749a41f8417382e605028fec5cd23f945161cb9144a42303fc0a341dd83ee01b40c392110be2097413081dc876f0edc957527d8536045a93cc06d03ee21e23e3c7f50f8d49d63a386e8a4bf00fc8f15249887211920eec1dd05c60d6a80ec5ed203946560218429060945ee0c382fb2329451e0c382f10bea076243cc18710f12cce2f98b32a0632134418c88d10613fee1df8ffaa05f19f429d8101093d40b60c1825103890f561de83d4838f060c0e3502b86e60d6a814c183241e094493e501d8e8e1b920efc077030e0bec0ef50178b964a8a805c04d004d3c360c38f0c9ff712d41f94fef8306497a7d3c5971ea749b48d24f0d85de45ea728c075231121e62fa927490ef185c3a386588f1f01348f146c590921e3c04243ff80f64612000d01d000210142f483c71f4e402c1ff870f205e1c2481886771fde178438c90290de2060c80e8001080a018c25b82d70d8221d443187c3038e07840a78f530d8a394403788068d8b402c43b83ffa03a17a41e38001080a1b141ff8e508d8b3fbc945901d0bd20f1c00084051f4e1b147f782d724f240c2430c7c70b2a1fd4430485b80f24922362c0011ff64b2c2e39017077a170c81585c5205e16d47f78059030640742f48405254a01d4786824903821efc3e388870fea216c43c91472062178433b85950c2a40b41fd84b10d8a1cf444b5147a596171c80b8001082e4a348144fa7a28e3e9a965c001080a40742f48606a4f34a3493c52c9878e01e42688400a51b40742f483c7259200027f7d01d0bd20f1c0008405251a3fba1ffc06f07fd4b262028b32a54b4074000928f880a46a2946c07b07fd474e2ab91d2a03b40749468053254a1bc49478e5100d601b40348fa71fde3c340c185e320161c64384870f205240c481784b505ae19dc360887510c61f0c0e482491ff54a969478e512016000410184050c1d4a3e946800d003a4074000840508164a9480b528da03a0004202928d20161c6494752c583f60252958c16502854a3680e8001080a402c946928fa05210442048e51202e080c02180948f3722143cd528d800210143f64ec5803e039a403c03f01291fb62c2850c823722643f6833a8003046c403800090ef1c6493c480780ea3c340378e5100f23e9c03d8fef00a6007493c8ffb084217a40f3928f0f1e21243e292890bc22ccc81846c38c0216ca190c5e90d85000608d8053203a402c000806b00da3e9c7f783210bc61bc438c87090e1e40a4818902f096a49c433b82d710ed0c860368fef00d23c347fd824900a601ac7d385e30306080c1df928d205212d41f988131032221c42488070f8a072416682d7064240c42f392b1202e053c7a982bb205e480401b80ef1d894a360368fef00d23c347fd824900a6178c0c18203085a4b140e49267859a1ef61dd83228eeb03d401987748003046c80e92671fde178c728900b25923fec0388f0d00a6079c94487bd110a1e2c042928d000240a2944c18303ce4a22964ce511f4e0544814928d24ce40747f78053251602142f183bf0f221e3c3fa884910361f141f98129252d49de33d86e4a4cf499c728526b88ea4b04907526780ee3e9c0068019029a044c7a952518b86185c321520f8bb611d41f842e98b52197208dc11b1ca20ba469dc3c70bd210941ff4d39830e45ea439d24d01a51e7e36092770f8d0ba690782e88b13162436046bb86da08ea328c6d509b10ba680e811b1ca2402c10182e91f4e4a147f78651085a10ac814901701de3b1401b92668ca30ba47d392851fde080c04a8029007a3b143289267205119469428fef0406025410185e300ce060c35d80ed059a3fec78682490ca20722174c203077e0194935842d085640a480b814f096a3d4c0778ec5006e) (q (ReplayFast.packedGroup 6 0x109497f8ff9201219a48108f158e2a3a9a787c001018e109421590151ff2101478580ef1d853c2e124805f012e00dc22380d30f3a45f43cb91f1015e161c1408fa89e130594781c57102fd3bfe44b91f89df3059481481c89d4f179460ec5c30c11306690f920d09252fde25283d097eb1c2c92e4b518b8a179c37e860896130e6c1ad46efa2ca1bba54dc5ef231103461de8097088e034440283d081a31e6c3b880d101e64ac23e5c093018d1f0602f924c83ef1c1493a412d8a96117a063c00125ba1f04063806d202e1f2c77f8f0b00ca07dc04a8029008600f401f8f091d4e3be422385eb025a49547838f1524f216f42548f1707ae49a442941f783ee3c1a3e5c0c700da405c3e092dd000207ec2f5809503b600a4021803d007e091c3d287cb08de3d440a79289203d1f2e00092dd0f82031c036901703f602540148043007a17ac0ed82470f4a00fc5828a9b0f9604b492a8b090e32183428585c302fa08fc5a8827f17e92c2602e82470002401c75f92df1e9a404c04b84a91563034c96583d0825b17ac0fd812d156249e49298b091eaa40e481b84bb09523072584c4b5029e30742518f5a95633d340a7900c8f9701747fb8ebd1e962c2404b844724aa034c3e590029537017480a8ec31ea2402404b902f24a6034c81287cb8f3a12a42de917d07ad1e967d28fa31d6a11bc0308097088e07b697580d2825b3d3c0a79018818f1f0496e800125fa031c77f8f031e1604b48eb85e5258a3c1c9298f1503da3c3c38c860e83db178c03184b507e6205c421860f0de21c2478b82d724dd04b60638f0525fa3c2c96e8eff0f824b1458292d7059a04a41428a9b02f22fda063c7c125ba01fc0008ab126160efc2378061018e3e7c7f38b0501de3aec04b81ed0f961e9409680d10f3a492c40a83f107de164c25a81210eee00cc0ad412d812e0184237812507de2054925827b01a5031e985800108de4b743e08ab125a6204c40d87c7262603bc97393171832178c0c18061077e12ec0968131039209240638ebd200a1ddc98880370b8e3fda98bc00125ba1f04985846f262603bc97392d310361f1c2f18061024607241248ff4a62b16f41ea5313a5a62054925806108de3e8412480d3012e4c3e0778eb4a6174bf400087c1156240245efc7150c1d2ac60f08203156211bc7f4806125023fd2558c20325fa402254dca9b1562048c5ef4a9b8252049454d52fb812e3ea2584cffd029e3d2a537cb09024a29ba97bc24903894b161018f0690e7178c12488728017002c069502f887e111c80a83e380860f8a3e0d2890f813ea612491988f8300047d487c11e1e4bf42068f0a9f5340bc02187c380da4b123e0c001205e010c96e92f725fa3ea42e3820300ba03bc98592fb012e4c443e0840d08de3fc481c85e3049212ec06992bf07e91f062e3931100ba407c7f68249261e409c98282d703921f043e1924b1086034c97f85e52272183481286f124dd4c462f387090c194c3e2eb85e10c1a1c2481352f780024bf497b530d903204941fa530b9ffa10347fc5309973604c45bd52778bce1bf493b53078b0e47c2005d24b00154c1625a84b7204d40be97e902ea6070a0c89253019d6a12d476352ff88e211bc81152fd80de0ff297dcec3081a3b1a97cc56f02ed4bde804840d20193ea67d4840d1f494bd621c80a6a5d334d469b853aa2bb0e5c8ae52e5869e0c1a971c77b0f894b76000806b25ba00440148043007a4ba40a1814702ca0b3497192e525e63a9c7848f05088e4bdc9688f0325ae178c8eb85e5134e3c1c9298f150b7a47c4402912125e94bde9428f06a5af4b4478192d7243e178c40d87c725eb09ec0e452f388de018497392ef22f617ac0ed824701ae1e74925917d102a0fc42c385df20363b34978c44723e14bbe030846f1d763fac970809701a24bae3ce924b22fa20548f8858707e14b9697192dd002201ac0a18165028e4ba41fe803f007a010c01480011e163b0c80a8f51012e111c7fc817b25ca17ac97583d110121e64057822720424bb62e1860aa5d71294282901ea5cb3fe47858ec3012e0b347f6900900be092417980cf204e492c2f092e4a5d301ac1fe92dd00860004944902ea5cf018496988152496034406b809704923af2972c7c103914b8e04692dca5c33aec2238feaa5bf401c2238ebea5bb01ac00083fd012a07840fd82031fea3fa478390090bc6017c124846f038a1f0492580d3012e03bc75f52dba25e05aa96cc17d0a154b5e90f9293a4c64a5a944c5850e26142a940c5e3049245c68b8921ea4b717341f2525980661dda927c6010e0e1c3434285b2a49b4b4c2f1824922e148968b2901ca3f717948cd51d788de11b4789519981a649340e2517190361f1c0e251178be2076a817d02f203e101c80c502f8826103480a487390e60722814c2cd0289405e2fb84009133019c940488da29a40ba443c0692349221602f924e8d27105c34948818e36475a43ac5db205121ae0c3919890c71c9488b485f80b24a2242ec3c524b52156033929290a70efc92c484981f64892317c71b0c5d113e240844e908f171c8fd416782ba059a0b6c15d02d91cc638d8730832b06040ca419b8302066a0c9c181032506660c0819887a30ef41e843d7877a0f5a0b7c15d02dd05ae0ae816a82d305740b441c9830607220e0c1830381) (ReplayFast.packedGroup 6 0x176c01592528c4710dc31152dd851a0c0296bc5bd09524b2e1ea92c5901e1e4404252bf880a3c42958c049254b171c1f3528b82e23f92944c075235149f62ee805924eb0944937c08524b3484c0e2525388da482a785cf0b10e63a9485281e703d241bc867903b250a012c7568fe4a49b17a438c84210c1946564398ea5029a054c7f2885b221d460638c8608a22f21cc0a68ea4a07305347f2503790e63a940a690cf056e3e7281ac41d07c940be2fb81da9e1721cc7528f0b207607a4852502990e63a947aec40f22153c2e4398ea5219e3c2c83781e721493c2e0f088731d4a172494281b51fca0adc756c14d1f3921ce07790292216429477b8ead219e3c2c0218429012a014c037806d00d244048378f3d08de025c439871924cd3c2e8528ef71eba3f9487783bd006e111c81780ed1e7a025c02e903500de01b4880906f080e11bc78550359eba3f9477b90a5100e02547ce804101ea40ec0c082230ee21e54057502f885a3ab27aecead085a3bdc7569029232a43bc8528305008240ec11f8f5d0446442c223846315b540a610190cea04f017c97d5025806a088c8f550238ba606d280dc041012940261b891589d5b3ad47564f17817e118a789c06d01293ab6880910f1d5a10348854ead9e26442c756903b0402172478b910101de402280ac201008201b4766500988de429477b80971fd6444c803c5e50c153fee2e481b29e2f442c880809301123ab481d80411c16381c76685c920de06d4867842b21de1014756903b221e07f415b91151f3a16f401c8fa3100a47bc9698f1381da3cf2756c0ed221642947fd8fe51eba3cf478b806b08563c4c23784711d5a4402789c42b00d6443c85291a9220210343e08f1316093fee0778f17031a429477b823f0446401c885900900de010c7fd90cea0130474887910109b212d42068b52a00f10ac78bd0ef0076170488790a501da03bc79e910b1dee104c1118447012e3c5a7fdc20301293e9603385e31fdd3e8e25283d49ebb078c7aad06f250a433a7a8c4b5081a0fca7a4c5e50c0d3c4e0fd906e9e2317048f5917707a93b362f585c91d971df40ed81b5228a06ca764c5d503693b061a482409d7717540d94eb580de34ea756d2a3222534de03791a897ef0f4c87747e9a35a0662291c03b24fa066214ec78d0f1646b4890819923d607140e38365053a11a610483830ef21fa416e446388c6148c2344ab18e8e4892438c5e300ce092c23691708f9700e45fb47a584c617c48c946ff81f21bfc91b458f84c6445a1dac399060107b614d811481ab01947fd40c7818e1f2a068c16502fd031e06881fb00da03bc2f581db048e031c2158425085a1014000858f08de018406a887115620ed47638097088e00dc0f643b580da07ec2f581db048e03bc2378ab100c21e949808eb5193a327c1f78813102a45f492580d3029e000c75692011d963afc38782bb03ba0ed419247a580c211bc04b803701a61e9492584b5102a0fba558c0611f463d2495f83ee90e303542c78061000211bc06881fb00da03bc2f581db048e031c216840510e211bc0308f11102a492c06980971d92199c75e40d58b1e0184000846f01a207ec03680ef0bd6076c12380c7085610b4202928522f603547639039012e177c96140d580c211bc69b8ab1246e059406a92f3249600dc40a92711d992ac675f806108de025c01b80d31562492c252881524e23d7269bc0611d82406c04b92c124e121c681a8ec7241e025c960458f81a207ec03680ef0bd61df416681db018e10ac212840500023aec80a8ec3012e111c01b90071e2609747fc8f552042185c75386590de21cf436790271a6e3e94982858f10e21e5c0564d378b8607ec03680ef1d8634dc69a85eb03b61df41cb82f506b63d4401f9008a00f10ac212901503f601b40778ec3006e000422380971d7617ac0ed8247080a401c12e8ff91eaa408430b8ea720463e9402e8ab109461c2c81250238b8607ec03680ef084a3b0c21590151a6e34d475d85eb03b61df41cb840500020bd41ad808f1ea2402607c81110e7245143204f51806e111c7a884a507a220243cc8739015e087432050078002408c3338ff89f47406425a8fa29563025c2238ab09fdb15dc3f7884c9fd70184907824d25813e7e14682c09eb745f48f84f499f463b0402e92a481af085c2d940d581ae002406a4f13a30a4bfa788c061241e0fbc25a8faa9e1f49a49074f078b4218fa77cc09d04353aee212842d203d034606887cb80021f2c78286690cce3c447898ea70e2a3c1a068c0c71df203442168ff081a3000477c8fe71e1e018423780c7080a03447cf84b507de204c40a8797249610ac0778feb1d764b8404b8037015e09dc06940d1880a01ac077842b1d7601842378feb25c200dc9778165246e3d2425280d107a2164c9454ef99e1e0184063840500024b4c40d87c70bc63d6c12481c908de205492580d702463c3c03080c7080a0004969881b0f8e178c7ad824908de205492580d3012e3be49874f5b9e1e000406384051eb63e842158ff701de4b4c409818300c211bc1df92e71d7a025c01b811f0eed3d6e96988130306018423783bf00d603bc9738ebd02ca025c91b81431e9603cc92c4ef99df2035a787c0c71e1e10947f64f558b72025c01b82271e2f02bc8c091f09e1f000406387cb1e1e)))) (q (q (ReplayFast.packedGroup 6 0x40a68b687448ddf467423d45ed8bda1bba7f2c38d0e8644ac0b64f9d8ca61d127add16b054d18868998844814b0904052862108793d5628b84aa9e7b0b24785c34f04793bde2a3868b0e593b161c8826c9d5b1af43a14ea582520b72705c3871c131ad43a14e0581c209b2439c5eb03b120e63ed88268f2720e44504523911e1e0c37c4435887a14ea16ac11d0d5a0c02167c1cb04cd0a762e481b084431704812421f8b9207b602081b282eb171c959412f8b8a3cf204cd11303da05d47058bf7220202642f1930520dd026687790291eb63ab488981ed1c162fdc8808ec502ea3c2c06288731d4a3814704829d1fca42947ae90cf03f241bc0428181077e1e343c591ad224247bc8f5929707e20fcc110821f05aa0b3c09787930eee10d404c429da14a382c7aa878d235a0a747ce80f921de40a47ad8ead1d8a3c2c4398ea51eba3bdc0228523008a4a927aad0291d5a3d5214ecf5b1d5a444c0f68e0b17ee440476281751e1621cc7528e051c1240a486781f920de178c88b90ef053a0212877d0cf1eb6382c88985e50b6a16fc96f86069eb73d6c0ba503b80e244d2705c4051d8a3c2c4398ea51c160214756d2ff219d382e756841d22021e2c890903b23de442c213910f080a3b140ba8f0b03da433c0fc906f0bc64a5c7a88e0aa0773b1478581ed2226091c131906f2073178c0e2502b8d521a8c146902a9c170fcc7058fe49d5b3ab48524f559d8a4c5a756c8731d4a3c2c762840521de00c47aa903b0b823d747568ef69ebb1edc8124f559eaa05d2705c2cd0962382a7add03b1eab07fc8674ec590e63d5475247a580e61e92705c1710fe301c4762814a888704a494b433b80ae02120bad0a5205221cc752911303da163c83780591e1605d481d802f010a1e348d6833b17ee3ab477b90250b821074877433b9eba44047ad8e0b222607b42c7906f0bc640a44398ea502ea40ec01780591e163814704920b010a1e343c5917d235a44848f791eb03324a5c0e283f306ca0a2c1c182090ab60cec213910b21de11ac8f883d50886125c3f84f5da2023d6c88981ed0b1e41bc2f1902910e63a940ba903b005e01647858e051c12443c042878d0f1646b489091ef23d6066494b81c501aa11a61b2828b08d13d6e0ba903b222616d42df91151e7b179438586089d5b03ac0f64e0ba216444c2f281ed0b1e41bc2f1902910e63a940ba903b005e0164785860b0b6a171c877920b010a120c7ad878c97ef01d49514175a22621cc7528bf702ea10149518f5d220105d60ba8f3d1f3905d65fb81752202444c2f7918910e63a940a9910f098e40e20bacbf7222607b42c7906f10e63a947058e070b923cf47ce802d219e46547568fe526020aac15c82b3222a4b5c0d9928b206e43bc1e2922306b605d41758140a51721cc75285e300b23c2c0f68805224247bc94b83f3059a12c4945814aa5af21cc752802d00b23c2c02792d721dd4c062e481b5009e011c77b90ef1e16442c23192fb888e26a2756c8731d4a3cf47565195a19e21cc7528f3d1f3a172488985e503da2fdc0c28e0b1c0e00440da82ab05720acc81c8025003e040434285b30c3e0d6c132817501cd40de25493149e7b012c97d46c58d8a1f125fbc1ed00e23f9400685c9206e06d22c7c0730b1d07b64398ea5262641bc8ca81ed03ca4c3c025903a83db4c044398ea51e7a01545fb90ef006202143c59121262641bc99d90cf260221cc7528f3d00aa2fdc8778031010a1e348d691950b0e4ccc0f6903aa6774bdc852530197ee4c048774bf7a32a01349878bf707a6443a987d195262641bc4398ea503ca40ec97dd2fb219d2fde8ca910b17ee4cec8ca804d10e63a9479e8055010a05440178fe5219e4c3c81d533b8f1647bc8ca931320de3cf44398ea522162fdc9699101083a4cea174c5a305d14cee8d4807902a23f928cad195219d3e8e01684171f454ce602381b2a66f17248fc5195a32a3e728d5d1ab03314cd6934921ea633175498c519590e63a94016931320de3cf402a9335207607948ca91010bc6429497b87c524ae3d740425335a14a07fc2e491130bca21cc752802d262641bc79e805503ce46540a99101221e178c38c885f0c1a4cbe3e284050d894c4e4398ea5219e4a147f28ead219e4a1485288731d4a4ccc81d81e9265e4c4c877533380964bea989cfe510e63a941e99312a65f433c0fc92ff10e63a9479e8055265e1eec92b8085080a105c3078719221d4cbe88990cf265e44542df92ff03db07b40cc4523a1de17042915331808e03c2997c5c503f21c3c8fc532d83ea06d208cc04502314cae0ed91450ef94ca603b82ef0ef94c9e02585d3057e06d2992c5d5009e0fa2991c6f106494c8630f821aa63f16a42cc86a8a63b00ac98dc05501094c6602783e6a62f3c2c43980851d494c4e0a8910ea51721cc752814d25154c3e07c82b7856e0442985c04f1d994c160fc90cea273013489c4f5580ae01647aa8fe497ef21cc7528419082a2fdc8874ecd83ea3b327f7c5dd1fdd444e85291130cce442a814c8731d4a40a488091951f3a4c0487783d3221e1064885530190e63a9420a910aa5ff21cc7528029005e00b481d8f9d25f707fc2e492f3856e06d2978c5c50e16181a977c07923514bae21f92e78b8247c293ac5dd005649d2970c5c125e14b7e3879114a4a7) (q (ReplayFast.packedGroup 6 0x1aa433d8e06a77b1014042815300b637cc20d8dcca76f025c057400986860d5412093a9279e00249db85390a4e4ef42328c7f044e11244e153bda76e14e4293804308ce010c9e153b78a72149c62d8043008200fc23393a70bca4ef49db93c7085a49541018ca6a78f325c6558cb3094a2d5a9decc97193a32ac1a18351197a0b249e8400980124ef2812c30d0c11375602d816302be039c1318ca116bf079c5aec5e324dd002611393cf275200a41a1835504820d449e3818d0b7607a49eb800900b63d74205840f1b6237ac02682c919e60a844dd4009a7ae179403f8029001210140788bf716b900260f485bb204a1eec92b87b90f32089c7ae931d001202bc22493b719aa370c20e8bf696bb149c1a1873b03d216ec81287bb235e089c0148355048237549ed87130a72149c42384671b5a112c1eb8b5d0d162d7a9edcdd5031a0d0c1a88dc9082e36b402682c919de0a842538b36a7af07a42dd90250f721e64113802927ae02bc0048f5d080a171403f80f117ee4f643868f48a7b34f646e184191b914f6620784111bb94f5e0f485bb005211249db93d7080a10747ae805b1b854f5e21f91caa78f089c1a18355048214e40b0852702c64f1c9eb91b703fe119c4e1844b1b1d4f2e96291f0a78f4f2c9e393d78cd200029e3c22727520d0c1aa82410a7205842938163236e012c2e48467278e4e8c9eb81e71aaa33946b4844b09522d5a9ebd3b715b54f1e1138d511b1e079c9e353cba7ae07d49e553d7a79e163c9eac07f01e14f0e9db93c2a7a703b413653d189520a8459b53cf8cca19a46f353cd82c2057c0a68d2d1a020bbc0a053cb83f234b29c2c55927094f260268ce29937325c0a68c9aa78f112c56d53c581ce46ca9e1c22713854f062f581daa74f4f049d38cb4a783088c1138d40a77f4efc12682491ac94efe29c852f0a4e14d4662824b23654eee0b1815f01cd4eae0738cc6a7530d0c1aa82410a72149c9d48d8319464eac2328d29045224a42248d78a757328c6c1834306aa090429c81610a4e058c0c291b7276a009c2338d7103c20f1c22585b9006e35d49dd895b23e2024c4078c6b0f224eaa9ddc40b040231aa9dac16102c64eea9d4d3a9276a089c9dec669195d49be0b1815f01ce091c93753bb836606142ce8026a76b0d0c1aa824127524ed4293853908ce4edc49453b986fe0eaa494c16102c624a44958026a76f4edc224844519554ede657844b1b614ed61a18355048205840b183c5276722cc01353b188564ebe9d781e303d2319a9d7cd2503ce318a9d4c34306aa09040b08163196a4ea401381851a82088c496834306aa090429c8527275e119449453af8906378a9d4c34306aa09049d48d61196a058c0af83c5078e36ec6e680370bc6019c9d88d41044617040f191eb275e1ed29d8cd61078e373403385e3078a36ec01b859d02c6057c0d981e10402322420580850f164ebe89092f7250707149418cdaa75314e40b0852702c6061c01383c50b3a119c9d48cb5275e35040d981f11b3d4ebe1e28dbb044624ac9d6c4471bc54eae02d8084a753149c29c83c508ce4ea42938539078a119c112892b275632ac2228caea7570f149d553a98b3a0f149d4822712564eae22584491b614ea664e81b303e2329a490c16102c6248448f8026a74f089464e53a5824a05a29d1c2b903614e862a191530e5d4e7e1bd82d907561fac3fd539d8e4a187429d539b8312061c1335399826a04ec0135397842a09b29cac3c50792117a9c9c54108a14e4634d86a10b654e3e2ab8e0923a215da9c6c5a30b2e1aa29c5c42f0bd24622704c3871c114e263d4857aa70f14c429584d6a70b05b49c1c7a90aed0e4e1c983a10ed94e0620384151ce512be24b84e5095d4da61c69368a32b0d8413a938084df0d0419e81cd232909ae137834904d54e06104822ea6ff125c3f9537d83960c0a9bdc1cb20534b3c13448918b9206da3f1c4832051130635984c08fa31a341b4862b0e56223c44887e30fa24d929bcc5f503b14dde2a188448207126c08153758412033412b5355a6aa223a9b9c64d26e30e342b28744a6af4d5c37c536f86ca063c154483984ae20e423d536d8a921cba9b5c2ef00ee463a9b4d12b02dd468606291a08fb31f6412b536786520b623ecc7b10fb14d96140818f045a0ce415253638c9a1d029b0c1cb04d14d7e1a0833d067e072c134874705fd4d7614582a4a6b714fc2788572a6b306c42e985cf0e7538262ab8e088c5f13c425744e38a9218ba228c43308a1130624b84e3098140a61c0864b0ac240a29abc78711054d5641984aea6a7075491d51358aba44d29a8c3810e8545ae2b0916aa69f0d9c348872ca69b1e4c260534381764d0a9a5c20f073e09b29a4c563071a45aa9a3c19d05814d163268744a68702d40135341833a081299fc28d05894cf62958464a67717341f35151a2a21cb2705c5651c154c5e31483a987524c5689f872ea61f192c81453058a621192980c43308992196432866a85b706e416d4f5b86ce3d6c39652ff8be2076296fc07304d94b5e241911ca56744a43a2528b83aa465606f8266a2db2004441516b8c961d1289ac6b30e85445e11d85cf036944560ce910f22271ccc11e510f833a0b0a885c1bb05b54406219847aa1df01cc01350cf91261fd42b950a5817e0902837c2bb0c8d) (ReplayFast.packedGroup 6 0x614013804b27d733940a681531a06216c6af53e980564fa46ad8d551a4a0884970d17725c14fa60158059010a1e343c591ad22423fbc6a282211b7d4f9e6ad8d551a4a111c1118b4ea7cb10749d453a7994235946ab93a719894eee13493baa7c71c4c30753e1805600c465553df83d234b2057d1e5015d4f760fc8c6ea7b70d0c1a885eb03ea182414e93b50efa1a74025830d05894f5e017802b19394f463a88658a79f07a4110520980b648242c653c38bca19629dec75502fd4eb63638658a757050c18053a997ee03c292ad255029a34329d3c09708ea3faa9b5c4b102854a8e02d83f2a52b0584941c04b022549d630b9214a4ab05840af84c7028548e60d3823aa04b05840894d3b82c2058c2d79238836316141dd817e829714e40b0852702c606c40a58027078a35e42308ca3078a35c422388d292d307fc6b6414b829635f41a18355030a08ec2d681b1035a170c29c852707ba109c1f3414b99460614694803506860d5411d85ad036206b42e1896903c234ec202864323da10742158d7518d6016c0a5878b010934ee0c2834306aa08ec2d685c30c860f9c8f6496992d231ac8128d3b1ae94096812840d1af140964b48c6b194606146948035036206b42e1814b100a30546b892e11af1305621583e68297061c6a680670bc605840af91ef01aa49c41f98d051b1a12c40a582f31ad925a60c28d29030e35340f288ac8d2705840b1929483e3105c3c6878b22fa47bc94d858d1b161bf46c641b1836235c460a8c6b24aa35f420b81f103c200a40098015035a170c6518d7923da111c81289690c2e3a9c2d9863f0de219d439386971b1616f434949699afa35c41de85c306a214d46c386090e161c046c586851b1a16f425192010cee16cc2ec8969100a184c3b95025982a4094078525583e207840d88d71194606b41aa834b1af247b42239255084235d492b85e50bd640946c38d4d04d2331c2368251171d495e2e187130c11495660a81ad03e207842e180f10c1640961aa834b02c6057c2f285eb1c0309a40734c15835a06c40f881e1182a35f42168d710b86328c6bc91ed088e38046ba8407144d38069268d6c982b35c401f8ce7194612946bc91ed088e104c0478c148677129458741f183e235f40d88d7119460cec6358d7907ea105c014815f009634a4970880f0f2202140a880591ada34149b58d4c87eb054c673433b836235c40f88d7d007e339c2528ca31af247b4223808d161d07c60d88d7119460d541a581f10bca17ac2f48d871a9a09a46ba833b18d610b46bc91ed088e101c0468b028677019c0b1815f081649d49d541f1836235c401481ad19460d541a181f1007e012c635823b1a520fd46c38d79082a494c9708d75101e216c3c8833b1a09217e20284211aea494c6bc43f58b8614e4293861707bb118432141f1836235c40d685c3194607c430b885f085a35e48f68051088e190c0cf89a883e3339c0d88d711946361c1ee804118d635e420a925303e235d21eec1b1035a170c028842d110d06c60d685c3009e010c0268d2918d6339c1ee81b1084e0fd4443c7130c0d217e00980150b860d4429a86170c0e493c30543f599ce31ac1aa834b02c6057c2eb85e50bd617a46c38d4d04d235d402c814d1a0a0f842589247059a4a5c3e2881907ea11d49d543e182c2057c0a143dd83c207946b68d4d250a17ac68283dd029e35f21eec4270e3218320d6d3a9001206b46b881b1084e14e42938465239507c642d814d1a0906c60218c6b009a06c467341ad8012328c6c193a906860d5412085390a4e0f342dc844b08ce0f841148d290082012c6358ce7035a06c60a98d7c835b012c673804118d600a40d683dd23e2201489081f10362174c6c584a9146d07c60258ce7008231ac0b0815f03c205346828d6d248e050c0f882cd098e353494b8d7487bb101420583dc835b0104635804b06860d440d181ad110e102c6ba85e9249a217c1624887944e012c673804118d605840af814d1a0a35b49238143061214040bf485f880a105c92a8d7c87c3149c29c83cd08ce00246518d8308960d0c1aa824113850f768d48d7480134ea41a18355048214e42938009196a0f742338dbb10be322402093a707c2023c6e68de3088e101c5a743e180124ea442f8c8907c2023c95143e180124ea442f8c89008235041ee8dbb196a221c01483e0910f0d541a581e103c635842f581db084a221c136485f80120d0c1aa824127520f746dd8cb50052495c6a0804b1b76495c6a08e0110be101420591a91b9938062e481e103ce06c46b08d9f0bd640943be485f9b76495c6a085c919f24ef43c6878b22fa448481b8e0127864eb46e6885f1ac207d49d18d9e90bf058c0af85e310be4a0a9d6c5c90bd24eb438684210c1a4f1e0ff8d9ea75b33e46dd8df3275a1f2a9e1c05b00b2015c6e68d611a3617a40fa93291b3d4ef60a9814d010a37cc68d805b10b6373292bc1e904421eec92b93bd1b9a016c2058084a77b07a41f0c2210f7646bc94792e11bc50f76014804f008601349d38d41191233e40f483dd07c2054c6f98029029a346c42d8dcd00b602142078de287c307a43c691ad23d616d429c852708ca0f821eec0431912013c6a081e9009a33e401483dd277a1e343c591ad23de47ac0c985bf0536367c700841d084e37343878df30b1a))) (q (ReplayFast.packedGroup 6 0x482c0f381e9194232746539333250a326a497c3dd088e24bc21f81ad0b86052c1aa81610686058c333848f1b7e185c2f292510cb218fc11d87510ea606147538973234524be496802b02960f7421f8175035a0d540b0834302c646dc11d92510cce12346a28dd103d2016c90585871eb924b61ee843f029606b41aa81610686058c62d844718ea46dc11d925124010f760d6814b02ea14e40b0852702c60f744968c63236e118490085e5030a170c49786170cb218fc1a8853509121ccc43b87530d0a25ac2d9492fa4a231ec0b18161236e31d420381851826259c2178027033e1c4c753492d82960f7462d817518f606b41aa83430a5e14d40c68223047624b40f093af18de061c2f5928510f2318426e8c93097624cc6598b6108da3232496c34306aa063411d83dd18b6052c11181ad02ea05844988c5f125a494490b91ec925b31ec0b08163191a11b45aa892d125e402c8f6493186860d540c6823b18b6052c111817518f60d2c0b1815f126232342368add27ba324670080f092630d0c1aa818d0476316c0a58223035a170c0b081630c2e1794928864123da49341e28cab084e0f6c64280271262129c3998c909957181c30588098e2a08123e5c5c30f950f760d6814b02ea170c1ee8405081e4f643338dd10f97179444343dd829606b40ba85c302c2058c1ee8cad0f9607840f381e9194232746538799a36e1e623e5c05b029605840b187cb193a46dc9f08cab010a1e348be91f10cce161c65c920b08de375464a47cb80b606b42e1814b06aa0d0c0c6802f047602143c6878b22fa47bc9738cab0cce32e430b92510c82493465092d30bc649bc64a43dd829605d40d6853906aa0d0c293802b07ba06340f4832104761f2c2308dad24a2494c6df47cb8f960f741a18355031a08ec4e183c506860d540c6823b02c2058c9d9834306aa063411d83db13810f763e5814b02ea06b429c835502c20d0c29785270a6a058c1ee823b25d220240f093af27be061c94288791a0213746a584bb12662d649e68027279247b2404c05b0056170c92980851a8a1e2c30b925123de19048f6924d251d0f760a581750a7205842938163236e11841ee88091a5b07fc6c948099352079c80b8d5687bb1f2c01583dd10261e5c05943dd8a72149c0b18161236e11843e5814b02ea06b402d816302c246dc0158d2d07ba38344048f15243e0fc49838d549e2b11b42378f150a720d54297834b0a4e14d40b1815f04d24f12706d33300b6203c3c8808503ce38340b0815f19ca05340a98d031abe4ab40a18d6b0962177c9514e0d9a5a20260b18161236e170c3ccc5eb2392182438c842e87bb00ac4d481e71aa238344048799276e332c2c783dc9c1b058c0b091b71b1e057c8f8858725464a542588ce9028605346844d2d80b607840fa81ff1aa24b4c2f1926f19951f2e015814b035a05d42e1853902c2149c0b1821d04461f2c3c6878b22fa47bc69691b708c2494470681e103fe364c02d91b49c1b058c0b091b70cce36fc19d8da3206e4e8c7064d2d8a7214bc293853525d234b402d928f03f24a1443c8d0110a6352a947c05b275e349496985e324de330a926c3c50bca05841a8853502c6061c90a802707b64fa430351b5a4a645f410e802b0a72058429785270a6a058c8db846124a236fc8f88587241611bc8d9926f1aca07d44d447cb82ea1f2c02d805900ae355c68792851b251f2e01587cb0109405e6c99285266633be687814d19dd1f2e140814a867735146d1933319f90c8620a92e1279d05d60b18161078e0cec0c38027035a0d541a183510a6a170c3e58617242a05d40fa823b0c8619048f683db0642405c36486970d0905d62e183c70c2e48542fb85390a4e0d4429a8d3902ea3a9c36584610d0a1a5c31f4f0d830e07e465947cb835a170c19d852f0a6a46d43e581f91e1a493443c84d727160ff2909d2131b6e10546ee5213882e10646d847cb8f96365a65ec1f50c111f2e0a583dd8cce368a19dccbd0f9631fc62d85e9035a170c1e3853902c2149c0b192130c2e0f740c291b7004e118463a804b27da190c2238c5f0842067c19d8c8487bb06b490986170b8614e41aa83430a4e08ec9f283dca4271f2c63f814b2403199c6464cbd8f96319c63f8c5b0bd206b42e183c7029614e41aa81610696149c0b181e1275e31bc0c291b7266649342308c7518be321422384a5196609a4646824b172132ce2e183510a6a185c75385b30e1e1c2434247cb835a170c0a587cb03c2079c9d78d512666493467281531abd1f2e0a585e9035a170c1e3853906aa05841a1852702c61f2c6508059251e484c23093e1195602143c6878b22fa44847f78cb90c2e4fb4321863f084208ec65981852402009c2d98cbd033e1a5c7535213a51e1f2c6508059029605840b191b7083a4ea49eb8cb9010a484c7f7528f8f9632bc20a8419195632cc1e9885b19351f2e94787caa7e3356c20a8d54a7df379c20a8dbea7db06b42e1835502c20d0c0b186170c86182c11d819f030a009a3e5c14b0bd206b42e183c70a720d540b083430a4e0d4429a8163236a11843e586170c8618fc11d8185004e16cc0cf8ea727d31a5c38086848f9700ac1e3816102c64fa40c2802700964fb402c80850f1a1e2c8be91211fde379c6df8cfd088e1f2c93d8df8a7db4fa40b18161078e) (q (ReplayFast.packedGroup 6 0x36ec0188d830492079c042878b0b9217a489081c50bc2381c6cf870903fe1822672c0791a3601d466d806f191232ac3f88d6106aa0d2c9e38d8304ce09240f38ae9083605446f94cab995632244b7c415083233946dd8df31a360f4c4b74cab995610140d68cb5008e01bc6e684071b7608047fd80bf07c532ae0d68cb5008e06140b08163236e009c1e38dbb080e37323f8c7f100da01dc68d8c891b3e4ccc4b7c14d19f11fc619081f502c605840c281ad196a011c01383c71b9a336c2378d9f10f24c4c94283c71b9a14bc29a84dd1a3612ec4b74321835a03ac65a41ad815237bc66d8d230fe232ac64481ad03ce360a0d6c321195632246f78cdb015206b40158059010a1e2c8f7912102be01d40388dcd1a36367c2f1929707e607fc0988980864337bc66d80a906421fc66b0807301a90c866a083211b76348c6558c8903ca1fc2691ccab191202a46a547f19956322402c85c7005637bc66d85390a4e02a423280850f1644848f787f11a460f923f8c15f083a109c6e68df30bc64a5c7a883f3038a0b3468d84b1048e1fc2190ccab191200ac1908d829c0307940424cab9bde336c0548caa9bdf02a46f78c891c0211bc6e6806f035938067008d61018a0d541a58d8304ce09244ee4c13888e101c0448c129c0337bc64480a900da06b26f7c0c51bd702a49ea4dd5a50a17ac297853500f621e48d291890842135a6a5c5390a4e119420784151b9a36ec2e390351a4700340d64ce5881e10646e6885b1be5164612885dd08e24662095c1830f3644840e281c1019e16440958770996715940b64cab80d206b2650c04b2769327603980e6993735e46f38c959fde356a648cd7908da35d2631c1310d7a348a62dcd8703ce35925bed13107552d7e5948b5d88e211bc6e84b4f80f640ba596c7f9074d2ca629c852f0a4e14d466a91b308da3342575c46f15d92b762b28e0b2256478256cc07301e124f62079252924331ac4908c890cd231fa490cc6b124232343338c7e92430354490893d18b925ae2f387090c11259600d801d0bca32ca49ec5e50c2e037c32e492985ae2df2490c0c501e1243e36684d2856f058401693d7056e325a3ccc14f19c905d657482811651052e56c83cf15bd035606a814b03f606b40a585390a4e03540c3896508c205d42f886170b863a9c9e8863e82eb03540a58355069607ec2f593d303b5052e4908355029606b41a5826702ea0f749df417586960d5413388b902ea052c1a5835504ce24a44b580d50a720584293816312ca11844878799080a009c29c852f0a4e14d449e91a915b925960b08163078a010c013490f82ea052c487834b06aa099c494834312d608ec06a853902c214bc293853502c611843cc802712ca2bac2128add95ba355a575c5390a5e149c29a91a927ce2b760f192e892cb023c0468ae8921f0d2c1aa8267125225ac0ba80d5029632b46508c95193a078c12483c702c2058c49e8693004e4694049890e927b14e4293804308c2023c0468aed15d211fc575492992d605d406a814b06aa05841a58163127a248413389291942325464e81e308de0924576893f011a009a494c34b06aa24841338539127a0d0c4b5823b02ea03540a581ad0a4e2b745ae8461165a111c49489650446023c5a749659a4a4b4466185e308de025c12492c2925305840b1802712522d7c4b24b5d86960d541338add02c2058c0218693004e16b45ae865d277d2d7e111846f19852d7649d80932762243a56ec407165a010c56e4b2d9a62333c6aa822308de09245964add880a4cea4a1c35506964eea49ec92106860d544b5823b035a14e429383c508c205d40a5834b04ce250c49e9251277d25ae0ba80d5029606b429c835502c20d2c2938163030a46dc02084610d26009c3cc892104ce250c49e927f277d24f649e8941088e11bc667494399423254498c46f04922502490c0ed01a91e661e380d5029632b46d6844701da0f1c6ab83550696099c6688249127905d606a816102c605d46e183c70f32061402080268f33356c65780d502960d541a1834b0476000411181e301da099c66a824915aa023449041759ab603540a5816102c605d43cc81e30002365c0c291b700824ccc0fe80271b6233cc6f584a9128609240768cd48f3332bc0a581ad0bc6019c0b1815f01ce335404b8fa908ea379c1eec617252105d61aa834b01da099a06ac3550696058c0af879919220f7463f8175029632bc1aa834301aa08ec49881f91b2d24c600082231b8625ac29785351b2e4a1443c84dd1a2a37bc25d8ae081ab052c0ba83dd18fe370c498896b0bd61e646f385db00b606b42e1816102c646dc0fa8db10efa102c042878b23de4a8c2588add16ba45ec68a80d51bba1c1c3044b5d82c20d2c1a8815f27552b7694288791a2a214c6f7496b83d200046cb9333250a24ce679814d1a291e661ee8c7f035a052c0ba85c302c2058c49981e103ce07a46ad80010f32365a499c933035a185c0ba85e50cba0f7463f8dc300b624c41aa834b12d6099c5ae8d5a92d706b430b85e50cba098c078493382ea0f7463f81ad080a1f2c9ec492f83ce178c905492d9b5a016c236846f1b7e333c30b85e50cba098c5af8d5487bb0f744968931090624ba498c16102c64f5c8db93e0925f24b40ba892f195a103c0a589310bb632e46ea80f09263) (ReplayFast.packedGroup 6 0x35c40148ad9882a35e2014c0c1035a00a456c8d6c805303046658d75001a03540148083035a353466e8d8724fa03ac6634cdd8bd2003406a8013002a170c30b8d3c9997003406a80c1002600540d685c30106016c6b68ad91be635346c3894310ea331a56cc5eb03f2348a060c00d0052020c1aa834b19c633742f580c119da37f413681db03f2364c6d18ccb0bb62b62703c78d0f1646b48f783f10b0e176c8f58d449bfb00346fcc0eb01a9030666e85eb001a035400a81ad0b86185c060921499bb3374671800d01aa004c00a81ad0b86020c6f9800d01aa01246aa8d57081600a46b289430bb62b646624cdd99c6003406a8013002a06b42e1808319da33746f9c6170bca34f62d980c199fa0302690c5e322e133f643b8d4099bb06e4014800d128633e46688cd510e2337267cc059037202143c5912123de3fbc64d92d31ba133b600680d5009233a6674840b082a370a674cdad081e36c2671c00d01aa33a493d80590bd2011c0228049005200340d68083242633b467c8ce3010a24c43c6878b043a45f489092e71fde10fc9288cfc99f301249098059008e00a404181ad010a1e343c5917d22423fbc67c8fa323e234f46fc843f126208749284cf9808e020c0d685870b8207146a28247002600542e186170b663484060c63f01821902676cdf319d933a66fe8e0719d233e443cc535001a17a400a81ad0a5e21e2674c00d01aa37f40d680451c0e17a400a852f0a6a33a443cc1f9250a3c3443c84d72309381e006927a9bfb003406a804527d537ce0a992551b6d37be0c28047004d378e237920a9b9b17340248dcc9bab01540758cd09b9b11741f44d9b82c6366a6ddc21d0185367e22e8db09b07058c6678d831985366e0148031005e35c46948d8388ba08dc0614d619922482a6a8cd0510a63632690cd211a830d4429a87330d09348630b87470cb532be0e6865c98b7330c9078d4495b311d490549658bba3fbc0e28251198d0ade03a80f08257335468a8caf1ab60adc0158097049204aa15bc085263a0ada3bad1870e5d07666ad824919a9020e0d681e11a421e6406a87751242020c56c8d408107020c2f381e11a45020e0ec877503c234843cc892101aa01dc03c80711a8225940418c5b01aa014c6a581e71946331c128809724d635d26a5d3a71a992036186814483b3078469087990eea24840ec85eb1a8206c40ec834b0bd614bc2f2874f101a34840f085c30f32035400681b50eea24846a082b90bd23fec30783bb0ece4554992842e901b34840f087990eea24842f587151a8107660f08d2303c2170c690879901aa00340da801d0eea24840c2835506960d4429a8301101a350403981d904da185c2d986990d0935066a881e71ad91e6602387989a431dd40f08d090bd634846918c6e9a431dd468481e11a4234a49ef85eb1a47170c68d4d218bd6170c0f081e91ada346e38a860890f30d541a5914725be21e2684d3af1a9a34a40f28c6a9a0333a467cc1531b353396628864b1871304e370830697bf17c493f47998b9e08dc0d947758eea01ac65547758eea00fc81247758b861e640f08bdf19ca10b404a806900da01bc0779203182633a46cb8ccb1aa2364c6538d8f080e1dd46844ce58f323424674814f1b35338607480d499b7094423a8c89a6122a1a3ccc1e106aa0d2c3cc8cab001a01a4036806f00d6099c6818d051982343c0f182491a02259499981fd1a3a32246708d2108ea343465ac4a917311e663cc8bdf801a00f406a4b5d82c2058c2d585ad004d1e665ef811d03c214bc1a583510a6a32ac034806d00de170c5ae8799085a1c64988830709ba4b641914799823a14bc29a84d5204a1e640f180c696bb25942e1806f00da01a45ae8089262132ae07780d496bb14bc08e853509ba0d2c1aa82671af2331c6ba8d4d1b0e36345ae825109762e6a5efc1e10b9e2f7c0d94c8988564cea5efc23701aa07840448bde982714e4293846101aa01a40378d79198e328c6b88d7508de304a3ccc7991abd06b60d68de292df00fc0894321861a0502095c12b0f1507de89b91ea835b07dc0d680ef196907de644896f1b3e06b465a8cab00920d546c1832119b60f141a581f71b9a1fc46b08267049210744ec47f182c2058c0c3807b004d07de3f88d41005e360c0f4832119b60154042878b23de11bc940920b241e0fbc6b085df1bfa12c470382f103ed32ae1908cdb0fe235040d68cb50a720d541a1852702c636ec22f803b195637342378407047a360c0618ce5001a32240f4892f1b3e482c6b085df1c0e07e443c4cab8fe235046dd85c10076149c29c845f0642336c0d68cb502c63394644841500aa32ac04289310f1a08748be80c3008a33e47d18d9f1be606c60af81b099cb0d541a18163007a08f40614cab83c21fc46a081e51ac237546cf49318b8200ec3dbc7b723d51fc60d68cb502c2058c0c280470fe235846558ce5236e009c6dd83c71b9a019c2f18d83126203a4644803103ce49ba498c1ad196a058c023816119ca360c0c28027078e37343f88d6106aa0d2c66d8267126133966728d1b1a96360a672cce51b9a32ac3f88d61023a0c8466d8d231b05352e6728dcd19561fc46b0807100d6336c64481e70f81348e1aa834b018a11bc124807d04ce02245c54ce580a632ac3f88d6100de01d46448cdb19ca))))) (q (q (q (ReplayFast.packedGroup 6 0x19c203887481eb035407780c198f631fc6468c7518ce101c438402981ea00a49ec81ad01ea00a4202807f19d247f41e980d501e201c4499840f19dd00a603f8029056e0352014c0eb035a0f1c01487f106aa0d2c133844301ea101497783c700521fc406093bf06960d5413380f5080a06b48fe835127e2484c9f78b33060e04ac20a8ccf1a1a370423881b185ae2dea095c1b11b2d03d607a80c10676370c1fa833b01ea06b409586c50b2634d42f581870052170c04186170b1636b41e2845d07c1162e6ea858a8d8b03d419d812b035a1b1469687988d8b0cec07a8d5700b2030409581ad010634d401780850f1644847f78dd10c2e1794075869786aa0d2c8f4458b805e02143c6917d02c624c42c592e6867704ac07583c700521fc419d805900aa331219dc34b078e00a43f8835504ce03040b181610d2e009c0c28b5d025606b493085e90106197419d4697825606b493083c700521fc4060808306aa0d2c0b1805300ea099c22193bf06761e6411b81ff018610fc6c78031010a1e343c5917d22422fd401891f10b0e16f40e28d68888717a493f433b8676199c6d88c9b00621b1219dc1631a8a36fc0178931010a08743c680c322fa4baa095c07f01aa0adc0418029018203d406a812b0676014c00d801d035a170c03f8cad005602143c5912101e201cc6ab8fef1ba2185c2f283e08257014c00e8dc30fe201e403a812b1b2d0cee06a807f06760adc06a80f5018206b40f883f4867747b406a805301ea03040148083035a1074656802b010a1e2c89083f50bca0cec03980711aae343c43b92991bad0fd63338dd081eb03d4015802d07ea4f5c64b9333194d0fd60d6802901ea00bc01880030182170c04183f5000234c41e2845d01d6360c3e0846f1fd634946a281870bd6185c1f0c6590c7e0f842d943f5835a00a407a80310182020c0b182370b26030c22e8d9f1aaa1f040758cce81eb0fd407a805b07d603040148083035a110c2c980eb010a1e2c8f78c5b0d2e2ca45af920f1bcd1a5e02d8083010a1e348be81ad02c6482c70385db043a030c21f845d25ce36fa2c9c1f50f31110e075861107d6482c5948b5f19f2356a1fac0f5035a170c30b83f50c7e02fc32043f58bca06b430b80f500b6030401485c301060d541a5816307ea110c042878d22fa19740758267242a164c06193db087e1a5c97391f1198600042c38de28d2f0f1402d8083010a1e2c8f781ad0b86185c2f2844307d636c4496920b07de257c48d85df0962181480e8dc08b2706b407a821d046e18f41e283eb018201fc2c98cc3000211bc4af8967085e123c2c289728b27016c04180850f1a46b41f581ad23d624c42c38db1125a482a221c01d24410fd62f28cfc87c31d1c6a040f581aa06b401480f5067601c403985e50c2e016c04180850f1647bc890865d0cb2091c81c8d0310a61d1c6b5433b8bca185c1aa834b23d2035400d85c30bca007430b85b306a214d419d8ea707c21a1434c8697265a486432043e18036170c2f2801d0c2e4eb42d9433b8bca185c65780d481eb016c04180850f1644843c680d5077e030429c852f0a4e14d41f083f500ee110c2c385930bb632e48d98d1d1eba025c3bb80f50675110e29c852f0a4e14d49058443236611bc6f3444388da11d466a43e180b602143c5912101aa01cc1f0844308da3252221c05b010a1e2c8f780d500e618441f98071224235942218d1c8c23176c2f18d6487eb0fac6a593bf20710f86497920b0bb635920f8c01b003a170c30b85e50b66181c32c83510a6a1b1c97886848183020c0d680c11aea0fd46bc861110be361c0f880d512a625a20f8c1ad0b86217c6c385e507c2181c0608d7507ea020c8fe8d7103e21c4c6be485f835a18440608d7507ea020c2ed8d608c2300ac6cd8ca287c335e401480c11aea0fd40418611084e35c401883e10bce25a434943e18c22109c6b88031018235d41fa808307c2217c44c8cc700e635342f18ad910ee06b244cc0311af206b40608d7507ea020c237920b0bb621dc6c3485f8c220f84383885f084e35c40188d79005203046ba83f500b6020c1aa81610696058c69d8b5d010a1e2c89091ef113235340c3802701d6331c907846f1b0e246c1f7865d09620b3c37543e18c22109c6b88031018235d41fa80831b1a177c1f08ad99ac2361a1f0c083018235d402d81ad07ea18446bc84271ae200c44b483e11b1a177c30b920b08de19741318cc687c336342ef816102be353442a8d0507c212c41f9814110360b343e3929692d336342ef805b010a482c3c5846f23de331c0388d5090bf184421381ad010614e41aa83430a4e328c230885f1b0e1794928925712d208ea308cd79035a03046ba83f500fe020c6be842f0c22328c01592532412361c6c689538bca21da308c3c51af206b401480c11aea0fd402d85c300fe020c0b18d9b08ba030c10e82371a520214904878d0f1636348d691ef0bce47ac2c385bf1ea2482c1f98d8b1a0a3244258867b0dfa361c12286090c2e485410241f18062016c042920903e218446c643f5881e35e2060c0c100f234140148161029a044c67340c1878e00a43f881ad02c2058c06a802724c235c456c80c107e9162e21f8dba87eb35f481283f4818335341a583510b16216c2108d8d060e341416b89528053003406a80490182) (ReplayFast.packedGroup 6 0x364e09e830085bb048c16e4d8f8aca47826b4c28d1a4245143918d689b1b0dec1d54d8b842608f23d2c56f07421e926c3c28f01f20b026c1c34f059135e61b1872c9aeb1b843a74d71837209aa6b6c361139535ae35a93629ad30a348a283970e4a316a121c37104860b026b2c19d047d330632b865519812cb68ca83610f9e2cb26b0c6ad0e9d355e0dd8d569abf0634161486b873e195c13485f519191e9643587a51919356e39982c69aaf21cc81e4d558c921ab46464d518ac23e726a6c1cb05fd352e63788a29a8b465c26c4d418e8634f6895816a9a771d0c16a816a88cf148429884669a6f062c6614d35a6e246846594d31889642b2696c51f26793496392821306b534861b881a90d3e0b0a168c2d104a534763158209045934563438af29a1f0584147914099a3039466844c98992141a686c9e3037626c2682c07703b5340e35182c499fb158c8f04cf9869e09a2677c37f16fa214a676c617047933a61b8834f055e08ea435c1df10d601cc2c84ce38b2e4af23d2c7a510d601dc0bb4ce18252055a66ec1bb207933661a7834106aa035a66ac34f06820b0a668c0e3004d2fc65f881251545333e148868499970b0c1628cc7809606ca5adc62b16b533162a48a3a99870a3c0134cc186e245048ad82910b651f668ef83890fb131ee36f8c7a843710dc21c821a81af456c06b835a9973011c7fd4b7f86fa2dfa16fc11d03720b7a5bfc37b16fd32be148835a995b166c2cb86ea99230dc46484ca796fa4782651d131074d326e33f85b2992f083c1b88029229208ea64ac33904a5324e050821a992308f4155c2ab06b532362b783a10e9d321632b85b298f71b642d94c758426188a637c801075531ae1bf816c98cf19543114c6387320d6a28ec7b30a3904c6098855f02d53186298845e98bf18a49b64c5d841e449a62dc5b30da6075c17f4c21851a2bca121c34f04851b4e36586d30b650ed614683b497eb083c11e4bdf8e3a474a5ccc36327412d7e20892088c5f14fc3174b5d87164d12599c48127252ca62af93a4960b15947f24af386e2443a575c03b1e212ba602f92f68e8715943a1491b870e246a572c03b25cd2b66033903894df151c9a74a6d882e4a6a4b9c039206d25a62e8858a8fe30f1c3f84965809e3aea10fc201043d0f8e21583e292a7013c91f4941871a44bc894894092874d248e883b0928315943a1816b0d5a24fe08e84d692670e7c32b81cf22cd24be2a0848f0af124b62ab8489261d1d0e1c687429243072c91d491b8aba3ab244cd09102a23eda43cc5570aed21de091911e90eb12243e54741a3aa05aa168d1290e8a1d0428d82d10235217e1a4833d0479214e2af812502d51f2e274857a8f83156438e857923a6212c324912f245e03140b647198aee47443a142cf872e0b3a28ec4330a8a1472363c34f067e067411e46c584d209b404d90ee8d2f0dc478582c28d270dc418c819d1e16443a308c3631ded16461d092f888b3114c22c853a85c3172c93a42df85c20cc416f4119808a1bb408c458b809a0fa2221c42b1a6d0f4e01d85c107a907c62f387070c1906c627e84fb09da308207ac16102c637ba060c07101cd00a60d68355069600a407a81b118ba31fc0f88c7b0bd20f4c13380c108e249fc64640c18052030407a81f118f624840d69261069606c41aa83d304ce31ac62e8c670492162c8128c75088632122c5cc6b18ba319c124834b06aa099c490926118ea3214022844398be12945cc43d3818200a407a81f118f60f1c3f8887918dd07c607a802918fe06c462e80c1190a31ac4908083035a0584297853502c6057c1f5846f081a1f04633818707a631d41e28049004e01dc63084d5096a2af458b81d1039a07c498443d3990a31fc20683eb079a10bc9ee8b0483e3091c1268249191a2f7c63341b180520f4c07ac0f500d2338207ac34b06aa0304655806d04ce021c037808301ea37246be8cd91abe09245758ddc81eb06c4655806d010e01ac037852f0a6a030426a834b06aa099c2028083035a0fd48fe81f11b8603d468a84b515dd07c60298405010606b42068cd1195a355c04b81f10b2237421fac3f51b92370c2098dac87eb0fd46db840d1b610fd620484071bb906c6060808319560d54297834b0a6a057c037808900da01ac043826709aa2ba45378d051a06092466040c1836203040378caa87c302fc31f41b18362108406041b1805224840758029035a030463f885b18c231ac1e3835506960d4462e87cb191a09b4238824d23522ccc03d8c93060e06c463342b780ce34820ecc06710e903d60ec8d78818300a407a842d084e31ac0d68083056e030430b85e50d2e00a421683d381d6248215bc02901ea10b40d685c318de17ac0fc918081eb06b42e180f50bd6221a07ac1ad0f9603d2095c0ef040903d60d685c30052020c1aa852f06960d4429a8269056e03d41e9806900d64efc04392ed0c1e179c38c874f05fe137409543d38052020c0d6892123fa030219dc03b0b8247aa07ac1ad01aa47f4014808301e90ade1aa834b04d20d4429a8c6b1aea361c6a68611056e03544a1803d198e2d74349847504a2182c303893f1282493a15bcd7500ce361c0af806900d6331c4b28d0508ea09443e2930d150d04ae0af8a6d15e62bbc6318ae481eb250c07a8d751af2361c6a68d71198e)) (q (ReplayFast.packedGroup 6 0xdc479e5401868e0cf416453ad87361b649d653ff86c60eaa9fec36106c6273a3d4c7a902d54e0e2ac938302d50ace63d874e85570acc1554b098e420a3458453fb869e0d0416453f98d1647ca60fc4fb09e613e460f53f780e201cc70653f58a86150455c4bfd8a8615045fe4cc3a2b6330c1ad53f3a27e0eba836c24d049241b29f8c25121394fbe2d185970d45382e0c2818b1c154fb627d93eca2a30d8c8a853ed89e62b0a705c5b10b3e382a8a9c61106c6454a9f5ced904523ff29f4c55906fe4f9e2bc87a902d930be2a185410a7e30ba877c2c50cf6340e8778d02a7cb3ee4735814d1ee14f863fa857a989713a427d84f31895226644c8e68a7bf13ec37b53dda0ee398c0a98f68897b154c25e53db89d213ec6064d35a25244bc10783971a69093e1c4815d049d44d61c09123226909ce1c4885284a709cc1048252a7b3063c1408f4aa43313b4092911f10a5093e89787e70236059c12782d8a2c345843974bf1a4322fc28b7c5c322dd4f5e2e986a4a7a70c4c0e592cf059d464e03b9192a7a30bcc18f4eb19c2e3bac0a98eb09937453464d853aa79f1a0414c510b8376325488553cd82ba265a986c12326194f2603b9190854b0e5c15242a786be0a9a812c293204921860c18861038547fe1b1872e8be717cc8ff44af821e12ba16ecd8f0d6a1eb43f5828b05b9457603f8158a04b0c4c4904d41871a409489a4c33a266317a5b6c0c522b91de61cb81cb071a15944908d4105fd0a7e899872b045b1f3c3bc829f04592d6e5ad8c330c5a2db25adc62916b54f1e1ba835aa78b0c4c17f53bf820214ea9ddc23b0c2e4ed62e7863ea057174481553b3814610f29d8c6330c7231ea9d7c6cf0e9d33862768ce08343068431d823e8d071a0c24d8298a47f0e3491f53ad852a0bfa9d5c1cb072e37229d4c1cb274f0e5c8b35201870248029d2c49d0d094e7e145939ea7470e742d385ad0cb247a29d0c5a70b5a19629c9d12f225234d27adc6910a8e043c7ad536d8aba158461f536386be4cea9a9c10f14a14d3e1b38c5ea6130ce414493089baf4d146eb8ba8a68b19343258b9ca45704a4915533da2422b6296cd2d90fed4cee1c083aaa5c70efc9714bf386f60e045f9515d823a1ab4324915ca67319ec3734d75873635d2996c68f054d4c862f485b284b31a1c12c4f9d87323e7298ec1cb22b94c4e0e582cf04d646561a79194a5c7019c9718ad8a61f0e5c0e5830f261e1ec4450874326e21ab43249028a61f0c3c1c68565196605ac062811d2297452c1674cf982d204749be89210e8e33e2986c3850fce44bc16c816703720314133514b869e248212fc25f22954c2617f81b904a54c1e13381b905b10b6e35682daa4570e1c35e922b12354be61bf83a68667173c19952f783aa099a978c2f504cd4bae149835aa5cf083c8ac92e1847a011c96fc5c903694b668978cb2866701040da42a5a25e44a469d834f1a6909660c682a484ab09641998254a5a7172411f4d35871a34d2098c38502614b461c3916aa587013c76452bd8b8a1a92956c241047a4a760239022a537011c02282c0a5230e048b5528f86c208b2642c65519094a061b990350e7549f68f191b4a4f70dcc00a939124df0b1402582c2a4d700fc10252618aca0e340b54cb3871a32ca92bc04308c549562028ae4a443488477b52538b8a493e351924d8b46182291fc3ab2262363a910c4f70d16148a90fc5c90b8a0b1a138c20704e1486609481231591484e324920f818a09aa904c5a90b421baa09cc13926a5480e2e58640a403352c3a251958e8e46528f4c189030e09a28eac1d526a601c413551d390d219b28dbc56b0e9d3b4e83c8ff504523b4a8dac2c121de06ca6d6cdad1b1d46ce324873ea34b0a3434f869918b54686392929ca3331d1c1ad919584ba0bfa785c5a10c810b4e8948f0b0e3a0e140ae912f225232cc16980c50236081c1364f5d9eba09aa8c3c1390266009a8c2d171230301dc13342d3870e15943a182d302d532be3918caea2e309b413385f10ef9452e05093208d131a243b94ea58d6e3a928a4c49b0a75451e1b083aca23f1eb43d181569b2f0e646cb510fa1de4ce41604d5f8d0e357a69dc565071a44bc8948d3aa1df0b042e982c4a07301e40a34c63851a318a81bc2090fb11d062af84e50e811cc62a486290e6140d616185cf199540be1b48ef6a04b22843d8885285a30e2c3e982d0a02f0e041d6500b80e205027f5c56d02ed3f9636783009b270a346c94fa9888a2b927d1c38b0c9a095a0aac07f02a93e762b6813d02ed1f6632787d89ebb17d43734f518ade45326f9c5e51be53c5624d84d485630d3c158823c99231c7c1b88c91047a149c15c873a9ad70e0c6b54f118b4a16ac32c4d418d5a04746a04f0d8a8e1ca2785c64926e13aee34382c29d5b12643648699199d1d0624b87409d4f1c143b74d3d871a159469e93709b930e346e44e0d851a0bf2705c6a30585381e03581409bfb47e43048df38bce1d3a6f7c34f0475378e2f386e69ac319246b04ddd893e14ea6ebc64f18890abe157835a9bab0a3436782fe9ba3361c03581469b93083c1339167018a19246d68cb29b8306a434b4dbf83ae09a26ddc26d04ce17c46dbc06d0ef936c601f82c69b5b44ac9b84cc1873e33026d1c55d16b9367e1ce91409b3713948a54d978daa) (q (ReplayFast.packedGroup 6 0x32fa587c069056e336c3cc8c8b00b600c49654b0d8e4a1c7c31f4b0b9626246458785b30d1617e458847178e3e2c1c58684a30d1637843898b0a8e231c5c38893331b31326601b949c8e2f1c4464c8716922b172403482b70e4a1c8c0c28e031b0a24542d985eb0bca358c4388dfe922b245448e842d094637da66dc5c90e4a1c7c31f8cb69933111c222933319520adc3cc8da08e2f2dec15b89a88e232dec1f58069056e33d464c8b0319d62c3c3888cf7085e128c0fe8cfe8e230adc38f8b130e2233fc34587171621326615b8445088e33ec3cc8c989913174c6444cd38e2e525257acb0d160e1a4457a4cc980964bca344c68910093226391871f0d45321e327864d183531de2fc85b280d310140348c872362322463b840f081636ca63bcc81080e31da644c069080a321c8d8949f18fa36bc20a8dc4990f101498c8b7b856e14dc29284610f32117a0f8c1f118fa371420c8dca83e307c4640840d190d07c620784111bc101a680d8069293e01ac036801d080a0adc39283570e460d341a9818504ce33246dc8c891b8a334c6ac8d111aee09242e481f10b660c1c6ec85e505ae2dec6e94c89a036527c035806d00d2007415b87250e4606142e48c890b65332680d949f056e1754a47834d06ae01a4036826700d61c8432f8c891b8a35dc3338dd299130d341ab82670e42197c2028c891a0e34643338d1e991314b41a6835704ce1c8432f817706a614cc6448cc91a9e36242f3830709ba336a644c7210cbe32246ae86671acd322629687210cbe0d340bb8c8919ae199c66f4c898e42197c296834d06a614cc12493111bd2179c237830709ba3222988c2490a5a14cc23a8a87024a199c6cc8b9b2622137280dc40520354b8e0c192e29b7336e49eb8dcb080e37829ebc413081237126dccdaf1b6610346dc501ba0360ade0fa82b68e231c8c38f82b90e224f5aa50c81b0f2251e2a4ac3bb24610ade0ff82b6a8f7016423a947aa6d315949b453218e4a1c8c1e393208be70f1c2f94947805600b464c42b7856e3644a4789470bd236524a3c2b71b22523c1008c7103c20fac2fd85e70bca35bc6d494950f8a20642c694991b390ade1008c71293e36542058d5303c20d5c1a68721030a17246b789470bfa17941348da504960adc5c6c64b1719251e6b78d5303c21c941ab8723069a1c842d994a104d2369412582b70c96251aa50c7211e21527e3928723030a0f1c2e49320a93b112c8f8549b85ae342aa4cc71f0e4216143b25497a92e321c6e5840b1b71525ea4b8c77082236baa4bc409082e31f2a4acd531b4a52547f74b7b88e22deaa4acd9500ce354aa49cd5d00ce3712a48c6870c4a1ca2a47c7250e4606141e285d50b650ade12582b6a26f178c0f18ae9226e0ceaa46c22523d53b1e1128ec6a917123ca44c6290ee948f625185bd0d291bf637e923ca5e30d3c9785487a3b236321d6c3810a864d6a12bc37d04fa0eb41958256a90b19345ef5037819a40daa41c3690c561dd2660c721198152062ac854327cd0ace1cb82b2a3ef17048fb529d85724a72a3fc3712282349432e547d886e119260ac043182951ee04b825101a538060178e00a8f301640f38084a43b178c90e5477a166102485654758076066aa39d07d094641c26a5cd4b26a151c673284091ccd51be0c78ff4a8db3dfc86281531cf1413e73c900f03ca413aa35ce7920f207a4807546981de118a8fbd1f707ad519e05f823e95c718b4571546582460e149c152d9a5b20ebaa31c283228d4d6e1b1887918df31bc42b444189e21a2c2a4871b092e154c9ad884b109a20c489984ab0e5a1ca419684410fe54c561b182830c564c548a354618d3a50faa2fc66f28bb21a4428545b89f615eaa2cc3ab27c21ffaa2bc5e907f551568e8857aa8a318c4311541986be0eaa377c0cd0ddd139e2a984e70aed1f6606687d8a6ab29bc3489354a74b01cc9e04dd5861a375291ac6fb2469319e10b8c66998b150c6624d518716354214bc29727494fc61aa80290c4a0d0c12051e9805e00023e0c38d0f811b168f486c4a22b0dc488a536586ca4d9237fc0710dfd1dd62a187749fe33fc4a0c4dc18b8a3702959c53f098f155c95985768803131c200506da8a2030a5c0c38106fa0dec5c04f1ba0da3c6c79d824b1e4541b683693f12085514e1b4872ca8a3007c089544f89c626faa26c017001a030aa25ce6903ca4102a24c5570ab2154c566544786fe214aa22c077246d100603c8400a8871ea42bc54418b2e1002a1fc3730e754ace959884aa87b0d1c19e82c2a877155c1c091dca87315eca1bd1d9075d50d607e8112a867078c0f48e5ca85f0614a17543187022f7a631c15f18c550be0c4823ca85b150429f8b90a857150c29f897ca02f0d8c80b5429823a1362776c22504463bb2a13c5c50b920b0a605c5430a7e302aa12c6b50d7a3032a11c361139950862798a56a2a30e048a8541f89e613a4626541d8a8214fc51b42b186e20ac2a0dc37327221cea38cc5570e3150667fe904303ca39aaa0bc54f08bd50561478353052237727f8cff11cbe078c7294ff183d2079c7f8541387124e0aa02c18528091e262ac878902d1504694d80c2a81f02f4013540d8b9e07b2a05c2c7058a0dc40d9540989321b5c26b54078a8614fc52a4d319a6242f2a02c1870409500e1cd874e9e7b) (ReplayFast.packedGroup 6 0x374e1d2817e9b9f13a409293829b97372c27d85769b970d8c6374dbd86fe31ba6d9c4810af136860af8da0899313242c846218c422132484c5550ab224226d7c4fb28c936863908f509b33511c092911e9b071ab496e4451890611426b3d13f277114762b1815d092e1474a234d63a2da1be26aec35f19dd35661cf91669a3f0d8c6774cfb86d633ea68cc69d1a230dcc1624d07851a0e6c7f24cff87920f1431e80bf22e933ee1468309058933de1b18d8c99eb0a341848cf1871e0bf2672c319033a0b1a66fc0c502d1336e1c584c691cf239c09288aa99af0e0438c4919923215da669c39b1ba92c468e8857292eb08040da48b191621d742d2859d078e0f144ba497f92fe11d42368f1892ff41942378f1c916322c42d2859d078e0f143ab89758c0e24763048093085d22c630688cf16220f1c1e2842f0b56169432c88b112da25d44bf84830c9637a46f3891c916305f42d5859d0c7e169432c89470c0a240446c88d3119a22c43258629050a428a4a3c59d0b4a251a588cb110b3a16ac32083c50a960f2405f8460999318344674cbb8ace134a495c6290c5624aa3b9c77321112c3e2b384d49617422c7fc82291da91ede1c892068c1b2c3c3db8405078e0f14585840d0c1a51da585cb0b0f6e10141e383c5215618362d2859d0c192c2e58787b7080a007400a840908262c2c04a460d84061c543064c998b765232587c3c5161e32643db8203215e101c85d4cb5844a44da658c0ef1dcd2c3e1e38c99161e1eda654c39b262532663db8405003a005404a4c8b84463bd2644d3e111253206842840b211131de81884ac8f6f1edc63b4c7d807647da63bc3c7078a31dc7418e8d080e3a4a63bc3c7078a31dc207841521a531de1e383c521ba30d620590f2918329bc4604c198ab20e14a21490f921e1d643a884df0a06233447d88cf09220d8ca43857a96f70c3414685270a4a007400a87010e160bfc76682c69643473c0ab4b1589122362588c54b27292c2e3db83c7040642ca3dbc7b7078e0f145854b0f840642d2586c0ef1dc52c2e5838e7f081a3a02583c41308123a2a3dbc4170f6d2c0e1b8819d1b06453a4bec28d06e24d1a4bdc27d2379243e1e383cb121d25e613d8670928f024c304491d8afe160c8a6491989d213cc4bc491789e613ec4bd48a58912123c4b348718e4215a48a647b7878e0f1420c841121a103a623680e88ee7428425d8fb88e2f03bc386ceeb0002088c84846b98c2e186c13646b18b2e168432146af821e26b2313c05b005e1eda2eac42f0c19129e8c6839727810ade1b4862b0a861cba0cbc223006a11240cb91e5276d03a620393351f5101a60348d990c4e01a46f082b701d24b0c15c8ded0baa332467a84a726321abca4787210bca17e46728de88d5f189c0348de101d2523c15b92c31b320ae46f686f30bce37c2344c6d109a5189e38680691b3117de6e98e0f096637ea034c06901d210ac357406981d2175415b86b10bee3324344949f01d2523c2eb806919e217942f5802d1aee374c3138d588d131ac4a4f8c7c8bef31c435880e9291e1a242fb8d948d131ac434482b71b421e646ca80e9291e175c03485ef0d7235bc6d286271aa51ac6074948f0bd61ac2386c58519a51ac6074948f0d6231b433385e5191d1ac634480e9291e01a415b87170cce1dcc6ff8d670d62179c3cc870d1c1e00ac5af8dfb084e4c623b9c0e90bca523a38bc68901d2523c0348d8519ee10fc6a7871f0e4217946c4846d1ade306438a87118ae21d92386cca510e232ea35cc0e90baa0adc0158717128d1ac66c481e71acd1abe98c80e88d1303a431282b712ca0d5c1a28241056e03a44b280bf26490eb627d83ac8c4f092c31341838e2610ba074c0e9293e35dc0c18b7b0cd233dc6e7462783ce016492c9478830703a4a4f8dc481d32dec2e48b0d0b921c44357862716f60fac034872506ae1c8c1a681851bca245c6f485db0c2a1a242d985e70bd637c46ae9493030632c46bd82690496079c6408d9901d207f49998cd71bda33d423a8cb48307060c2dc83bf0e42112c64c880523de1dcc90e92710cee1ac435c8de11bda1c3461a4689856e00547fd87111bca245c6f486150bb61abc2dc83bf00d20d5c1a2871f048236649998715253a33d46f684a912e625f4452868912f5245e39285e50e421962388c7250e424f0c38849158e4a0d5c1a687210cb2197c2f882668e231c445bd8cf71bfe19a46c4471196f61c4238bccc919511c462e487250e3e18fc33186671b091abe5bd87250e3e1724357863f1b79189e3138b7b0e4a1c7c38893b51b791c4631386af9b6619a46b9462796f60efc03482b70e4a1c8c38f8721030a1c4401c89150b72172438b844516062c4c48c8917162a47c42d988050bae17e42f285e71622198c3138e0f0d5e1dca38bc5c9122a1c445bd8069056e061438b87230e3e1a8c3878d988e2f1c94391871f1bda1c5c2548b0b0c522c8248acb7b0e4a1c7c48a93b51bc924563888b7b00d20adc3928723030a2c3c48a85d31912322c2528b07123a31da645c7250e3e18fc6fb49158e222c3c5bd83eb00d20adc66f8c8b09522c1c2178cf712292c3e3888b7b19b6337c64585bd095233dc48a8b0e99ef1c9438f93b499bf0adc97d4cdb8e461c7c2e9870d0d4532fe58d86b3162d322e15b8e030f32)))) (q (q (ReplayFast.packedGroup 6 0x24a258ac90b1b491b0e2fd86c292530d341a982fd1a160d5c1a682671b5233346ce8d6f1aa612dc124892895cb1c04477496d805e2d7a4b3c0591c01257e0348d2a928b01a44af89451a85257e1128223196d251e0348357068a08ec8fe8926928b089c64f49359b7214cc29280690a6e14b49748001126a475c60b40e99a9e35ec6c28d8901d235ca48cc1e303d231a2484c0691a9e34ac0f28c6c8bef01a41ab8345047a14cc29684d31b12323c6fd85f7121210445a94917922e193c3258ba6922f310c3268b9a9217321c5c68b8a921301a46a382251bfd240638f87210e2a0eec3b348fb8e461c842f386e491eb1c8c38f85c50d4523be39187211bc5239e2cb86e491bf0024120823d0136468a46cc20f059e0e5c1ad8921005201c431280f50479234e0048397041e0a348a28d0f02c64fc494d802727ee4bda467c395236d23361a783410581231e027896520123b22460c009016e503a357c6af134522f600485cf24e903d600480f501a922de0089244915700249d68c84914b22944558eeb088a3b8a455c44908964372452d1031dea111c873488781c205fa438c62d13951f06523912d14c91e266a8912b23bd1aae35993508c871fdc9dc45af81c20e748c5453d8a860d8c264cc6f0aed00861c093fe802b0e2c32984c6801321c4010801511de14f43b788ef004214f448b801502fe368439b8b150c8623bc29e857b10ae20041d7884f0f06002464686ad0b5e13244af45af81c21bdc13e8944804321c400a802111990f161ce8e04804300540bf88ef1baa057c010871f1202155c1c085af0a9e45342b68919109644a41e240218042190e00a88cc804323bca1588df120213cc1c08021098d18361b186aa8b5f2294a1880218c96236200ac0210c1a05f447781790b5e242c2bc884b2252005448088ab16ba1f0445e45af8b5e183600a817d11de150c2a088d319fe23ea2d7c17d11de05e44848179115600840be88ef0af2212c89783950a7a05e400488f509f6519430680c50b5e15ac3a786e1118d183600a8009245e37622d7c8e70f110f1e1c783c68b570c248df45a58aae2d722cec38b2909164e1c8916688bf048c60c43c9962238221e3c30925b90f168b588d885330e3442941d98a86514a02ac543219e0ada00ac8b7002a00860be8b1511dd005600a817d11de00840bc854f12123782010c5ab0b3a00541e283c908be19040108299080a10fc00483c701de03ac0ec805521ee438484a8f371d2e09dc0308031010a1e343c5917d22422b9456c80010b2641920ecc5a50b3a07843af860880ab0f140ec8593000201542d78e811c4a3c3c57245af8bb6000402d91e92416021423a878d1e5a45f45724055878e0f148688e8b1e622b9401d8055258907661e383c503b24344745905b210e3cc401885dd00be51e4125925883b300241e2860d0b5e38940ec8e5c8b5f00c42d7460da0aa076479645af80b6176c90580850c9e25fc99e878a8533233c2d2859d110e1832010c3c9078a11844608462802b05f447780150b5e00542d2859d0c1600542d2859d00420c6c3034021804242f42d5859d0c85008600a85a50b3a0a643af8606802b16ac2ce8643004200544a3896705321c5485e4967802a1d7c4a3c3c5078e251c21740c38452088c8494015885a137c010817d11de00540bc83bb018a15ec425912f12ce1d54061890092cf16ac2ce8643053242f24afc009220642444adc6652209030e65988aa804305f445288ee802b005401080c301e12556075826c926b01a469f8d3309463522495c7810e5d249e1ab8b7a921f0004a19944a9207151c24b810f26a922c67f48ff503ce3932438c58511611cfe0708f9c8b5f16bc4b3848b12bd16be240848512b5160665194468797155c39f4025a2c24dc2004cde511de2c54004401d86fe518a004c87107960094788890f09be19243a580090b0223bc29e876f0a9e233445b85af1255002639084df003a00540108da1229a06b49ca80c3053200243a988ef0af6215c4008903124e18b44aa490391a624d43168902926b0dfc8a388b692570a0c6644871804a16ac2ce86410c4a3c4449588ef005221c2495cf11004a23046d083cb1e0523062d5859d1182190a2d7c62d11a50f2e0bc8f110eb623bc3aa94070e961d1c3ac890f09be0f1c1e5850711be15ec47a88ab09ba213408e913327060c9c77b88fa853324ac49a862d12d9009678887210b5616942ce8025003a00542d78de511de14f45fa815f1b420e840bc865d041e038413385910ede0dd439b823d06b63b2c0ce92f105312fd66f2817f1be20db41078f11073e3794477853d121e137c32485ab0b4a16743048df7017e03ac13381f50eaa18fc5fa4df786da0904312857b28ba19aa6f8c5ab0b4a1972438c54d10e137962c2890e9993517c2bd4b7b80d208f248ec38d098d242e2ab85591215243e45888ef0b4a16741e383c51e2214f448e8cc890ab4424879906110aa3f62460c54f0c8114f64878de50b56169429e865d0e02323229ecde51b4214f41d08025003a00540708591028e1d4446c83b1109a44cc08988fb11be2dec4604ded86c6317a487cde50ade0f1c1e586cd09ba04f448788c69bd30d7c6c64de78a8651926f2c7591e053786a4188fa986730cc3fc4dd991b2477c45e4dd58a7e237a381c7031919) (q (ReplayFast.packedGroup 6 0x10c0be8023002604440bc859f0b621c7c352872107760bf44a7894d12a224142a184fb071a2b749c18949023a33c2021c3bb1b4a32ac2d6859f0e3e19040218187002616c40c583e30e02181417f8b5301d235bc0f8891112260bf46d492330bed07c607781f096a7061c0c2890d1ade2d4c6974da599560d140c581851b4a0c5c38582c29b4b32ac1a2871f0776382a6d0c5a70b3e18226cec59f0b621aa26c8c7450cc615e2655cd910772062400d818b19560d6a6cacecf1c2a079475e4d918312062c1dc835b077606140c38d09280a22b26c4c0e104cd3616807907904463b7a6bdc8b11aef398c0f2903c9ae723dc31588b2926f0dec1be893699e3061c0c58cf09ad30e046adcd4914dd354e6a988da9a6b05f40bd88db0eba1d5c45f88c9114e23dc47e8a6f06be0dfc2a3869122a248fc98a827d1112230c4598d351171354e08788be9a9f353c6a98f8b082a3e126a9c40b081e3e1a6a7ce311c5e101c7194d49912a2004a0c4d478026008c0c5818502260b0269fc7f70a1e4b6a661ccc3075d33a63808608986b120c8804ac98bd2394242ad0dd10aa30d47494ab5839646fa3b1c16102c6009c6fc939a80e734fc1c8836b041e343c674807306a24fc494d82c1058a1b140ce812e80e701cc05f8d3f0722083c5649127035201cc68780470d8a2b943248763228a05e46a38489091e2f8455a8dad1855351e1078d3f00e60e441b5915b1a1e33a407780eb120e099c03b8fbf1ef6053473a4ac980e60e44107836b195e33a411b82c70b9603ac551c26d128a099a3b1c07319d21d8c55182371ab52a8e1c887630ebe34fc8a0820f224e1b1c0d48d468ec701cc1c88d3f22820a248a2836b22b6343c1078d4f224e1b1c0d480470d8a19245728d470ec61c04389817901d6241c1338d4900ee13645328bf11a7a2b249158aa29a9f01cc05f8ce900e608dc16385cb072218fc07586b880e734fc8a283912282083c1b5914f0476069c0398bf501b645c2039c36b041e0e44657807301be32da039d22f00e6164a6a3c5b723f2164a674c20f1a7e0dac1c88d4719d24fc41ad4d4980ea01ec1334d479a7e01141c88d0f022534fe1b58d3f06a601a416187230e3e1c2c3514d4389e651944de4d3f86a6509a170c28d11a61c8c034892705c20b0a5becb7d02d534de0f98db69a671c6c2a387ee9a57085ca284d0b86c636f267fd13123bd222e13a888a99d713a42bb4cd98aa631ba668c49b026a135a666c6dd0dae16ca661d1d90aed0ea61b183a8996f083c65b4cc1841e462c65bc26722b222f411d451d8e3a1472652d11f02d5328e89791de8ddf1bbc8ef474186be4ee211ac1250e8107de01781e500b207dc0e34233846608d41ad46818bce1a042d94c9f8bce182c30387090409323e2f194a12545321e0f38fee990b00c420a80592795026e04d8045001124ee2d0830d051a168c2cb893a98f72594a06846287fb01d41fe4c7186c60a1497c4c6f8a7e15da636c3631dee44fc67b4c69892e154c25f47a98ab21ea42ba4c5b8cf61bec3754619809237341f485d10e75027e30c809f08790026004903a856700241594c178012506a5fac0091a6d2e9e0048cc2973700249d84b8d8012461a5c5c00923492c560048c8495eb00246684ae58012330206bc00901ad25d60048cd892c700246b44947801231ea362c0090d892516004927485c30024170493b8012316a369c0090da524d60049398925700249c8490780124d0a37fc0090dfd2406004922291f7002490a45b3801216ca013c009004d11c62388f3b08de43fa238c46d08e23cca47ac30d237d1b0e02089748bef526c6a9452d8a86155c49545258a8e4d521a6c88923cd05d64008d8c8087010c0ba8713293105d638f8723120214941f1872511ea1b0c0ba85c71ade07c438f8da70a5a2bd20f8c34d18e105d639187250d8605d42d3860a82eb002439187250d86401c380871f264216cc2f588fb128e08a46b7894703e205d21a6c06903d234ba0bac5eb06ae0d3413487230e4a1b0c39081751b2a321c2fb48fb86ae0d3480382690e42525c58a46c38012501436148f58e3e1c843f6c76702fa1d92296cd9d1b22105c638452580d20d141a982c30e1623d21f1c70b25790bf60348d2f1b4e0a8467542298b861902074c069128a34ac65282291b09010e1ab834d05fa010c2f581fb1a0a03b448a826c8087240417e87ed069a1c841a9852d05fe1ab438092c911f604f40218f49122a171c0628db9131a2c14519404385fa24043f6852d06a60d3417f870111f604dc09e92c90bce01ac1ab834500d203bc11d87250a6e149438f872104d203b4021859f0c8211941f18db9120e258c49d878912b9010e00483570a6e029c1a2806904761c9439180270b66010c2e285c31b7224d40748945138103a60748d768a5b14b42998ae517162e3491892ef09a605e40a24b8d97161c7c390817d0ecd2e2e004806b0e4a1c8c5c68b9b012a17ec300817b171616ca5cdc17b248d2e3639287230e3e1c845c6924702f21daa5c6c00900d602542fd86010ed616cc0bc8b8b8046050217ec2fd0fdb1c4c3f6492980da07ec40342fd920214b41a683530a6624a43808ae511f60bf48cb84d4925324041a68353060224a45bdc5eb03f636da494c0ed12512d4e0f18d52925314b429984d71202) (ReplayFast.packedGroup 6 0x22b4074823b285e35cc10e80130046062c0898dcd0592354c7a58f731ed63dc42518aea917305f445c4d73915a03a410e83e08d771b3464640438312061435d804299ff33fc8de48678c56219a23dc4890c9e033423d93e89adf4784898911a90cf12242a188669ab708247d140af812e02ba6a3c37b262934fe2a483a891b70e7447848b1830e061445888db1aed34d62a7873a81cb069c5fa40e381ca038c0138b8d2049017617b82f506b5002e02e80970015040e14981029a5f01ec63246cb8d960a541804d278572408a68ec011001a051a660c0411e2523ee1b4828327e61cba44bc37f28c634fc98a455182c2241c9f842e1872e4e6c107826703aa330444b855127e20d6c8c582e11a360b3c4da836d134a268c2fb89ac8aa30e5c9cd820f04ce07546608897120e05841ad836d06ba02ec05a80bf23160b8468d82cf11f626040bd8b8d02ee15444da89a9291626c247dc9b5134a0dfc4d489a31a92317a44bc3970e461c848c58725041e099c44b88fa99830e5c19f8293052a241c6604d1b872e083c13381d50e3e0dd468d890702c24baa68dc3750e3e0e5c10793f123823302170c37105c1341e7be814d1ced030e0618ed699e318f48aa9327047d33461cd919492a30c344a8494f84ea253a634c4e118d108ce03482328d57155c3554cab82be367a583c417160d328e1a392f0990f09dc81b492584ee249263ac069261531960348ecc98270164643468183161a025c5c56d19a116ae1c785aa970301149194927861a341a37ec5c128e90d5e2e286fc86930d241ab445780d2405204fc457013d1b0e2e486c2868b0d144934b2d8c6a31d255ac0691a4d25d60348c64856b0ad408a422d86ca08b24b1c38322152586198930892a30e5c5c5494f86fa2cb24a6c3512829252e1af939e85bb0e1416e4937802649ea492c3691a39248e1868962923f170c6e042ab80d20aaa1abc35712e924362b591cd1a563332482d349135523f614a868490b32d3c181447b86fa143c289847b1072209c195885891d7328c42545ad86ea18f485243e191d606240c585ad06da50bc312802907c20ecc47843e186da0f82464c18903161c841ca835a917309fc46445ad8b5a232413e88b891e31c7c9e345ad8b5a23ac0c38189030a23241b688f10f6d16b647585ad0b4e061c0c4818b030a09fc38f8375285e08ec312802906b60e7c075891e91ef0e7c1ad48f181d608ea475c043124a03a4142890c8ed31da49dc43e18b5a167c0c4818504760f84a1740af806a02bc8f548e38b4e167c68d48db830e061446ac8b103c607a472c466184fa19849b948d1861a0b0a461c2bb063d22fe1cb83069167150c1d448a78c9a34f23e5c27f129519061858ab484ff190447e838104fd190632088e30f9624dc461837b04ff09fc45f88f08f9709fc47888a706fe22fa320c8f706c6190467788a68c8305ec32040d1874a03423b4c7f7225e44a43e546a586c64ee213fc8f70c8234d413f83af0ff244cc3528d7323fe151c46d46a586c609fc1d787f92266317c4688189030a0dc405f823a84ff0a1413f88ad06e20c646a3464191ee0d8c0c288eb0c8209f413f88b912a2229c1bf85592916234405f894d047d190647b88eb0a860ebc3ff87f50762235213fc27f1165139e8bc84e684ff09fc07488ac8bef356c1988f5a8b6315648f041d98a8635e2074cb8101d21a1c32080430b3e16c437885f70d4a0c2c0ec88c90d0e4ff41bf83ab0fee1fe489791331166230c47b91e10a1e514a0ecc8c927fa229c0bd88b3118636343fc913311ee0764475473589da1adc37a45f7808617dc320817f0ea61cd418587688f9732cc90993708ed3229c4618add11f91cd607486f11b3917de02188c902be03a42fb8735120917de4a8892281d303a42fb817b11d517de3b487cb06e6062c0c285f705911f2e4a7864100860c7c4b080e912a21f2c491c8b3117223f413a83af0fee44a46a888d48f97248c609893711c61f2c24488d49827215c40083ab06fa22e249bc399030e062c09e8c128ed315c4074815f129e010c49b8377120a1da249bc0e912a22e044b08641061624dc9fe83ab0ffe1fd447b84fb0a8615dc2aa88d49703253c47844f189e231ba074c8a7129e03a44784b538ab213ec4b8c5430aed03a64b080e906fe004c011818b030a044c1648373117f236c8a988f681d303a427b88da81d3258449193b90ff61e0c37c80e9117d258602188c884a30944126904092bb1ab49ef494f8086253c4644951830e06241ce8d88929f253c32083191a6a010c0bf492386be0d84491494f9166253c3208751063234d418988eb06c24e8c5c083ab0fee44a445c85a511f9253e320831902be34d40218377120a1daa168c71d04121934168494d8c4a2e624a4c4f318dd24e6101842e923f196413549058e420e848ad46418c8250142d3859f0126181a320d4050086061c0c48641120a03b4133826b073e4e82320c6050e02006c0118641127205040bd891e92731c04302870b030e062c0c282ff287a34d448fd075123e2584244895c923f124424389708c83061c18186411185244e2ac891186d2522a482c905123e0a0c49c490584ee09f44924641a0fe3ecc16b903c80870ecc02145f78026008c08941f1a02641f411290cc81d31a3c46d404399561c7c47b8cab1b4a))) (q (ReplayFast.packedGroup 6 0x225e2a391fe9083048c44b45618ac2480234ac69510da21020b6c7232381002e0b6800a90c305b4430477f82da1dfa3b8c16d0ee116560b68594908305b4420477b82da1dea3bbc16d0eed368610885b29b3f47845054d9d9a1e45140a3486786d2219a6cbc4fb1881364e8bc945a9aef35dc52d4d9186ce522a6bbc84513ed33e60e58cf89ae7072c1878cf99952031467c46218a8618845a94aa195961ad45504d53a6ae4dba6a4c3c7288a16aa64dc5630c9e03348ef919d186923161b986250e6623125aec38104fa448c5ae4c83841e4ea41678649018a30d263cc48918e709f458a4c1785ea23e607f88f88f031e0442248b384fa22cc4bd48ff9dee45e427848fb84fa0df48ee48f980ee051a476c31700e52396240865328612376244864b2861235e244948288f709f423d48cb8712122406694808ef30a341858778918b0b240c6928e917722cc80b42a9831a0aa245ac7ab11361d0c93086ad023a0f1a440c36304fa2202454c487223920ee1ed938a8db3047496e46d18dc20f1a364c6d10d9204aa321c2150b651416184807289cf0e6c36c874e897b1264667447d8c9e0e249ba441b896e436a0bbc56d046605da0b6c16d083511e610982110869108e6a491fe82db05b427988dc878718ac47d43c1a3b233da1dfc48928aa4d221dec3a10dc2364a0b6c64311da0efc32188ed02da155c38e83c30782108c1de81791195108e32188ed02da155c21143bd88fa22a20b6c8ff02da232c23c88ff02da232c273864311da0ef445485590979139e32188ed0a8611e63aa88f8877f14fc46e416d91fe0ef4454837f0c8623b42ac83bf0782235c2448c9b0af605b445d884b10ae03141cf8821100211dc00e8649231622d21dec8d7077a190c24488ec877b0ef447281791196190c476857b11ae0e8432188ed0aaa0efc1e0884b10ae2084400847908ee0314324864f1f3a22ec462918b06f6518c45a4479877e0f042aa8478897b1c6c25e44db81ba036401344bd87860f0423ec15d1fd90ef61de88dc88470f0c1e085770846212c197832d0fe510a62a184e71089108e1e183c109920cd419b8fec883f0a0c1d743bd877a106e32188ec877b11f42ae84b10c860ef41df853f097a106c6da8dab0a0a108c20f8c72883711f425e853f0aba12c432183bf083614146e384db083e320a20dc47d097a14fc2ae83bf0836107e2bb83bd07860efc425884d104a20c425f814d0959106e20d8dc7085231e220dc41b083e320a26dc06f2882136a41ac30d12b112f629f855d0e3a0f0c1e08fec88fb20ec32183c3077e0f0447688ff1152154c25e8cd90d5a212c6468821104a192425f811d0b22031423e88d6897b0f0c1df84bd106a336241dc64307860f040ae855f024a305c41d88370f6605ac19b883f0a7e23b264dc389193534fe6f986069a3702fc31e8d649a23120c23b4c9b819a05b2321c64302f622a24bbc3291d4922be1468d968c87190c3a988ae82db0efc1e08563233e05b2457c8ff0c861d8446588d72692228c400801d0c9634f41e083bf0aca227c3c2847d019a048c57a88b5117622bc9d588c491e71e1423b464391f223cc4bb817d1196190c2a388dc91e71d5c39e8c9b06fe23cc8a988dc8c870d8c38d815d07860f043f98642999b34cc3d549778ac615944bb4cc18d16151c9028610993723fc3ad88ca982f0f0c1df8125097d2e6e1b5921a85ab055c16a86f483ef0b5c0fb423184620aaa0ecc687226607625c6c3e102ed2c5627d943895eb0a141d742ef85de0bc49c34959851a34424abc631025514962798a6f0a4a224c28b87f51291247e2a6873a81873bb4061480780de080c212880687a7019c204927124d20f4a34cc5fb033a449c48f869704261a640954951872e0c3c9bd4947871e24849be81cb069e1ab48d982689277194c5ef4935896e12cc7de492b842a029a491ce7703ca4032486c04b25bd22ce3ff87f50fee44a41c085570a863644459490781c209aa432c4832522192c43248e38c5234fa46fcfbd1f9212cc7e048d38492017c0e041f38bce1c0430340e383e63302009c01301c523260098d1a8aa3004c2a848c18026243204dc013013522e60098ccc9163004c49d48ad8026234a455c01311bd217600988c09013004c455400980260022159c01305651f2e0098c168dff004c64d45f3802617ca369c013173516ce0098b8c8b4f004c4a8459f80262c521f0c01315e90ece00989228637004c4a3427f80261b4a119c0131269062e009892a8313004c483418780261bfa0c2c01310b904ae00985b2804f004c01340e9846606ca031c0632531008e0278d268027004c01181e111c5006e38a83228027008c009828107c1004e0c38023030a04ac385871301d20784009801b116241dc7fa903d20fe0254215842528e61014838907307a6019c93492708257008c0f08da081d3008c0f085a70b3e33a2021c14f02a638ea011c8b9115a03a40c4818b0046010c1b6942f0c4a00a446483b311e21d92021c8b902fe008c3b7815f117222b4074818903160e4c4784023915a0624074812b229e010c0c2823b06ea1f2c0098023022235cc3858d5304fe3dcc4ac869112ad04ae4568187030a03bc4044043915a061c0c28043063604aa45cc8ad01d222e41ba942f0eba169c2cf8607080a161439981850312) (q (ReplayFast.packedGroup 6 0x1a1c08282d495db477c4ce4881850a2bb2349c30b033a46fc0e9916c80430084781444d851e02ec089427989e613ec5294021804231cc2268279172a404c5c785550af2213442b9133100233dc5bc8b910c2214945c988af16dd09e60108c73089a09e42aa8a3484f330bc1be857910ae20049ff8a3e804311346398881004209e44ee85410aaa36cc426913313ce138c4dc427984f2292c52689c504ea37c213cc37d27fa15042aa88e523ba09d44e84021910209e44ee85410aaa36cc42b880113ce00844f442798a820df46ba8a4b149a0d8c6f88557234e09e42bc8a491356213442b9133100247fc6bc94190c4a1a1c34989f29aeb0df42a0855511ca36cc426885722662004726941914d626dc4ff836323fe35e48d386250d0e1a4c53448819aea27748d886bb0c92220452551b186fa292c5248363234f13eca2c4d758a8215546d9884b10ae20844008d752322469613e897b223628428c8c9e719ee2752639d191089a31cc4ed8a351482194ca0e9430a3470d8499d4c738a82464463989dd233f16745264c73a32211342a085551b66212c8948c731f5215042aa8db310ae20041be88e5283227fc13e88af2236284a639c5410aaa36cc425912918e63ea694889e898e715046398fa8a323464422689dd0ea246566398a48a3234644226875113b631cc51e51918a8215546d9884b104235d442b8801089a46448ca89d5137246761b08d8ca32315042aa8db3109620846ba8857100211348ca919113aa37a44e951918a8215546d9884b104235d442b880108661d444f291830e3e15b40af8b1513aa3634142832f065a26848c887f2a32b11343a885550a8236cc42b8801109620846ba8c73141e464e13e911aa32312546b2914f042210d25fec64f1bf511362268a189277155451188d7137d113649d8a17089a12862798a1a889b2ff42aa84330aea2134899881f1446286c62f8629065a47cc22684a11a65463e4269133289e288a8c1c3a1017602d407581769aeb15b46ba8f9d0c92460a8c3c5710edd24ee50b89d7230e1d4449d518793ae461c49dc541143224ec5125187943228842a085551b662144434864f1bf6212c4108c35230e26fa6fdc62d1bf5461e27d80c50b22047442787a302b201fc0628591027604d40c480f092770e2c49d488b86c2222a588cb111aa1460e06291009bf709dc33743c989f6155c1e44df18a8637ea0edd21f0c1106d61b6856b1be235d437085f11a0a076c8b6865d078e00340da5175823a1b4266dc64d19b5447e36a911ea2db33b432e41f78bc207da173c6db0dc60b9a891d12309b145868a48608a20315548804f879f0e05347e64c2d89f613cc6164ced842633b239bc56b0e8e137221ac7370c6610d28adc07123213fb6155823a85cf0b9c7f651518dc216aa1e5c6ad0c920f2a5f6c4f317d945362e192d2a2930fdc2f384d8800f147c0035147852236b2788d27f1e2144c621785c70b6d44ae2b58d74a24f10bc2e391f8a2471264373511f8dc21d92889d11313c9445e10880a69e233c4432e511393ce21144e9510b8db604aa47ec49911f9436e0ce8dd8a14b0fe403e463f8482405c31f41d187f2074403e50a3885e0124850c60307d1040e09b810291fb1b6c47e48ab920222aa575c41715d5424e2f5860a836b16640da508ba5c20902341c35b0d064f3c26b507f9eb6427a344c5210a3e1a22491c923209941c6107836d222e45ca81dcead1c153c1e2cb8f06a06f0e44107836d22e6405c35c863ea04b05848d35023833a33548a7501b9f1e3a4c0a68fd8a02f09042e7823aa02b05b431a46838a661a0c1ad50138a8615045ca4fed9a4a04aa7f4cb4f0e2617ac68286509fcb460c38987010bd6464c26c478786ce288a151c4f3021e15d4151878710ad3f263458a2091d723ac1d84fb38d3a3ecc68c4fbd851a1b541cb830d25ba0b147d9d26f23c531862908c609c13491c8f14b2d8e8e2cb2552c38106f62a9261ecc3d187238245f24fa991ba29a27d1c54f0f952cb659688b89f0b45e41d84f7d8b3e23027b9c53f14353d6e7b884a92109236e10788da9ea30d8c5354f3b82c2452278ec35f11f53c4e21785c707d13c46109824091ef1c8410788f69e1f465c8304ef79cea412c0f390749deb01c48c74eed8ab24f9a76ac74f11e217c4107865c9d9f18749d94ecd827e04dc0134ecb8b1e3852764c14d1fbd393613c83ae9c77192c61a48af861a22ba70ac28d060d18d631d86350255119e23384d49c1f1a748aa47058df61c1416242af80d20aba705c5f90bfe04aa5c6c39d1719149608785248d0b12643424e05803e126c21a4e0389f613cc6284e0189f613cc61c4dff852623c26fdc3632875258e35a89629bef06ec16c4df1a5fe4de44674de58a86155432785731bc751743384de19be6348a6ecc8cd22260b1a6eac19d229e08fc3998cd49b8f34ec42548bf83ae22fa6e0c68f0df123e647c82669b7b0d7c4fb462f8d1e043c3174db98c9e490233fc67f0202127a6dac541147136b631c863302553086189869d184136ae347810f054d36a63278c3497b3303ca128bd8964f0e5c9b04afb95f62c9435a8b269b4f166c96a4da587b6118a55ec2b713911dee2ac8abc8b2b1dec2ca4acd8a8615e48bc84e2957b155455e405187b60142550caa115992d66314862b16b1) (ReplayFast.packedGroup 6 0x1f3c1164ab38a82250c4e2422d850208b49b24a85926e009a488cd0f1922189431c8029192e32bc0c480df1545219e2ac892e8117022c010875910ce26742ab848f2916520c62388ed1305219e3ac8559150a219c89791e115660c44152891113a12ace48889bc950b15643ac8391041e23b44898d9113fd244e2ac939310cf212c49746ef862234ea045c0210dde219c27d8913150a260c247808a950b13ec39083910a822d4ca32884d2266138c9bb89bd137618a4895828d06120dac014919892271c841c88651109a207c89993771226261c4c8862900e62ccc0548c969227244c48ec3bb00e5244e2a084fb28ca1944426913326ee214443489f313d61204314912b0c9219aa433c8671332244c4e648678e4215041078abf223215e4425912f133218a46c891e1005227ec5cd8a0e8ddf15c439387648ca313ec247857a8a27193c13b886684a70e0c0dd82528117322415b4021811600845598513171e2e5c2aa84890eb22e4ca2d884b109a44bc899865116f205e48f08a848ca31d645c98395171e1d54370912b172a4ddc46b8b6f16560dac34991508a272acc04580210ca205e42a1850f0a262e84244864f0dde2aec3aa93f48ca32acc04580210ca21d6461583b1109644bc8ef891c8ca300840458ab30ca205e44c74bab84f63792328c3890ca22e840668eed270a13ec88c4ba198521d5461546518712232c6138c2b09f62d4ca329383109a2f8408e91330dc21942559c08b00422e845c7942d12862aca485c90b14812e86045802102f228d43c4898e956705e4542491d82f22aea485c755185d21663ac8a408d13194c8094651878e4ddc5de430387ee1a22045c48f0606022c5598020860700841818759011605e432847118aaa155c56046518a8247aa181c08b0042242c045891d004205e42bd884d2266266c314899927f2264a126c99b188e317a045c24d011615042ac8579109644bc18180210eb224741c7831109f227742ac854112862e845d644f9851a34ec4f4424d811615042ac8579109644bc1268559060747844ea424d8042247404587110a8215642bc884d22660934370912b00422f7c6d99150849b1b841e38bde811715042ac8579109644bc27c80210712477c776816b023a0c0c3ac865f23c2022c0a8824d0b3a2fa2126c503062219440498e63049a39ea328c6d5062221643284303811615042ac8579109644bc8ef8e00836b150418184e30369022e010891d09f2022c7f44303a8ca2f9a0dad4651685022e5d585590a8215e4425912f071205ac08e8eed23be44ac3708649078e2f240458b351b222d8a045c6e1225603141ca836d07760c0c18085f1036a0a4c788808b03112f2642888691bf52eae2ac85410af2212c89791df233d242e0bc93ec89f3242c01084f91565242e0108bab09f21d644f484f9179215042ac85791216212a5e4c5410ab215e442591290e861ab48979261023a008448e84f9078e15644f38ba19b22274a559c1791309242e8978d8f13a913e60108bab0eb215045d0890b0b3a13e2485c54107123bb4066890b179113e60bc84f915652f2627c8c1a974300845d58bc917421d646244ba180422f240bc8ba097932f240108bab0eb2482c2a0859c989305e44ce4bc980422eac5e481790eb247ca5e4cbab00421b542a09413023a0f1c2bd884b225e477c2ac891d0eb216746248d911791484e4cd84e3130502ae3cb80aaa4171504903d46514253fa62a08fe8a40b138c5249377166947f6a3289d4a33f15048cf51f780ee05028f9cba113392eae60f8baa9e6f03b4128cf3704a23c841258f18a2a30e54184915125ba17c46824fe98af6212c89791df1fcb51945034db3862a0dac1ca8693027e454414681d30cba187c584816328220352623c367130d2ff604680f0950718a43168a8297bf15048894bab97560082485c38b17be13e448541ab831236b4120823f042624040d5812a975715c42868fe8974315042ce8984923b123c48e4b9f8316333a48ec0210ebe2472576d44d01e12a2e5268aed13d124766d98bfd151613ec48e4a8b8a822afc2bc884b22522e7c5d08a8b26e22eaa5d0c5410b3a2b4c64d8c46923b2474543cfe50c9e1934526491d8a8247cc8fb8a87123a2e828fbc57b109644a44f49349130947ce2a0859d23d6326c52651eb8b3a26725cfd1eb151a2e7c4a18baaa3d716743278c46a20315546ad4fe9877642ea546ca870c962a327f2c9e90c96277279bd09520ca092479b4db38eaa00825fec179004123962418bfc83a33fa47f2408b8116074234cc54111c9173e18c869881d3173c0744d5b8a8236ca15ec48122010abe15e82ae99b309dc6ad44e189c2336246bc55511ad2e6e1c78b9aa3cb0d84981490389ca240a17ac2f527911e1e1af8786954b0dfc5524d2f841e0b3a3f8c7f11a5d19061cb864091630e5c45845d58bca17525bec37f16f91d8e1a58762915b0dc44564bbb89e64aca5d7d419177633dc5d751d786c213226e5c5431b9546ce279853f2365473e3528a4aa38313cc52151bd89f613228d8c489146900868d88a35091200828dbc4f323670d7c26451b1891e0082809c4fb098d3aee2448a189be312242478bf89af318a48ff4d7586be4802639ca6b136e274450989ff1af2067418c828d06e23aea5c8c9b713a2308450942d5919a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d634e8834972b1af49a64593878e16ac45b8077246e46d21bcc1d70b250cd619a837914492ace186869d1a4249bc13f85b325b90de62a0802102f2512452f84e90aee212c428912f104a21a44ce848f1b9e04943778b29240e0de419389e9018a522c53588c913a218b433989b7061e2aec3568d9b14ad0f2613d9074866b00841e48a1d0a82155c274857710962084894884d091e0cd450c445f8396241a1e4c5570a8205e455984e90aee212c8948b410a82155c2748577109a44cc42588211666123c2ce898508be2e544c18acd13360f243af8998972b1414464824c956705e42ab8541132a123c497859d1096278489791e11566282a5c9d1811b3912e60498673136d0cd638e84330c96457c8b5847709720cd43f74b53a84a1acc5ed4b45811203c25a1ca11159a26f25a0cb3312362622599c38d1b9d2b0e4f28a5b0dde266249dc17914491bbe1c48dce86b30ecc1ac86ee90b312442bd466b8a864c521e0c64b1a79022e1bf8ca680432164010808b078219ac1ce80e11f3a3fac08e813502762ccc56189c312761fe48998b41056e29043a88a3e9683022c010866b01c23e741e0839d1fd6047409a813b16662b0c49d87ff0fea155c4a48a3696672814107818904ce45c40dc914f129627c2485c71f072e083c1ba86ef204a04421e0c08b0782285a42cc02101160f0433580e11f3a242c50b8ac312761ffc3fa91b110b12b0e1b089c29277363420f8b4092170084335890b073a03847f5813b026a3e74107837523160624133823b0be224ea485c57107821dba42ccc2d0af519ae78183c182f2022c1e088590116263ca0e808b128628d22bccb5322f20ada1e0c3c1011646c21e0c3c10116263c04580210ab2242c2bc884b109a44bc8f08a05147a19ac2828a351482270c3aa88d7147d19ae899890b148227c43aa8845147d0f0604591b10116263c51e84fb0af6212c8948329a69228d2045c48f01150b6ea1b83b081170f040458541004203847ce866b05b61d4419493fd0ae60dec6c687f90ffe44cc3fa85790aaa2e545618b9916c515ce2b98a070aaa2b345084573968a2d0c2aa9488865303842c8813b023a3e741ce820f230645c4133914f03720ca44a5857319ee27f22b9c5410ff21ffc89987f50af215546bc8bc68653150450385551ab62134899857285b719ac045802101c23e741e08b3305b60ca44a3c28316290ca652485551ab6215c400919d141d0b6e0708591023a15b47ce84b1139a13ec58a857b10962134427885710421f9c40f87a3100205640ab802d138a155421989bd06f6363419482db05b219244a384770152323c205844e9667022c1e0802101c205e47ce839d0ae2083c8c1826710d61dbc1ba823b127734dc078466b8782022c01080e10b2204740bc893b0cd628642aa8d5b109a213c40f87a3144213ec31681591bd62cca4a3c4fb128d24ee045802102f20f043a88a190aaa356c42787a3094224ec0708591023a460c4a3d3d502b119ae1e0808b02f2251c5c989bf004213ec2bd885110d203848c1934b06ea19248ac86250cd52e4e0bc8a20928f05e48c348a386ca0a2c087932c89170c3c4a343c1891e00840458ba1078203847ce8b93073a03847f5811d1f3a15042ab8381286215e4324884b10ae1f9c400848b28c626f2245c8a30372241a1e0c39d01c23fac09d81351f3a1504107918b0312099c8b88649229e2e5c24583c0972f17c47f5813502762e5a1e0c0e11f3a083c1ce8feb026a04ec0c49171229e099c0dc811d07812e86247808b02f22894010808b02f203847ce85410aae15e4425912914024b4450c4b9786ea45940d54b9589c6292a5c9c9d106c2284c1bd83ab0ffe50849f048a387020b64194933a8e8b05e450c448b8aae0e04a1887450916228c078880101262eba1e0ca13129629345e985550782356a5bcc09301e12dbe2ab838123792cae324912a85b7473416d826a958718a45b14abb83964df417f811d19be328a559c3bb05492a7e1cb921a92271dc43c548ad81b6037c01347b783964b94167408b81163c0a377c30d115915ce6bc8a1087970d8c4cd422d953e4e3c561408b845a022c01083cb0ebe266a1e5c75907960e44489834f0ebe1564497884b225e1bbc8f08a1087971d7c535422d81160084116899913360f243aa899c879313ec24785410aae0f242b9898910962144894882110d2117c46489830c5a19cc4c081cb061e0b3c13583cb259d117e0628e3b132108b604580210a8208b43db845f0ab22acc3aa89d114d218b4247892f09f6212c428884f104221a43c18673136e072c1878abb16552a1609f813715092cae0e58391059e09a40628a4d0c920af255dd2cf0d5a1bda339c2810ce52ace2ac839114d6273c533912b0c5a13ec247892f0c9233244258281225e219e6b989b48f6f15642a080210f6e117e433845f09f61d54903445f8a82283c247845e90cf28446d78a668f6f083c1b683910f6e1d5446480c501be24bc5268551109623c40b6882105260af40d586491b7d1ede1b68a6b225624bc52586491096208415e80c50f6e40dc0ea8551031223dc07d8102845b156401083910a82244c433884b109a44bc8f0822d1286281a116d1290e861ab48979261023a083c1038541261e0f1c4a18ab313e618b42a08943071a1c740ae89ab0fc2) (ReplayFast.packedGroup 6 0x2642220c5410aee213489983c90902484ca328b428793481452543b58a82154c2748577109a44cc90986ef22250d161c18df683b70ed446883c905aa15040108f0303b628742a984e90aee212c4108a0102521c0c1d0815f0e420d1410780e117250d161b887a5068a067418c8440868b1e942a08a1d0aa613a42bb884b109e20843d18345134a056438a871320ee079c82647038b2203146f88a191fb20af4324870283b70b5478183a102be1c8401081db0d03083c0708b930b21076e01093db05aa3c0c2b783a106e215048c38a1d0aa615dc425884f10421e8c0ed819d068a055c0828df30d0233b40c588f11e791a061d0856f1be6323462d9209195a1a041644345823a04a42c88b77018a36a45eb41db8a82154c2bb884f0f460c8c1a2812902ae04140ed434596ee2f6c1a28af691e3451c16444419ba208120edcdf303b50f260bc891d08820f244c481290042051424788d987763efa468c3b505aa00844688541143a23642a984e9041e0e7c2bb884d22662804a32898b02be03842c88267174201dc90888f091b3150450e855309d215dc426913317421d442a0855309d215dc500884f0f06212c3f388d9176e2ace35b93de91b304a446c86b71441236689d838313ad23461da844105aa1d540bc85410aa613a41268dcf28ca0c9ca458a10888300840bc877b1792212c89788d8849b150427485530aee2134899824c8793150427486ef23f90ed616a87210ae20ed414683c90a0a32ac0bf43c987920ed40108a1d0a8213a42a98577051a0dc416a839b08821d44559815f0ade34942ce89d7144226941a2c48f06891676146839b06161672220c54109d2154c2bb884d22660a341b88ab30dea123c5118a1b0c5211043948a210d0e2342559c54115651bd60ce872106e2318c108839b051a057c69281a9034e0c6c2d98c8d1d9616422cecaf303161b7c0e991be87930ed42ce854109d2154c2bb884d22660c2414682d50eaa05e432889851336123c31483c90e5234544c046518a82154c6e786ef064e522c4f3459d876a0c2416a80210eb205e437a859d0ab2194237ac5410042278452d84fb0dea504c4ca46f58042296c27d82d50736047496e86ad13c2213c3c1828d0a822b0c37a848f07921a1c57989ae876b0ed40108b91143a150427485530aee2134425912f174a03140708b2913152e9689988c917412e461da82d500422e440bc82d50eaa150427485530aee2134899884b225e083c1b6839b049a2ca40628267206e07540c48551052623da5c8cb9102f21dea5c8c5410b3a213489987591aee1d5452e497381d616421dac2d500420ed44b985410aa613a42bb884d22660ed40bc8b910ea22e864f6934f14452e461da817913da2d062a0855309d215dc426883114422b2c50d491392260212565c68f095d25ce0bc8a1c876b15041da8ab30eb225ca559c98b0dde275a4b9c9730a82154c2748577109a44cc3aa824c92e715042a984e90aee1bbc42691330eaa2f7a43cc9730df10ed61da877b0b3919463288aca8b3b15042bb8d5b1b2e1d6460043b5909644bc4ca89e123be29121a2c84f0f06214443489791ac24f7a19ac4e909910b560108335076a150416a8a5f0aa613a42bb88571002107c4e842d58a820b5452f855309d215dc4258857225e1f9c4009447068a26744f48a13041e0e74070837b0252099c6c681b926cd0d162a984e90aee215c400919314250b562a0859d051a297c2a984e90aee212c897944705aa0d1438f899d195627a21a2c5410aa613a42bb884b225e511c16a884d22660a344ce89e914d632ac1b1872f0c4a0d1216ac57710ae200442787830f460a341b882cd043a393443c871f133a26dc5c8839918c606741858af305aa29a243cc57710ae2004726837d109a44cc14d821d14d631cc6e58a688d330a341cc815f11e208441b88d25156516762a0859d14be154c2748577109644bca2389e9133a038446489ff14d617dc52b459d8a820df452f855309d215dc42b8801283227fa1dac3350d3216745d0854109d221e442b880119ae1af41da91a31379190e1a7834105890ed62a084e910f2215c400838128c60a342a084e919ae1ab45998ba516821c7c1b98baf0d3a0c34937898313720ed43218c62975f15042748cd70d6627325a0c54109d221e442b880127fa4cea34cc59d066a008434c87ff0fea155c5de4699a34627222cec33500421a642ce854109d2335c35e8879109644a41c084c70c922e944ea820f078a2d025d2c54109d2336a485d1290b4916762ab8541091e24bca18859d109619244f0912f0b5e23666cf89948d331a645d083350042150446c84e910f2215c400884b22520a341b883a515ea16945cc869d18420c3441a926f121626825ccc5710ed923665d7854117c213ec5cc8af5135e0a3438f8371061623646108ba49733155c2d28b9911412f861c08879098e212c32491290b4a2bd44d793a913c12f4e6d083b4975f155c3ff8b998fea24ba34cc335004215045d784e91666150443c885710020e0426386490d320e041d5836313ce16bc4cd46998a821a645cc8a4a975f155c5d787ff0fea2f266ad8949186d2ef64a48a4e975f0e041d5836314b92e8619a8021174215045d6c8dd13e52e869b185570ffe1fd46ad83810a820d7c26484f309d230da5ccc38126b5)) (q (ReplayFast.packedGroup 6 0x123c88243fd87fa113a271c20f072e37fa247cb0721c1113e2f7919704d511062f4842e85ab074c9a080ef0bce4b3c8a742af801a039a023c2bd05321d4416a82af089e11042478299008e008451e8a1709c6144414189c28a231a0413e89da89c71adc09484e90aa6446c1f087f70a2244f2227cf030883110415ec2af185e0af402382d5147e04c442b8801008e33dc50b42bd857a1d6414c42bd808e008415e8a3905aa30bc09888571002212c3f38a3d09c6285a16ac04705aa281215ec179185e008402382d5089e2f8c61884fb28ca0af2247c299091e1d4424782d5008e00842208a3913e228141458a1706f637a43fb8a3d0fce3a92247cc2f091e0b5402382af0262215c4008179142e15cc67b8a048a8304a40928a9c891f0b540238021185e28e4227c4e9131e519450242d585aa0a642278751008e110451e8a17091e46c458a448f850a0a0c13e89a91386219c4ed448193e2043c51b444f85aa15c40bf84418eaa0a6216ac2990e42011c0108c2f05aa28e4098884b109a215c8979133100228fc50b9447131e057c22082b712f6270c8a289da888328fc4f885f7146d10a608e915c87db1b3c6468cd30be20a340af839b0e4251fa1f0c4fb19850b560bc8c2f0042011c51c8131109a44cc16a8a3f131e0adc37789c30a0a276a16ac021008e28e414c804705aa1d6451e42bd82f22ada14cc299008e290214cc299057a011c01083e1140a0cbe2748557070e1af419785110e310af61f6842909d20a6415e804708820e642278373051a0c3450b941d1f66360c66b444f8aae011c50b89f106be48043258a34888313a42ab8441106a04144c78125071a3292220c98f142e35744f844298532011ca0e8131109644a451e86b30d56457c5fc43ed8532011c01083e197f636d446e8c24853305e414c42bd985e00840238a390262213427482bd147e44cc1f08a16857b05e415e43e1870222ec8ff8665098d0cbe48d812917290cb627d878085ab28fc21489f085330abc023941d05310af61578047185e0a66098884b225e263c14c8a40855f00840238a38849b011483641db8252049454c41b586e2057c1cc830d051a4cfc93782c31a4a3484157827f17a504c62a98cea819f0c2c706404785aa06d43a8804702620b54010824d0a82154c274857710ae200420f85410aa613a42bb884b225e511c42b8801109e1e0c3d1884d103e20844c189c5139a10cc0ed89b915ea03842c8811d02ae0564067864912ba3232067c02d090210cc2a982bd08ee01841f680850f1a1e2c8be879b019e025c43c844e83b7154c274857710ae200442681db065e0cb43f78497138d093652d89c9148a12044a341db86fa222c8de89cc836b011c0988541004206d42a984e90aee213442b913310020ebc6bc8283139d06d652285550882356a023c2d5036a1d442a0802105aa04c40da81db09d2154c2bb88571002212c3f3848f15ea09340af83a1008e1a044f289a107c2138c4ea43e186ea1672023c24d02be008416a8131036a076c24783750ca2083c47b804701c20e8447c8590808f057c1ba88f7041e15bc1d0816d052621ac6d69159047a011c5c683e1194519462a084e90aa615dc426883113a6279456589de89c70dec4bb8d8c891f150427485530aee2144434848f223a46520edc751091e076c271865113c21a061d0815f0e421a022cec28d1a4a1672328c77b13c22f244258857225e20844008af5132a29144d788771906282a271c27d162a296a0edc1db06fa0dec1bf89951416278407088c883b736f48d38a5a836b04c416a87210a8200840ed855309d215dc425884f10ae44bc3f387a31002511c0da86510e060dc4271820f133632ac631828914222bd41bd812905b226d40ac81b9063201fc9a044e386e215042a984e90aee215c40084e30742279c72691a5136a1b3c3498c8c8e0715042a984e90aee212c42b8801104215cc2478af50e06292c64189b490cf0384697470393ce3c744fe46518aa60d8ca4541b5836a04c22b9c857100228446f489fc849b093409844e38a82154c2748577109644bca23899a849b0e9478141db849a21340ed424da266093452e43b58aaa23ea126c5411af1076e8808a44836b0e948c3413183b60b54010824d026206d450e85410aa613a42bb885110d20ed44df848f09c628042b98751144115ce2a0855309d215dc42787831565138e31683730742057c390828d18c619cc4d2830b0ae6138c4eb8215234219042d986df126d15ce49089d709c7239450c43b58a820ed20dacf03026305e416a824d03b61c0c3aa82d50a8213a42a98577109a44cc909854109d2154c2bb884d2266212c8978dcf02620c9c32884e3036a12042b944e38a8213a42a9857710a221a44269133109644bc1ca830919f2219c47884e30902292a478c62d159a19cc4da48678a82373c19385532916273a381c1db05aa1d5401087028883213489989c909c629721e4c405263509360ed82d5004209340bc83c9143a27b43a88b40849b15c4126817e8793150450e83b58aa613a48c78576849b076c16a875505aa1d6401082d511e215041268dcf064e13a42a9857710a221a44269133109644bc1ca83b507921104240948b139e18b4339886691e31d5438148d193ee043c5274703932a1564497884d22662af452e41b5836a) (q (ReplayFast.packedGroup 6 0x343c05d81890be2073403b8dad171a0ac428f943e87270b540bc839280874f940218f3f02a238aa1c9c0ad05ba11341c982d50d320eac4f189b1141a06ec439871520790e4e22682d507561db41c9832308ff1e9481e8d0d14190e4e16a876d0ade0e4c0af82dd015a0dd438f828d18c61bd4692821108fe0b2439986a1047e0c6c05d8ed50b66385223fc0ad05ba1db416a86f508fe08fc05d84e288ff02b43b686250da60b546468649089a0eac50f83af23a61ff2226c0ad05ba067423f869d06323354226447f815a0b5416e89e314c21db42b78393033a057c1ba847f1aca1b1c05d8d2509c60b246f9818a89c7478c4b9447f8c4a0b5450f8a5104fa13dc1d787fd0ff621a43c186f71aaa19b216ac2dd015a0dd438f817f05aa083c039839112210b56056817f05aa0b74271875f0eaa283423f8a8915a22b3c3378a7489c70dd40ce83151baa376405d84e3062a375457991150d361a84109812b01de17ac9a0444da29e0c64672844d15e5138e147811288ff298456e8a6485ab02b416e817f06121d7c1ba8253051a0b5488a865115e50eae35e8b8704f62c0216ec3ab02f21d7c1d5847f05ba2ecc5e68a9315ba1d545e842dd8ce60b7423fc0ad075611fc3c08391041e232406f855106ea138c532816d0356075c6e4899685bb0b7453246799a3a48ca16ec2dd141911fe1d5817908fd19ce3aa83aa88ff28ec4f189971936291a1d5ca1f13f202b433986c50ea219e45068bf3041e05fc1e280e1073a099c0dc8b97073a0d7c1d5894b0fee04a423f912925a230fa362c76d0ce619e450689f90ce60e7c056820f02fe03842c88267023a1a4e0dc894a8cf302b444388c8814b14ec21a80a48ce7287c51d89e313f20df4a0c87fd10d24b5c523466f9ad609ec349447f823a04a47f58c56846b0e343598234883f19246b843a781b64e5a19ccf3b10b90b764cb82dd14c10b4651d8a4708fe28b2129c309051a509c30485b70bce16aa064c4f71b8102b606481790159032606489ca821b0a041dd946e8193265c086817f01921d7c5328a6115ba2832086c17f06de043414683090ebe19e4129930f054a21ec10582d11a6a1a1c5308a5105bf13dc37c42d1936228ec140862d20f1094e0648a64821b05fc064810d13f22994987811526a60eec4d882811ed108ae9a98f80821b05fc064810d0776045416f93530cbe4d147c0410d9752321c62241098daa072c18993d301da0812068c54f0c820c2c33986c5287d02b60568a1e819302b43aa8a1e815b272c6b687e3019202b41418d6d01a228ec2a7875102121ecc20f87f70ff21fec3f387cf0f461e0c5068a6114b2032e39a80cb0ee104263a88a0d14c227e46c687f90fc219ba065c37b1d4a0ce411540c9815a35b40648b7f28c61fdc1418a6513c60b4450640c99ba602b45bf82831ada0e9c3fb87fd0ff61f4c43487a30ea22dfc14188e913c62834530881f148e193c06280c90196094c2c8811d1152294427b815702b2043408489128ee31a1ca1f466f91462942115cce11d4a041414488c4815b35b46e980d1147602b411587e2873303840e582cf27a6241c159c21722d108ae1cc815f0ade1d441158373051a468433786370ce60acc32086570c1119be2a7943f1f461a8432b82b284570a0c1d7822b0ff5041e275810684571e8c3a880e10b2204747ce8a5914c227e4276935302ad02b66e980ad050635b4337837d28c61fdc3e98823018a3e743ed40ad9ba615bc0688a3b1ada02b427383730e3e153c2b7815f1612086c29d810b027a04cc24f410b8436153c2c88c9301d618c4232410789da308a056c751050623a44f189f914c20df4104888b0fee1fe43fd87d30f9e1e8c3c18a47103e032406280cb1f3a164452c811d09da055c08581070ee21e54056822b05421be216fc2df1525209ea30876c8d8b0e7c35086c4904733646dc8c448fb729949b687da903f278c6dc8a4689cf0ba427347e394ca4c0c52347db94ca2d744f147b38f6618c431b8f7d11721ede34d84bc8f67153ca1f8c671f461a8432b88c08d8b1a6c362859f237e34ac0eb818a8e6305ac89787f728c51b163a38d2b063519e64f18c87148d19ce3188637063519be1b08ba926062e7222fc35b04ba0c1a16fcb73190e2f0a0dec6371f4503464e581bd01a2117c4cb856f050618b420f8a0d0fee1ff43f38869148e120c472866f13c6192407091cd0b221ab416f890688bf272c06882830c5a0ebc3fe8869148e265c24188e50cde19cc4f1864908be26c20dec1bd14c916561cb87b686570d1c12ac34f05222a8a106c629050a0ea2105c733206906fe8b0860e837b21c44e58a4705061f8a07bc27b0c9e120c21986290a921c6c0ae8563071230d441c8823104e0cac105820d103e44cc3f787b30fb61144980873102de095401b85bd0cf203dc0de81bf0b29149e1ba820f047a45641cf87211a1e06a436286570caa2b9429387ca90cf0e6c9d74835809a00223c0c20f073e0dd446480eb01be37e48ac901702da36b42cf81d71ab11c0e45c84bc8d7b0a1413e8af08d27193434946ab8ab64dfa349c89f0fae22743f5896287fb49bca1a43fb87fa0fea340c3ff04d51946109818a8b3b0c6c3a740a3851a0b2204fc09f014603c2158c2b1255915ce04f80f08a230dd431c85c50e75123ea1a853a889f) (ReplayFast.packedGroup 6 0x32c00a84e709de00841c989991306266c27d80bf132212245d583b11302213418a8d652266524481144ef89ce266c289899089cf1d54248d3ed0e2226444ce8993091214fc588447f98761e24629444d8a7e295c3c48a4287db14fc4c943bd8a8629721d6c983056e266a1c9c5430a7e2b121c5c4f319b503de06680f6870718f4a3342578f5e44bc3eb87f704ad0d168ef848927110cd62448491155d0af62778543056e124486742198a7e277a06ec497024a13cc29f855902ba12242ba87a91096213419b912f104a1fbc10c8b288197274c00a80cb03761d7c3ac898501ba279c2a185590aee0af44258317071e13e215ec98513ce379c4ea40cb802a06ec4f28985019613ec15e838f051a0c242ac89df13d2371c63742bd93aa2b744f440cb930a1d542ac84fb057a51944f389d501960c9c6e7938322ea278215ec5430a7e2e8a14cc6e303a616aa0ddc0151e0506d614189b882ef150c30640cb836a279200ac179002a032c4eb401582f2005406589ec826b1a2c4fa4055938a01545254015802a032c14c82bd0ae205e402381770ede02fc31e8d65026a3dcc0dd417782ee1dba14cc1791ee615c415e829907da0cd40ddca19140228744d2864f07620e0c09481bb04f6212c3e987e706890cd60bc84a1008e0af43a2855502f23dcc2bb885110d2122435d864902f215c419a8625199209ec14c89a4866b1aec32480bf02f235944bc89a4857b05e47b98a19137e122432783b104ee378a14cc75107260f742e7421988e631a209ecb5317b100560658179002904ee4d9868b1359005614c8a25002a04ec5108a1b0a7e0e2c3448a188277153c512838b1c1e51844df8625143209dc49640159446289450d84f31432150c00a410b8c9e3012065c0cb13a6042c63c80cb13e5042e085813b01961d444fd413b819627f42a1836308fe27ca085c0cb13fe0df44f989f50ca62eea065c0cb0216011c27d813b0432277c29f813d13c2154c1f08283050a26e468d89a0827b0e9409e817713aa27744dc837b0aaa475a10cc13b074a15c44f489df0a7e2dbc1b08581137104ee4f38363027627842a981b591fe277a09dc3ad13ce0d8c2a1813d13aa0dec8de855513b904d637a823e8217032c4f2810b13c2154c27481350ea2279c19a897113aa21341f69133056e26e209ac10b13c227747d491d110e9042e457810b0ea2279c8c885430ffe1fd41d889dc821727a44ef853f11ba277206ec4f313bd032e06e8047043204d427d80cb0c7a4554343827d162a0ebc12187f91e2e14fc41883cd1eaa0f82065c373036a153c2b7872102be09f40658b0909ce042c10d81331bb9032e1d787fb0f061e8c3fc87cf0fee1f9c58a8489148a281c06589c4826b06d427d83a5043205dc13e83730a9e0e84390837d02be2c541d787f70ff21fec3ff87cf0f461fd412184f10a32146c2aa89c506c2082408d828906b6042c10d811d026a04ec0ab885d020a231423242438912290a10cc3a50ae21bc43b741b5874a1bc45cc41a78aae155452640dd836a011c06e82190ea20e9405f863d1aca0f140bb8a5b136604c48ec8e4c82ef455405f863d1aca069c35087510ade0e8409e8b2d064605dc64641a7817e33c20bbc0bf0c7a0dcc12181a70b5a3c4410885ef02ed086606e875128460df413e8a490aaa12241e291dc81bb0af410c83a50ae21dbc1de80dd0a8625ec3ff87f502620ec452240dd8a860df413e897b07521ffc31287f507620374521844d14510d1664a8344889b13bc42c43bd87da284413e911b0ffe1fd4181d4070762292a10cc37d27fa501c10c827d0606476c2aa931513890c0e2799315138d0866a0393fd06fa09f452a84f323b6155452540dd8d761b342818b8b01ba164409d885d08c60f6c119843925ea086423283030cb9037606e84db10ba369209ec3a11f3a44ac1de86e1027a3854185858e836b11340da45818a9e18f4413444d889a0e942b8876d1c1e011a226c44d008e0e942b8854f104e27443128275111629343fe84890c9e458a226c44d0aae508c5ae444d86e61a740238d350c4a155c1be827d16ba24b422641b58b0219ac5358a690a8619bc52f8131066a21340da8a128cdf29ac2a188af142633dc3ff87f507622932336c21125e905de0bb823309ba126c26d466b9166155c5258d5111421fd44a48a548ca313cc629458186fa19ac2c086508cd7273c4e889c50a86194c26384f3138d19463358a6a8b03222c48587f6875b279c1d689e889c7150c4fe447f8aaa122447d444d86c227121e2c53f14a507662a19315166906d60ec81b4866b154c1bd83630a860cd21d5c37f0b010a7e1b3871b053d0e4e64687010edd0b761bb835a856301c48dd80c0855f01e40a1422b801e0aba0d8c08f0112009a056c0ad06ea0ac405f863d22aa45640d8875528ce08ac15c8dd70cbe41ec8658669217d08ae0d88179015a0ac40d88375017e18f48ac87551bae197c1dd811504562f0c5b98a930f122f420d8c0ad0562455438581b10ed90b568638f8102a639ea0d8c0ad02fe0ac41ba80bf0c7a45648aa823f0362359437a82b9075611fa0d8c0ad06ea0ac405f91550c7a45640bf8751047e174c16a4107820e06c462a42d5a71a1aa4788867b19190ac605683750e3e0b7416a815f0726083c1e280e1073a236c6578cb704ce)))) (q (q (ReplayFast.packedGroup 6 0x2154218822d066a14fc12143358aee4e1427c838d090a28ca0c5c1bd0a9e0c642fe8d2b0256062c1488b9f07fa0b12116c6e9289215c428383ed045a15dc19a884b09f2376c6ef91090d562a821a0c5710eca06f43b683bb053600841c8836b053203a4a2485070c1e3bfc2db826904d60d3c06280df01da19cc9c5883b079a25948da8923020a17ec1a08afa864f44cc1d642998ae2173c14d802105321ecc3b7836b07760c9c89586d119a204dc09f84c3153d0c9e14d8021053215c43d9876f097a0eec1b5856b01d20c9c28686070b8e170ca13921f051e382493691a910ba119a193c5730536008414c85710f661dbc25e940701d2180c34c834f0522167c0958ec50c460314312868b0ab24e142bb8327070a2134899872f14211a662b9829b004215c42e782990f661dbc1dd8603097a501c1b5856b073e035c2d486d709321c0c343869d0d32135a34ec573053600842b885cf05321ecc3b783bb0c060e7c1b584bd01ae16a438186870dae233c24c940708421cdc34cc11d0d3215649c18577064e0e1442691330e5a284234cc0e90d17266c4c1868991ae264206bc6a301ae340c94a82c28ae715cc30742bd857a144a2b9c5730b3215c414d802105321ecc3b783bb06d60f64a13921f04520a3c936865590ba118a2b9c29b00420a641cf856b1bf912f632b86dd119d0a662b88765037a1db414d80210b9e12f42b9820b0532181a105c3bb041515ce14681bd0a9e0eec1c8836b04160c6414c81cb019e0e9c6958a8484170a340de854f07220dac10592810d36137437180d70256058429c857d08ca485c88744dd851a0e441b585ab078e075c0ea813701ae130e42e80d4897b130c2b88765037a153c3b683bb053600841c884bd0c1e07cc3038f490bd617a4134826b2572068c07583e708c112f62b88765037a153c3b683bb053600841c8836b0b9e03a426e85fd063234ac0c5812b097a0a4435682c303ea483c33943198bfa45948cd8659069210dc2be846507b603ac05b83190ec62e9a26ec4c30ae21d940de876d07760a6c010839106d603a4248c49122c1130e2b8850d0eca06f42a7829b0042173c07484dd012617f432a8d2b0f96062c095862505221a1401484c30dfe1b6c3568573018a19ce339822d160a295a116c3ed045a2b1a339c53f0ce62c149c28385142519ce3888c6f1096213c27c91290f061bdc8af8ad28cab17f48cd8659108e15f226ec5710eca06f43b6836b04a613720dec5970b3206f226ec29b004203a42b8876d06d60e441dd84910a1a1d942a78eff0caa4a0421384dc8cab0e441a785b704d1137669587330d36062ca0b800708c60fdc29880eb1eba13722fdcaf9163e2c8c56e8a728b6715f432c4491a48e49f41a7915b230900261cf828d19522c240e58641019e085400490ee868314fc4a4849718ed0c660e6813284df0a3454f8069058501f604381cd00f903a60748046828f14849824139a342169a099c26b04ce17941a440e981d20a6c010857101c205e42488147051a0c3409c826f0ade249c66988670266072c32a8cd110ba169c97a85b301e231ec6d8426f861a0a34248876b06e6153c41383990415051e0a3829b0042038434480e90ea212441ce86b90451051e14d80210d12319c070859101d20d0418c87010e1617ec300867302560a447568ccf1a3a051ca1a826f05890d0614d802101c21a242c8849101d20e748c28341069e1c54385926f24f91a260748715053600842b881790ed6153c1ce88270c6e038412a863101d21a741b984910416346493781130ce71c042fd8297025519be02093308cd73f6425d90f28c1b0c2c8a545f58bfa180c09544e189c2090c2bd41a3834649ac46645ef869e0a442cf82688b9f1c8438f87648b5b43b425d8fce8b4b509c6fe4581936a26ac46b899e8aeb0d3c47c40e982f203a228cd12309a913e64259129187a293429f84f8892303841ce815f041e0dc42d780bf195e32da23fc20f06e248e2074c0e9230d06ee66a826681d3011c2b8876d05360084074854f287e319c350869b0316167c0dd40e986e61ccc31b863101d2195c0ddcc8d0bea241a074c0e10b2215bc1ce815f025606ec14880e8837702f45fe8dfc81d3478c16482c503fe03a2010c0210376032c00a84910ebe146437785430a7e1d6423f451983760054065802109221d643af83930262212c8948da313391246248838910a61bbc3d888a10a31146e1a28a4a8a3314fca0387550b4a295a248c49109d214642a18131109e1e0c4c989990d161be228cc75513350ef63fb8af48043032c00a81bb004214644ca83bd11d6291228cc9950eaa1464226834519b6310a27cca49140e38049c740218376008427c80ca857b1564a328a09137a0af45014513a80e519450844f989f2144c28d88cb2381146e2a183890ab24e142bb80cd10963f941c7828d061234ec52645138a36144c0668559089a15dc42591290b4a2932289c5130a371464279847e8a331d7c70087891c05144e1c4844d270913e63ac84f90a260334700854307124e0c08e86d11fc9144e27c87590712150c9c288eb1c01140e2448a4a89f31d543ac8389280e13c40668e012706519408e86d117cd13c69c28eed09123802277c64f0c9a2b02010c1bb0196005401087590ebe0e4c4ce84e799b613cc4c940218376) (q (ReplayFast.packedGroup 6 0x213402a9133075a037452a86518bde520c4e64335866a29ea2fdc20f06da45cc9f890148a371d54010851b002a032c4c389fd119627ca28dc75902f2146c2fd86228c43296c31089948c47292431089908bf7150c24485ef13ca23ac4cc451b93ce05e43ac8a6709f6146c4cd45ef9b264dda2e7c5c728d101ae03581428b4b03b4063459383c62c922b9c64912c1154e2448a90893b127460886b717b9149e0878a1a8a2726fc4f6818f134909661af884d10ae1f844009419075e0cc41be81b513ce02fc12c45078c7a3c5a12cc63d047e09648aa44f9817e18f41ba915889e300244fe44ef89de13a42a9857710ae20045999363131513be5128d5d133912be2a989490a7e1a3c81884ae89bb14fc52b410b8c9a042a260c54313e6342c1d8432b8e420e7c21a8d0f0a4e22b43128639065600a48a0413d8e7a04f225ec397205112762588b5286830c4c1a04491807a495a242c55d098111fe2cd8702862f0dfc18b4435817611fa010c29b004102e605c866c854714fc15142ed8e3e10d2173c2ed05cd119e1b890da8167058470240b18166000c0584461818600021fec4ef15190fee1fd93eb044e3b1a1fdd0331916426a1a0c39f0d9e353219aca9111ae2a5a18cc4151d210c5e1c6838917110c1e2448b3485b726744c891e513050b4e3ff87f507622a4215ec0cb11d62ed214cca570347068c4e3428f850219c46b086f684bf0e6c183425b9f6e424425a908684ab3f8488484b521f5094e85e822520e908567c882251edd082e14182da83af0dec5d841b584fa06d20e7c625005211620ddcb5916d1068e8f28a4281d311cc25f40cf9f92286a039c721073e343c1b880bf00e64fc447b407386e2083c05f80b708fe090480b80cf004d0026023857105360084074800902fe0dc4107839100e602fc9f88fec8317131c38c938516da4e0a06bc3810a79002602380e90ae205fc004875901ae062c0d181bb280e272459989d08377068c0c5855901ae06eca038a6b056e224c3fa89490262313a0ddc1a30316002418b80d70ab20a6c0108391280e06ec45a82a52266212c15b941f0aed06ee1c694071b9e06ec15b83690c56222429682d309e62faa0ddd41f0a25068e0c581a313a2156414d80210722002418b81bb051a34ec4258949138d06ee06b94071a86271a0d1c0091d5a062c14d802101ae06ec0d18559039e0adc4448893225e1fd42d8894917dd073e328851283770024756829b004206ec0d1c8b10daa068c095872509b906ee06b9407128606ec15b83690c562224296912f09e616c45f241bb8a2613cc61d41a386d61a7c7de418b81d2260c06b80e90d12266a06bc0090ebe03a478140098012011a028c0b7036203c406f8051004d034606f8df8816f085406d8439016e029a067c0df04a901f62a9877a8013002403e8c4b0ae20a6c01080cf0f661b843b786410459033e62580e927da15c42e7829b00421db43b28e03261e082a03ec0e900124fb460f8c4b0ae2173c14d802100fa033c3d98e010ede0dac1dd84bd280e180c0c5838501a20d3c148859f1d8a031427840d1989615ac14d8021073e03a49f684df01ae034436b8499127d062e27d8bec81a3501c2448c18819f307c14d802101d24fb42b885cf0eda1d94701836b07220eec2a781bd0bfa0c640c586ad26721b9c5828291018a0b0c0fa826a80fb307c62584df0ae201f41cf87b30ad61dbc1dd84bd1bfa033c07680ef039e31ec6db81ba819f0f641dd836b085e509c2e183f9051e195203ec76d0eca0dac1c883bb037a1242004c29901d20a6c01081d7073e01f414681a301a2072c32080cf06162ac445b935f23aa1d8c00441a380fa15c40d1876f045b0dac12941a383ae15c407493bc80fb075c14c80e90ae208b49de9407066a213489981a300f9073e92e85d108c5068ea0380e90c060af41d6407d8ae20a6c01080e90532075c11693bd0ede0eec1b5839f0a0e173c03e81cd039e097c06a81a301b603b412d8ba71076181a12fc29b004207340749407066a213489980bd016e0c9c5fa81f506820b0a0d1c1cf16f2181a03ec0e905320a6c01081d70ae24ef43b79407066a213c3c1884d06d60e7c2e785ef00fa031406f80eb1bf20d6c8d0822904be34b48e686ad03464e141c286f7141d068e074832680fb0a6c01081d7073e08b42f780e9053215c40a293bd0ede501c19a884d22660eec1b585070b9e09ac133874b0cae167c1aa82150346181c03e9189064e49b416283418d0e501c289946528a626f219ac4e10ef615da03ecb79012601f42178027093a4712116c29b0042075c1cf85710532141c07493bd0ede0eec1168d39066a44c4307433581da03bc6dd8db718f64fbc66a422d81d2075c2b88299277a1dbc1dd836b0a0e08b42cb833501da394494f433583ae15c414d802101d24ef43b7836b07760e7c13582670e960d3c2d2422d853600841cf85ef249e332a0ebc5710eca153c3b683bb053600841c8829901d208b40eb81cb0c82033c45b91e324ee33ea0ebc28d06d64a0434d83350dca075c67a88b724f90cd6146836b0b2508b62b88765037a0a6c0108341045a03b40498b7b1e9209aa116c34103c203a414c81450dd215c43b281bd0a9e1db41dd829b00420e441b594490a0e173c0c583fb0c0e3d240e7820504d64c6406280eb08c2) (ReplayFast.packedGroup 6 0x543c380d7070e0cbc0988175073a03847f5811d01ba302c900841f12950376028807d019604342ab80dc82eb266c29e898a8263297429e8a1c81af155c50880d714010436086813102f20fb2098c131070e131c0bc864b132104c60bc8988821b155c38e8015021a1454098838705160cbc0ba8177073a03847f5811d1ee60d7c9b1920112961fdc32481b904e2046a0bbc015008e13e44c1898b23ca26420bac047002a13e450e89c923ca2912098c10d0a7e2822086c5570aee215c400936314020e1c263864b143101f60658021133a24ec03e802114d60d9c2a180510262284a03ec0cb00a20084509899d034e24ec00a804709f200844e8836506f601f426440cb80a2032c086940702e9043606580511e121d7c0868add077e29220bad465021b0efc50340cb80a2008450985b1225e212c0ec857a80a3014408680cb02f205dc4cd4155817e45ca065c015021a01440aa855702ea01440aa8557071a501c2bb884b225245ac065417586220a9442594070aed043602881550aae501c06ec1750aed014600a804709f2055412c875f00a205e42ab801507da264c4c189990aee043c1b2868f109a354c3f080dd1301014612c80150ebe011c1b7820b022a153c27c8155261e4d6415180510a7e271c08689ac80a3040c1c68047002a15c438c938303161ab408e81d510ba01442868d448547272446893d9135d096610581550aae0054781873f143a0e0452791b31439082e0aa820b0ebe09640bc82b7133109665998d410789082e023801509f205542ab8021041613844258857225220049b18a1b1d7626fc50c84af06ca45ac51083310732144c151420b804213bc7b98d5d07d905560aa814883b3122452641558042295c0aa8a2502f226743af855914d20de44a4415580fa008400a804709f227441058a4c8293008452b852514d5037615480dc82630dec0d384c881bb213c3d1884b22520c3c24581cb023a0554102401583b2052406e80150262155c12c93630ffe1fd44a489de84b305244eb4131829204c210cc64b1705032e52580cb149105d642b880126c60eb20a4c0dd02f2052406e80150aae08644a48a1b02ea290a10cc84b10ae44a44008d5126c628620ecc17901b9075e0878a56829303740bc807d0042037400a8a57144a0df40d391b681bb03740a4898482ef14944c94149829203741f684e682eb194c6ba414981ba00844ce40dd8292037410c894313b9052606e8131804227a206ec0dd0f120084226838b14850376010838900fa50849c280cd1499032e2a18557065901f601084dc80ab3b3426b4021801204c406580dd00aa138c0bb8149057a008403e83b111ae215c0ba8b3080fb075c0ec40218042032c09880dd09c605dc15e825901c23e7403e42bd81ba2cfc1058bc684b3138c19a89fd06fe4c544dd41778042037409884e3019605dc07089fd06c627cc1d8885710022bd46c689a31a5e27aa0bbc0dd0262032c4fe84c1130d04c601080cb01ba04c424489f28263011c27c80dd02620a0c4dd41318ea2037458a89fa8197037402a89ec8043037400a80cb026200840bb8259152e150c169897a84b30374010801502ee09643a88a9484b303740658131004200540bb827d0aa62c520bbc13101ba032c010825902ed07660ec8bc682ef09f423d80dd178e05dc2798bbe84b304c401080dd01961d442ac847b04fa2f141f0853f177d04c606e801500aa04c40108a8f0ea22ee42a182bc82630374065801500aa00845478bb709f60d145da40dd860614942a180dd04b203842c8811d0262011c3a883a109d20d7c1838a43048602fc107855507621dd413388570c4a06e4400915912962bd419f8a09068226b2181c0dd04b203842c8811d02621d44525940714aa0ec4279810f16410966274835f04b2150c29289df1486090c1da425989e213a40238259060513c63a8813089d301540988751075b288c2928a1a860f501c18385250786271a183ca4b0416273a153c27d19fd04c615383c5075a011c098829b09d20c1c4e6820b149113a615383c5075a0d7c55f899906fe09e426443ad854e015451042a781ba04c414d8047060e0eb4274824309f6043c34782a70a2e18bc418887d019113a61af84fb234e15ec58a8331109a1f846d58283138d0eb602a83ad00aa3aea1d6c4fb0af6286c1bcc84f0f060322183c375017e18f48aa9159263e4e3432e8c8d0cf61aa42e9823e854f14fc1af89490992213419887e1054d0ade2578992851f0e7c39086e108be44aa098c055230d037678180558a36011c0bc8055017e01cc3aa80dd0eb204c4271898713f636bc4f5413180aa146c02380bf041e0db4120862502f204c42a183670e5e3e1431141318a3605e402380550eaa02fc06e93f106da0e54390820f06b60a242818a111336299ca2d930d109503761ca85fb0cae0de202ac75500a901f603e828f026101f60048b3911ae2f0202ac759001201540bc807d0aa60c1c15b857901b90ade2448bc680fb0154004807d01ba516c147c84d22660adc4dd40dd80122cf446b8bc480fb13c402ac17900aa140c244862280ab05e402a85ef157e194202ac0550ad6146c0bc8395139e266c533855909f6516c4258851109e44bc43487830b622844370828f0b020c3c55d405582f201543108a5c80ab05e403e84e90af6))) (q (ReplayFast.packedGroup 6 0xd4c6a483c702fa02b4184828d06d60e5c1d388cf1d9a1d9494d804b01aa04e2161c505095e0bec23b82a884df072c0ea828d0586328413744af82fa02b418483971c1a12bc3a3850d8e021d92257c28d061205e41a9817d015a475488f923686a70dac14683530e0a0c240be80ad0a190d4e1b58309051a0b147cf835302fa02b40bc8505072e16ac1e3864103aa46d407a88b723422e6c2d3825d119e1d9223bc477095d143614690ee88ef05f40bc831302fa14343ac8279116a44cc31584768a1b0c241468921045912be0be850288d303bc06e946e87530ea40a9814f1c250ea675581511c210e862ee902c873b149c4f6437d946228545158d6914650a8e85690b3081639d2070c63712ad024628680e102ca140c1ce837d0c5605e407082a3012211a41d4439d85520a8e28682a301c2140c1b18cc502ca096413e837d262d0a8e0bc82a3073a090c1b8850301c2059413e80bf06c605e405681a7224a193c13c83a10943179478843a18ade0e84257907a873b144c281415f861625f2070c15f0552038428685030b5e19241b181a70ac209e20afc50d01c209e48f281a681c314540af850d01c2164408e839d065a0aa410784a11b121a4c12145158a1a140c0af832d08d2351a0afc5030a1a057c15484690785057e281850d0e42057c8a282430a2717dc10c450d82f20a8a281c0ad066113fe312946689f73eac0a68f5889e7263ca238a3889e33efc73a8151217513a631d84e889df187423244e987b2490a273c31b05fd042e1b1810a81470dc405144e385920a3419144e1926a42e226ec39b0b39135699282c90b9a162a264c1251439131e85890bd088e3b7a260c54102462ada257cea70e9d11e695b8079271510ee2e8891e821730cc6384015802a042c5c4435586aa11e2053c211016a029c21d863e86831acc1c08d4a822f126c08b42bd83124532048c091057a09f41a044a18b220e84390815f041e45048c2914f230615d2048c2770506024224ec1a70c9609e2249c49328e239aa249cc81082e1044840413d827a1274607448b82f6032a242d0a90cd2443223dc6b3090a1e4c8af43bd89ca11ea154c0c9130605ec15440c9855203240be89be81930ef44e6848b13a203244dd8add137a19844dc8779133e2bd43fb912925222712245c2a9139a0dfc3a989cf22a6271a1dec2a9077a1d5c4e843bd877a26ec064c37f055250643fd8783138e35a44e7875d019227321dec56505521d749fe8b5d011626e44de83970ef20c34146899f1a760ef2244cd6315e911ee0878d9888ef0da439784698a8e0862226c20d0fa2090a09cc39106d60a3409c82c2883f165c78543ed9f863dfc0a68e7887c338f47e081531e810f168cd85b2877f270c3158a3e876b2a0c53e862b15710d4e1a9806905810ec62918728875b02b43b7439986e20d6c5d380e501760e2a1c9ce851d2a101c747438b867e37ba1c3c56302d50de613c8789034d0666208802f03ca259c2df8b5f0c4e1e343c591ad2242066456c8469252d0b4638f888d287d002600482d0820f002408340ad801202b21b7c0090f810d960048bf086bf00249e6434580122d6a1a0c009165d0cd6004849286630024531432f801213fa196c00914190c9e0048a58862700244cb431180122a4a183c00916750c0e0048bce85a700245e842bd80122d3215bc00916d50aa600489ca8547002450f427980122992138c00911d109660048a3a848700244fc421980122942106c00914c1076600489b0834f002452341658012278a048c009170d01460048a0d02fa05ec0288a0101222622028c009142628340bd898900a2282c6a0875d141d01465048009141a05ec4c4817d14022a94509816500a2281a0b2c0090b0a2832028c05123ca26f2028c0090f12275450685670aca057438e84f9140a45ac3258545090610cc44d889f1a7a1fbc3c2811d092a014423b409182ca0e940bf837f0eae283c3a98a1122a62822010c99d288e297a009c0132752069c0ff820c8027004c0e58021033e02441024021872e072c0d393a903460cfc17f923b00261814697914d1012036c76692248027069c9d481a306da0cfc107914f1a5e072c1cb82190bca45340ba860707ca0d041898013278a00843838243114a096413884eb03b109c661b8c4f180e3134314886484b313d40ec42439482285c51f89f11ad228da10cd3a9034e067c106c175047d082e2468487146907664c693ab1465069e0758d2e8347083c9dd91588317003c006843501cd0156370805482ef0d2413641758b864a320aac7230e4a04aa0a4c54906f60832098c5c91979043619e8ec081bb361411282271d7d035e2e482010c15032e0048a2c80fb454c515405187d61352023c62b0c522d1a010c6d51a990056326821880130024028804700a200542718021175a27fa00ac051002a011e4f6817900a201f4023898680fb13cc4fa4047804201444ff83bf13e500560288015008e13e44dd802113fe47944f9405180fa014427980cb06ce150c02380150292155c521824311ae23743ba89c7143618940aa40cb89e6295203ec07d0ebe09e4028407d80fa014400a804709f2128427981a280fb0144010942080a301f42ab80cb00a2011c00a810d01ae05e44cd839306ce14b42bb8625109a055419340d780a2032c03e810d0aae) (q (ReplayFast.packedGroup 6 0x12345c742ed80023cd48799061226e43720c5c18b01d650d4581409f82220f8c0b6842f00e60fd4283871f0a76027c176430382220f8c217807302da144403e8607271a183c2f593410576353c0ce85e509261ccc6b280eb07260c0c1f2c4fd09ea294a181c42f00e60f941818e831d1a397c65a8e5287cb10bc0398665089e10548744393885e01cc1c9815321ce440c20390fc87bf3eb47e989311c910e663a980ac8707007c00c80e682230f8c08883df01e10446056839902da05ec3a98375070604541ef8111033e111431e84f924920f92222c16d0a220fa21efc16d06ea0f7a1c1c0ad02da05ec1cc837503160e0c22283e9264a186431c823e888b02b40b6817b0ea618f427c80bf249233c41f2c65f01820fb49ee866505a90e0e0b6819d0a220e0c1f4411186ea02b40bd92c307ca0e643a9823b041e084432f80e701820064278811127ba10d633382d487cb02ec222439980fa05b40568375073245543b0873b0c7205ec1f280f1086a0c941f4819f833e1116437822a88773a7c71b814f1c8d10d60b683750e7618e48aa858b22aa05b41ba873b015a1d845818323051a13521f2c39902da0dd48aa861887c71614056439982da0dd41cc83df817e18621e7c17d01590f1e1ba81ff0bea18cc6c543b99f1e3d0c0a88e3287331ccc11f81ff00450e061ce827d13c90df627b84ed149d0dee1ce82850d5d0dbe246807283af075c5ba43599cde07948234357889234c21a9d25b08760f921a2c5310936445c0134341812205fa195d47903ce01642f09258863313b42728c0886232c2c1888ec3044a3ba2188c223044e4082186c311061a3a1c20790e2862343e418c90d8861b101c2058e98860f231c11f42a385464e04738840f21550c0e7118e25080e3882180c17b0121037606e82a885130c342d382c6847b01e454d41cd898e3b6c2228edc83530f3c03940cb87523aca03ec75d015901ce0398a31019601f43ae8a2e83470474021407d819605f40d48a330916263403e8a15075e1fdc8949349145101f606581a3035228cc56e8a0304fa0a0c14289d900fa27020d4c07314621d4c0654073819601cc0d1c17d142903262ae834080fb4eac4d34073819228cc0398a03019605ec3939143131a15945ae89d900fa28bc1c083a514560df42a389ef262a0d644e0407d819228cc1c0807c8193032c3ab8a2f02f626341bf807c80e71c9c8a1848b131a01cc91f8a3280e7068c3fc913300e627bc5378a2a80e7122c4c681a9144e01cc42080c880e7122c4c6807313b20a9c51441a38352289c245898d1bd225ec0d189ef00e627620d4c37b0a9237b44719315112a09f44e0880113b237a404189ee834700744e0418f877633720b7cf2b19c647e20a4c075153501760ae855d092e4d2402e889b113a34cc41b80e881070dc43908435073e01cc107832b1a1e22b413380a7060207340c780770b22020c0be814902de288c508899b136a28fc142848302463eda0b7c07306560e7c21a87211a1e22b4107826706e2029c18081cd031e020c0be814900ee16440b7898f1352285c5028563050a35ba0b7c07306560e7c21a87211a1e22b48c5820f06e218a40148ae5035205d411e4149946a28644d58a4b0292281a041c4350e420e7c68788ad041e099c195807306e2029c18080770b22063c0e6918b034602a40d382590662076419683130a9218a41c2808308a223dc40e8289024605ba180c55107310bf62b28b7c82df44bc3f39307018a05bc169c563034d0b0e101860e856f026424286650cc64262159c4c10a822f8a004c17d001107c6533868f14a9072e2cd88e68273099c159826a80130b0c0bc8313027209e428180090d5a1d0c44d913305a506be14082a8827300243a487470d9e072c281813907220ee41dd80ad06ae37f42e485c325ce06bc83c90cb0cce42f20d7c2b703e206bc18341f18d1a07c415442b78c560ada0e5c30f039602b428680088397072c0048391275a1b7c654874701da09a410285c906910a9655a895f03ce25d20b6c54d015900261dd800880bb4da49a44009827205f4121817d015a05e400484bd12a20e5c09c833103b20c4c15282790e4244ac3a7875907720c9c297844d041a0494154868d041e01740b683e31f8d0a960be8179062602b419882a511120b4e5378218858704e412140dd81ba3b4a137c685052e050a0d7c62b06050026169818f077200220d2c1a515c62c4a0d2c62b0c522b6a0c7c397251500260be80ad027206bc008826f058600240e581d90c8a090c14e8345201e063c154400982fa02b43228139072e0b4c13380ed05fa08140d2834510121d9485e860500110bf632281d9053a0d1482742d384ba4b3a161c1af0022217413782c302fa02b4078916f09210b0e0d7801110ba09bc0be80ad027203b413182c3040a45bc23183db07be401a161c95322de118a137c17d02f20e5c1078551031205b48ac823b202e32dc45e8809018a0dbc18941af827209bc1a782930222009c45680b719460b3c0d7818920e106be0be80ad035e090c32282d305860aa2169c645068a0fb2161c46903b109be3b1817d015a05e4324839702720bfc180825d023a48cc1ad816d0e4209bc1f182fc84df0c4469e82d2827314141b5830906a60b0c2d5864102720974097826e82730b0c2d581d502f2) (ReplayFast.packedGroup 6 0x29b436090030cea1c3c8e343e5a5260f8a156c2ad02e63fe49428fe70bc61094725805b08863fdc01884191ffa01cc166844d05e60f8c8028813102e45f4421858907c90ab621284191ffa392c2218ff700e600c48dc84b108be128c801870f0576230c1e7864682e710647fe84251c96110c7fb895f1a5201e400081531e963fd404e8ebd088e119a04ec0f9008a2e04013809d055a10540b94467884a392c20c8ffd08863fdc03980792716109472584191ffa3fd40a98f4b08863fdc03980310962117c25192a72005110e2128e4b08323ff40a9878f1e951096221842b084a3fda22fc45f065d10962338001088603b40778f051d7a111c212846980c211bc21d83de884b10947fc44678962169222fc83d07a1113620c8ffd096612d42269004888710647fe84431ff20df40004443800210647fe823708863fda228c41909da3ff2227c1f90b6d11361798fa0888b0eec3b7443d805a021216bc06305ae1e7a21dd20d066910662c28713015a1dbc1dd8ff4882f00341f3441585d60ab2209c8df082642d425d90c8882712d4270441187720562207c2371ced038611b8e9c8147028c36d80e0881b23f4070440ba1ea0d5486f440986d20aa2203d29307c110165218a4922a6292a1facee51dd612d475b43f388c20fec1be831087e30dc412043ef915a24aa1f6c5ad21a502162028084866b101419a43d5880a0f521e8c40507a10f9620291f0865f101419743e3880a0fca1f0c40507e10f7e20283ee80e7105c03943c7890e01ca1dcc4fd00e50e8e20a80728103020403943a1883201ca1c9c4eb00e50e0e20880728703103c039437d881a01ca1bac40b00e50d56204807286a7101c03943458736139a02ac56b00a90d060b69280867f09dc23e433380be0e82098c5eb02610cae2d4847e862f05b43e5430d899a19fa181c5c718290bb60b6943e85cf0e5c22f42b3801a20ea005c66100164b620bdc32702f62652151cc0d16ce31648f28c40846f104c039420b8eae1d641a041ef84560e0c08941db850a0a0c13e8ad4835713d4039419fa59e23d417f833f2115056e2e48cc6828f1dcc25a84b31f7504f62f38ce882233ed43b984b7211d02ce2a58464814b23f436d867d270e10e476640a38f6e038204ac1471a5a119426b84372215023626584cf08b1021e0008e7503d241d201fc0711201007e00880190129005e0568585002e007c28391550ba2305200fc0ad0afe005c07680ef02da0dd438f80a3003e0234043834506aa453c361823a803f028c056857f002e03bc03e816d06ea1c7c00f82410422084c05980a4803f01f4056817d002e007c088803f064615fc0bd816d06ea1c7c31987330166381c09e8333058a0a446d691490c1d04f6077823b0c1e02244804111802e01f4047860e807f005c00f8103015a15fc07680ef00fa00fc10880a58362183a01fd3f106ea090411d90170e660ccc4ac82e705560bac26b84d900de0d1200fc0ad0afe03bc9f8816d06ea1c7c01f8113286a007c05240a3815a1d4c0d5837d00fa02b40be817b002e1d4c0cf807f0222028c512813d143228744c5812508f504f66038d411551028e082813d15ea0a1424487fd20ee1a1c3e48325064607bc0c680a2827b26ac4d689a9136e260428e89ae822301f4056817d02f6005c076807f02b61e843d187a722521fec441811115ea26dc48289808223044437b813d0d66232455683172431067e0568753002e03b40bd807d06ea0874046809300e64bf41a9819f09fa082c84881fb04020bb20d5c0ad02f601f40cfca5b133229245348125078104466008c0f26922aaa07dc3e11a0e053c0a88e2c813f05440f48aeb1f99005e0b6811107c6144403e809f0bd2181c07d938b00f249b400b818ba0360ee40a781531c81005e056857f01f6062c1f1809f02da044428880ad00fa17a4303938b00f2141c564926d008603c4029801707fe101430481e10ea60874334866704fa00a40cf81ff078e16a48b2843d087617cc27d8931005e43c41959058833f081411b83ec81f70f8c0b681110a2202b403e809f0bd2181c1e7860902f61d4c28383750e3e159c1fc81ab01f6067c05985a90c660f1c48f8467263d067e2a88189028203c40cf88ad12020e8c8a7868281f702b40b681110a2201f404f85e90c0e0fe4304817b0a0e0dd408a80fb0312044c0cf80f081f702b42b3816d0e3e02cc07d85a90426076a0d5c0ad02da159c088851100fa027c2f4860707f21824283871f035602cc08182930b52084c08a81db878e44520d5c0ad02da01f4288860902f60dd40c481ab01e2067c47e87331155062e1f1816d02221444056807d013e17a430383cf080a18240bd87530a0e4e2c564805300f249b40c588c902be197c00a839d03af10ec7cb81511e8d062e0f0821d027a1ba40c5819d07be0acc0ed84831801062e1ce831f1f05027e1ba816d06061cec312811107c610bc039830d015a1d84288807d0c0e17942f5860f0ea6141c04f81151a9e12041ce848d031610bc039849304fa123408a8d4f01d6075c0ff82a283af000443782a103ae21945b8418b885e01cc08a8d4f09260874078826b046e0e0427e82ec813f0dd40b6830302220f8c21780730e7602b4288807d0c0e17942f584930c1e05ec283821d033a15fc04f818b04d60f9478d82ed08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a64039910682e705cc7458e5d1f4a3a5a0b9c375045a304c82d41079cd20dd484340ad820e02b42e18603035209fc0c786290b8a170c1768a54820f180405683150b8a170c176876e815b180408380ad0889041e2e4827f0002180c0d482030b8e170c2e28107061205cc314862d031204540be41899796005c59b417d84860a841ba8e32820f041c13f86030406170c30085970626112c316817d17ee03ac777417d81e205f408a831f02060c9c09f818905510c9e2c2818a86270fac1018e9500e605fc0a681151f21063e1018e9500e6063a083c27f0b86180c083820328ae0c2687a83751d29041e30194570c02041c18f844b0c5a0b3430181f9040609fc2e481e100020cec3da9121061203ac1898375252e3972189cf31210e234c82d43099c2e0dd4772410784fe180c3008301061e05140be850b020e0d947ec42d98bc217642ef905e85a71614842428ba32e397a13fc0910b86172414594670b8e118c301817d078e286413f82a88517180c145429f8cce3a8a145c3c706de28d207bc17d01ed09fe141858501de059213cc37d046e39fc71792ef029e38fa0ecc1d9185218b45b142738a8e0f0a138c19d2249096660184f717fd093e271832484873e2c15090f88483152450b422d86ea0e8c87b421994ee44d453c420d841a3a72108cfd71fb20e04721420d870243f20b9c17321f23a641ba90e28413428421741f183e227f20ecc62b0c522d520e9c3a30742439a0e6c00123d200ec740417382e643641c08e8682e70e8c0b941a7898e0d5c0e641a1855218b41df4047808e288a0cec3610551063e2c2910282ff440c87a84011fb505e61cd8dfc82cb026c8429091074639aa0afc6d511e9046e28f8521244e134a048c09102fe03de07b832d015a0cc408d82a906020c4c0af820d024605e4444816482f30e1489782d302d50596817821882bf0c0418980f7065a048c3ac8279093a34f208dc17901ee0cb408d820d06da02b4198831315ba09e41ca815f02ca083c041824305161a34104930d0699057e07b841906260cb408d820d015a0cc438d815f04860a2c1b3868d049e1f7c444935d108a1cac0c684ff1989057e0c7831502bd063e12380f7065a076413d8873031d057e08d80f7048e0cb41b683d103b206743d6815f0c9e069a0cec2410625057e10684190f46057c03f80930821057e0ce8419268210542f5916d1f89046e07b81790626106408d88ed02ca229c0af411b81ee05e4189832d0236059410582791b1e1ec445093728237046c0afc75904f1046e07b832d06020c4c1c284190722090c1458d8f0f5a1fac16c81b91b9103de05680f70012059207bc17906620c4c1c7811b01ee0aa4204815f04860dac1468309045a110c3ac8d3b04f103de0bc83310236076418982710342096407b81a683430db40bc811b06260e3c05f93f102be090c14683091a4a08b43ac8d2104f209fc32686d91a79057e198836702be1d6410692210431057e0bc83790625046e0bc831306f20cc40af8243061e046c154836d048e05e41898759041a1a341398889269e479c12c8209017e06841a7821304220d140d38c9d03a603343278f111e5509ce8978241a3be069a104c6250c52090405f825882bf046c154838f02f20c4c187828d15e608243ac820d0d0e057c35686e1064e09cc276887f0f59057e390828d061e057c1c792dd0b56352403b81d322561544a3f420984f21d943268d3d0df61b6208dc30f02f20c4c1c483310e360d7c1c7836904ee082414f824306d60a34221912f0fa634ec08d885304f20c9c370857322550a7e1048277066218ac189838906be0a7c3ea833f034d110e31587cd111224946af872a88330cb40918312882b361c8fb43d183c209ec6ab433382c24efa152c2a512322422183c33d25690ab6183846284ab095433584b709663f52122d0e521f60dd474d41739d220d4c74c4171997e2c6204ec5e91ea5026e04d83a1046e399204dce6900e6420a02cc0171e0d00160b886f1084a392c20c8ffd02a605447a58fa11fea02747fc8005200a1bcc2c6900310364a141dd82bb0f8e3f9c4618325059a078494b400580b202747fc817108a210647fe84251c9605447d08ff5250a3f9c2f183e310361f1c17981531e961bc41dd8323000207840e28247000a400449e83331d7a026c782409d88323ff42128e4b02a23e840a98f4b01f23fd404e900509a20bcc81c409d884a392c694895f08323ff402c81531e9605447d08ff500f2027475e802b02e213dc37886f3200610741dd82bb1fee0004192844703c20f4435f808480b31094725805700b23e847f392851fe905c62128e4b02e23e8420c81511ff905c62128e4b08323ff40a98f4b1fea05cc156817082e7109472581731ff2110c7fb84191ffa12c425990050bce1c24122900314da202c436844d0dd619d491e829b0cf10ab60b98ff9250a3f9c2f184251c96016c20c8ffd08863fdc03983e3102645f45369265200505c620c8ffd084a392c0b98ff9250a3f9c2f180f900b6110c7fb803100e6257c694809d1d7a0ab42258fff0b8610540a091b902e212c478283e31026205440d917d24961e44536947b010a400c80081e10e1e175220ac1731ff24a147f385e3084a392c02d84191ffa110c7fb8073059a113417983e3200a204c40b917d1086) (q (ReplayFast.packedGroup 6 0x3a2404f8677013501060b985e9067603c402092730e2a13c2020c17325de062a00fc06f003e01b4061835500be010400040c3a15a1c54161406d9d6a101a020c20100823ad41828f8b029e3f5202fc06f007a09241aa805f03c603bc03685d70bd2071477287bf235a088200fceb5070a080c00f896e80df0df411b806d0bd21794129866721ad01b619d8eb507ad00f6061803d00da052c11b837d207e414c03785e9067603dc0c48f63029e41240718fae8313201c824414b80da41541aa905b00de17a419d80f702963d94403904a829741040a7904b1f62038e1808203003e0c841bd406d80da41540398e5c80db08dc1d08e5a807b052c0c4823700da038c49485eb067607ec5bd87c30c164bb400f93c1007a166415e846305120dbc7b58f4f1d5e065e11182a88313052c0d580e300da17ac19d81fb16f61f0c30592ed003e4f04004803d057a118c230830100fa2d2c56f8b651502042c5ab414b8bd60cec38a80ac8187030c78780c302960e8c75a828a815f170411180ae8297030c8cb9056818705cc12980c30296415c8e485eb03f61f0c80c860b25da03dc01e914d08c6062445283f308362d1c14281968297030c0b9825306a641748e485eb03f61f0c30592ed01ee00f48a68463114a0c440a540c382e6094c86e9061239217ac0fd87c30626182c97680f7007a030c8a68463114a052e0a58285168d10ee7978f3306a63cd220dceeb1dc60d4c77340cf819e288a143c0ef050d106614b88fd028110562f2833a882322dc07d440f8252048c4ca436f86de12021f6c3ed081e12cc25a8fd2881f106c7e5440d860222dc19f43d78e2a0e12057c447015d094e20383d682e705cc1298173081a3a0c1a98e8c881b05cc1c083a321a508b61cf820b04590b5e21b86c8850f08fc14341e5a08a07947364233846607a40f18e6082cb059448782d71fe1102e77d8f1f1e4e3874791802d16bd09161c4816322ad02b605682450746103a122ce71074242ba04fc09f048a3a841d190ea88030eb4a0443858802102c1be8384881742b41aa90b2880f101c1be82372101101e8438355210509de0f1905083b7076c56b827715cd100685a90bb06a642ba1ebd08921220d4c842431380020d4c80f409186260242184c30901210b4e169809087a32c3c04840b381660242096c12d01210f1e2748090878b247c04843c3a45a02421dfc7e501210eb62b38090874b1404048439f8ad202421cac75b01210e462c18090871f15fc04843898a9602421c2c2372155016602c86b086f302442f8854b128a13bc09543759ca21a021b6c46d0bb60c9a116c39f04590dae7338e5700ce178c0e443698122152c2f283dd0afa19721b3c0910a9617941e24365997602420d3cf7f034e12021afcf711eea12cc7b643578b0a02421a7c06f15350d36134814904cd0d2601d92be868b45dc1ea40b9807617041ea40a78172029a19fc7130e2a03ea19dc60f0102181a19cc715066323546bd432d86922c9a17ec36305f908ce72a81e71fe503662b680d909b608cc78a404b840a012c448432788760f8218ad325047e1734946431389362c3a184c75706fe0aa498a854714a50b5e1d082371c9e078c72d4245848a027a143c3fb055109fe92e840c84a70e841be82371cfd09161d082371d0d090e1bf8730845b34fc040860e844f053475c41cd80ce101a0a3c227055104460a381108297052c56d41a9838a063e93183e083130624205823706fa43520c4d10321ce0d4c87e417f88b60ce20bec02f03d20212083c5e315d102b685690bb00e639d204fc17d21c5020613f85c70c0602b48cb81fb0102027a056c27f0102170c85e80ad010209fc83a40ad83c2170c2e3827f010217240008225015a1ee43ee87b52242165c3018205255e18040838f370cca43dc56c9064820f338c1238287074a041c1d6905520b60d542c29060820f2b6485940ada15a094c19d409fa15a42cc1ba8e748137178416b4081813607e4101827f0b92171c2e1860303c200040e6809f031232643da91210101027e04f810704fe080c2e3885b015a3e1c74040ad813e0fac08384df04fe170c3018597031e02b40bf814d1f2102b613f81f9013e216c0c781070b92080c2e381cd0002026c2e286030c0216d40f08c99044a1eec8d780ad07ae142426281a909523b220d4cf651e8607dc7c9418f820e172413f82030002026c2e185c51d2a3a647198225054212a40568c7c813f172413f82030b8e0734000809b03f2170c2e286030c02166c2da81e1013e05f40c78e951d26326425187bb235e02b41eb418f813e05cc0399061220632643da9121182644145fb8f3511a62ba416685e12452442204fc17321ba437c7409055193208943da9121182643845fb8f2d15d217840d590e52592027a0b9c17321ba3a041c190d082e705cc039837521e505ce74583551d25041e08385c904fe00040f0809b0406171c0e686030b86062464c87b5224205ca0c4c30921bd05ce04d81f9040609fc2e3860303c202060b986010c0609fc10185c7013607e40f080810352304c0c48ce3048e07140e085e1059a063c12241a9a0aa0dd482d418f8b36304c9148189845a43820b9ce811d1639740b98ad9048e338a083c6031f4d026e2e382030c06026c13f9091210639a4083885b1f6e05347d38f6e82fb) (ReplayFast.packedGroup 6 0x4932065c1f10d4e04d44fd40b59bda28f2025c5c5218217142e190cd0cd241f2008c5c30b9d00361ab8047004a005c928804b03f202042f280ad06760f3c0b6871f0c920e64180800d075a19648b2865f0c3e004408e80cb273a132c21790a3041203c492380c504ca40ac1e2835d016a0b6c4c540d181323e6c7b38f571f1a19dc2ef85bf10c1032e1a580d1026500461cc85e5004a005c9288047015a012c0fc86590c3e0e6432f83cf002e004406a830b059e045407580430196035c0a38f4481ab0e6418083cf002e192418f82ed0576010c0618a251a7a262a008c3990cbe0c041e7801700220f1498f82bb0616010c0c592350cd202640618a2501aa120c5ea86b5147903566018aa715ba2f5a008c3cf002e0dcc18382b501d6010c06580d7028e3e540a88e34801b0e64012801724a2011c02585e5015a0cec32c91650c3a003449c938b02922bb2006c0dd02da1c7c008800d0092127c06a838f0a75037604083e8809717941e7804a815b0f3c101804ba3860bb41924047802e012c10f804680971794012833b00960e941cc83ad02da1c7c77f80ad264a10bc32c83f90c3a03d479d939d09964a0c07d40ad815a1794012833b00960c041cc8017040a037496680f081bb0e9408c80fb250e513492386ed028102b60b685e5004a0cec02583a506020e641d6801724a21c7c176831706e6470c30e82051e764b34078944d049a3e7c0a080fa80971794012833b002e49440b6804b05da0c5c1b991c30c3a024c0568357071e25341608969049a10bc0a480f0815b0d5c1769325057e05b418080fb085e0e3c1688161055d012e012801706ae0c0405686c30b9204c414e81b700961042056c01724a20d5c02383cf022a01d6a3693dd01ae19a47bd4047802e494407780dc804b01f403a8025008e0c041da404780ea49440d680250e021c4c00f820b0bfe18142f283010e161c541c8838f1302011c215808f03da03bc056810d0a6203f4108865e821b4e74095829712dd02eea1a8364815b0b1c0d340478e2a0c04389801f0c0a51ac14e8ffb02b6003c008800d0cde103407d81410b1e039c1cb815e804b082c07b80750c9200940d080470aca02b2023ca6b033a07cc6b3872e804b19240238a2308122894120802480eb082c32f871500e902d669e80b502d2059c2b1837f180902d689787f72772289203ac20f0602179403e8713003e062410681750bfe0554302870107220e3c05a80f1047e04340c1900900ea3b3c2c7890d1e76067c0a0833e816b083c389801f0c0a179405d80b501d6063c96f811510be0cfc03c91851d9a46220c7c0eb01760e3c3858701041e1c4c00f85ff0c0a179434b87f104ce0d1ca0591e3286a135c0fb418980fa05d4389801f0416181404780ef0bca08fc0c786c30312196a0c1c0f1047e0fc40a492c30305084e077808f04230fbc0d8420d8e26060c78980bb0629080622c83e883f742bc73881531eed07de8c4834f24da03ea0f9c5491481074e197883d07a907162e083450df9032e1d480cb044e38620d5c4e520fd065e1b18a66831f08fc80492de8313084c1f8416582ca18ac154416593fa043c52a414d8c96193c4f4414b80b21822084d25522ee1bf2071cb6316c22d2468f8a7e81c30b141638371043d035e1ce80c385060aa204ec357015e3a5404e80739d3a39b4039814f1c8a39e49428e610466178c03380c31c4e11bc0c78ae88187395473680eb1c3608fc0cb40af813a0d5c0a9814d00b600b403990c51fc6426c180928520d6178c0f380850f1644848f7929707c60b34963409d9d1e0d5c0a990fc80e701cc057838107060d5c881407380e602bc87a83a1013902be0398e8f1d2a0df404ec357041901ce04e8357015e3a540399102815f0f340e980e0813b02bc06192ef1fa202740a68f8881873a14057c5c7082e46a2056c19d2401027e522864f13c1005607b876707fa005448b8017008101be2078a0a80db17b41cb813880bf0c9470a8322807b2e141428aee803f00f4181801e807b007c01e92b101e101060ce8cee807b4a2401e804103560e4c5274041803e171c01e80eb0602472c1f380410456007c2e383e726320c040f9822d09b206ac1dc811d248e264c02f8c390782314202fc7150212424c25e403d81d6007c01e8e931cd6472c02086671d3d01062f28389067601bc1058465086e196201ed289003e171c01e8381008241842f5805f0c150106075803d070201043868001003e171c18081b9193e442403690bb254a491c38a841504564e9c154406d8422062c0fb91390b7e441a02fc1f9217500f6879803d041a4224036805f00df082c8fd406d882a017e33390fe80834c6400f403da11219a4879401f807a007c02f80ed1d6a10ea01ec03d00da17a403782cb008101be75a806d807a007c0b980ed1e620d54796403d803e08dc1d0806f02e64a24710401f80be3ad402f809f01ae01b400f803d04a602b480c90d303c611bc2f19027161902b6129805f013e035c036801f007a0d4c18981e3015e32c204fc06d003e17a42f282530cce43fc1a990e880db017c00f806d058642ea04dc733240501b638a90ba80bf017c04e817280bf05cc2f4833b067e4bbc0b9401f807a031400f80f1008208dc1d08279072605cc2f4833b0de206e49398e3f015a4ccc384870f02ca))) (q (ReplayFast.packedGroup 6 0xf8c258813186020512088c71500ce39a4409881b235a1f1c56c8fef048e3a5c32f83dd072a3a5418f82250b760a6c0ca4023807200ac1ab92851cba019c2f180fd026a0b34179802302de0f9202dc13502c605840d88c7e80570d5c088813100fe00e438a802b1a2e344c7ec818b035a4ccc46c80010646230c0fc8fdf03323ec2015c11100fe1c5407e803900b604d4942802b007e00048f4890f010a1e343c591ad23de04d4180814509620f8c07b8587235500fe0ff87bc80574a1403f82cd05d60bcc011815123d200ac01681ff26663ac4679818f2585008e17982eb250a171c0f0890f2586013c0118965037a14d4080818f055600fc07841bd999e00441f4415182a241845af9068835b0b3403f8fb71fb2062c999800123d207a45af81511fc20bc47d8415180b6054409a418f846232e2088c07f022204c47df8135031e109c85d418f8f1e054c7bd4131823a01fc098835709e104c6098811d00fe0d5c44c4151a65e4a5a098c357026207a4000811d00fe0542098c11d00fe04c48f4835702a34ccc0c54131826a00e402d80850f1647bc0c7815102620d5c88490610e120bc40fc87bc831f12ec2ef83e2826347bc89085e3026100e61ab80391d1643cc07e815102a63f543c78f8a80730d5c8798135012610ac86890b30072416c0de81c7035a000440585c90d860ae4436829b21f2063c4b590fa831f19dc379923c807343cc09a842b21a207247c584a5007242cc04780890126421c6e1927927822dec2f58c6526520024691800104aa43d4112818e839304d48598715085643448798089012637146e183b7266600040c085c1038e077493c93c116f617ac87b90fb0012348c2ec8117255643d414d90f90c2a128c33b86f30d29071e85981350856421c82d81e3037b04d486890f301261c540e48f8b037a128c87c906f079e4aaa0dec1bd000204d486881c7210d07260de8001026a43448799087094a071e1a4822301de3b920dec1350e2a434487980930d864ccc15c8f8b21f2129458f814f0de63f5487d81b781ee4aa20d6d087026a078c00090b30d864ccc15c8f8b21f200e425281a78b7a0f520d0c6691f19067e00081fd1de1063e2e081c503a60a6c99141898bc6177c834415b8f7e204c0e483e320c212cc834414987c209249604131838e04a41f1412b962e0a14600401f8e26181400f40c98992262a043c99d019205ea03dc1e101aa004609a801106ae01ec07e83db0b8e07840438e0b0e4a10dc0a4812b0e2a04c2095c389075a04ac79d81d100ee02dc0134131829200441ab807b026a03f40f085c7010e17e409889651c161c9418080f702b603ec03e870b028a341403b82f7182e0b1c10b811905b9056e38094450e160454936943d25ba46320a4c01106ae01ec09a80fd03c2171c04385f90262259419c4131817e0522043c35702b6004403d80fd01ee0784043818912c9021e0c7801101ee0d5c03d813501fa0f6c2e381e10b6e04c4152808702b60e24684890f02da114c3b38733071e0dcc247824e831f00440f08357026a01ec89380fd0b8e16dc07b815b07b604c40438323031225940028359121e342414682a50c12179c2d0866303ca1d9c4088739049e063c8f188be831f0c040cf80f1071e3be48e2835b286a063a0cfcc9303de0d6c0c7c2eb0085062600b876682b700441ab807b026a03f42e380f703c20e7c10591270c12021c2d0815a82df3a6c74984b31d1504c60f0832525be0cc2060c0c101e1044e1cf940282230d5c07e41098226487a063c1e1266e0cc2043c01100f60424043907b1cc641cc06390748213004403d81e106ae449a043c109010e199c77b40878262199c04341099cf607a40f3901102624142063c05b087e0db2008c3010021027e48b8f25211a11a484a401183c200449f1801e8023059c0c4801103c20c0c0778463077e47b4216852b086e382c088813d06d201ec21f809f0776056c19288110ece0a6c31e821f01da031c00a8109054605bc13d803c82df427485386f32151027e0f08011085a0c0c07783bf027a10dc70581670312118c8f6811106d201ec21f80ed0826027c0b790b708d242fa088c1e10b6e10dc29b852b06060da40a2806b01da03fc26e80f7002a1d9c31e821f04360444063827720f5044669182eb0a52107a084c3ed021204420c4c1e100f60c0c1ab8011027a03bc95c83be80bf407402f418389da139418c8c5104e230e20bbd15314b90426140810882cf0c0c0b9816701da09ac5bd85eb072e05da0b9c5c328d1059e2cf8366825704f426c407b83c204d403d812a82b7082c26e8322828f0ebc89f8896825717a420e83bf08c610dc7058c1c80f703dc09a841d0bd202fc0a3838903c2056c095857d0c36185c304816700f62d3c253895482cf3ad419c415b8842107475a81e10bfe17142e1812d18c2056c487816708f24e2c936804302db19a41194167884217fc2e285c3083a04b4630815b1d6a0784198843907f202f4191815f804e01540818767037a04520adc43903c20ffc03d8d3905de02f4013805502060a4c3b38341022905261c4812b0c6a51f20a3c1e1026a0e242f4841d0b9204ac21b857d0f320efa09ac357003d04660b084c2822f080c192410da7721fdc8949291146903f6217817281eb045c1e840dda086054c7af40d58b36) (q (ReplayFast.packedGroup 6 0x2401c8135031a088c01d805b007b181401e81e1031a04d472e82050bc6019c0e683e1059a204c18f91ad0536064a02dc247005600dc73493a51cba092c0978e96807700dc0788009005600e409a803b00b64e9472e890f00bd016e01b8009005600e409a81e100be00f472e403b806e03c4004802b007204d406f803b03c2016c72e805f8bc6019c0d4405b805600dc01ec1f91ce900ee0048357006e00ac73480f706022d440b7812b09b20d9424d8141004639d201bc03900560d5c004803301ee0c0402d813501260224047842b01da00dc63293c10bd60004123805f007600d401e90e31e721704030809701a61e74925917d102a0f5427283de807b00d40c08135007a3c8479682230946071414d8f290e2a0c9201ec13500c2025c069879d249645f43bb8815007a03cc1ef84b1096a050c7e6403b801204d404980ed006e17ac02f808f0056016c0448c65000203bc215803906ae00cc7708ea900760184778803d100a47bc1f083df0bbe0fd48bd8ef280bf1c2c8e1403781de03b409a842b007200ac1ab8009006600dc76b8ee11d523b4403085e304920f844098815103645f492587c701a62ba400181e3007a067c76e403781da04d42158093007200ac1ab8009006603dc02f8f211e5a3c6401b85e300ce0f84409917d007a3ce4097826b04a222045c1405f826a018402f83e107be176c2f181890962419438080d52039017e04b8135102620548be924b01a6094409780690492420c02f909680d304d482a906700bf00dc01ec4a3034d00ce09a8e93212203b40778f351dd6018404b803d0066418201ec1351d2610ac86e80ef1dd600dc0768f35012e018404780890126016c63293c10e2e091c06980ab0f3900ce2f1814880130d5c02f803320ea13c4004803d007204d407680ef00d2019485d84b520963ca476e81630bc6025c091888480d30d5c02f803320ea002401e8039026a3c047d8806108ea178c5748fdd0f8a20641f184b104aa1d1c03692a08067002401e805f007204d4034808924be41d48258f7b0bc6019c18080ed01de3ca476e8ae90492025c01987c525c62064079936b07c501a6015805f1ce9002602f802b026a00240498e748013002403b85eb007a017c1ab802b007204d49e0877d22f60c0403494451cea10ac85d90ad21863dec25984a5163901a61ab802b257204dc73a8063842604d2004c03d00be0d5c09a84f120ea024c044808f16f64f041808009015a01a4053813d0122042403140ad89e203b417040a7826a017c1ab84f10856024c83a803d00d226bc09e87010b8605cc0e58399034a26040928fda80d3136412a8ae105062bfa031c1150d5e3dea01ec06300be02b401e806903c20d5c015805b01fa13c477b92c300ee17ac995403d8056017c0568063002e078402d81350112023c22b86c301da03bc1b880b90942094405381b101ca00f4070870b24a500f602f81e1015a172409e80f706ae03e405d907504aa00f2053c017014d02e61b8826b010647ec8ac40ad80c60784015805f007204d40008e7501120c0407680ef071608fc8a6813d015a083c11d833d060e2a8c8c591710b6e1b2c097826e815b07849e083dd20ea078c4bf406380be06bc83a405f86ae04d408880930e2a018c84880f700be25ac2f385c3015a440c3b3874712b5017e09a811108560d5c03190dd212200e402f80670bc6054438a8093022e0c8c14d82cd01721d9c77f8017220a087c125800102b6078c2e0803b0fd102e609a811101261c54191806306ae0e7c089839b1bc247e42e4828680c704d40888715011e024c03180010b9206cc09e91f9002e03dc19181130ecd018e02f813502221c540498063036e044402f8063026204d4215808f007202e4841909907a612942518f6f2576425a05cc03900be019c09a81110e2a024c0f1926702c5018e01c8067026a178c09883e310361f1c38a842b06ae02e435684d9029e0f4c8418fcd03c6018a0a7c4f714b502e6098803900ce04d438a842b012602e427b816716a2053c166816303c6420c251909682cf0d5c26c8593213102e603381350bc60f8c409917d0856059c05c90e482cf019c09a85e307c6204c8be842b012625ac2da814f059a058c0f1908300760f520a7c1350e2a024c3de4131826a1c54215809306ae00e427284b5096604c412a825b1f9a25ac0f185c3069208947ed413189da13942588131026a024c179909903c62c7a02fc15102221c541ab802b00b600e4830805f029e059c000414f826a1c5404985c923f2063a02fc1350e2a024c06a808f1f62053c7b280f701da0edc424832312fe47e477f874d00be0a3c6714167826a10ac82a835720c2023c049803902ce17940c7c0ed12fd059e01d9041026a470c60e906720c6128c11281c505360a849198f6482a304d408887150126035404483570056016c93c8b7b250a0b8c22b85eb2782136412a8001183a00240b380ad022e1d9c62e872102260b9c1db8151050e053c7db8fdb044a06ea0a8cf91042a06ea088c35700563a4c01c81511c8212d4032818b266603f42e381350e2a113c72e890f02c60b3408841638bc60f92088c71500560d5c74981511c8203dc0c59333000200e425a8065026a0c8c0fc8e5d0bc604441f14151805600e409a92851cba178c03380230e2a00fc000890f0222) (ReplayFast.packedGroup 6 0x3e0068135250a006c03d8301000a051416680fd0f1e000421f8335105244840128113056e0b640b881c303fe00e40048669001d00e606e836a806f0c040a28135224e0c2c026402f800a003407e85c70602114c01780338e420e7c01d402f81fa003407b8453000a006c2e383010ece00ae38f838f0075001600d80fd026a00341ed8389004a0c041b292b90a6614d408080f70056001442e8027028203c423283ef01420bac17283dd06b6044c39c8766800b003407e8135004a0d940158499002212c400d878f000210fc19a882d0f2220a48f7805300e204fc1ef803f006600142058e67005e0f22019c0fd001a04d4015801b027e00fc0388b4508ba000421f8335105247bc258805307be1e3c4168791001205f40d08153203d00ae00680fd026a00941b28499002212c43c78001087e0cd44168791105247bc9ee80090056014c04283df005a3de2015c0fd026a00341ed878f27ba009495c836502020e2442e802708ca0fbc1ee803280371c5409a80fd001a1e3c9ee860504160c0408e80010cce0b5400d91650021003607e8135001a00da007c0af01323e347ca896d1ead00361808135007200941808047018a03f42e3811d026a0eb478980f701d6003c01592850e2a003402480fd264a171c1808001026a28d40a5803d02da3654002844903c900f601e8b1b14e24b6457e400d86ca0c0402382e505d603dc24c853300e203f42e381350bfa003419680e6805704d40128f13001e03f499283ad0602011c015811d27ba0024027805b040a008c64e405ba7ba03f42e38301009200f2027c1e9201a054c7a64049841605e201ec01b0001009601280fd0b8e04d418093251e26491c17982fb040a04f201cc8b71e2500de07880491e25009607e85c70bce0554180800107120c3407b803701e200946e6845524e64f740048039075a34048e2403981e249cc9ee830d028a0bec17c8039007a197c21a403d873e082c18d93ad203a218a01cc26b101204e201bc0fd0b8e04f407e85c7026a0c3418080010c0a00dc01e8ef500724f7201ec0fd026a179c302803707b60c0417d82f9040a00f41cf83ad244a49dc3b381870562459c4ac8890807b0be417d85c702aa0c340388119026a0f6c1c482450a761e3c76680e7086e2ac40c2916704d2190c44840398bce05540388119028a3bd41d684590cd251b201bc07102320c341c480fd0b8e179c0aa830105e64f440a2900b075a3cec22c803c80130c0407e85c7026a002401b80390bce0bcc38488ef028a402c92383ad099a05841e1853b01ee0c7c7898201007b10dc18b88b90ecd00e601b80090072011c1878009006e011c17282eb00720c2c16680fd0b8e04d42fe815503fe07840158715250a000401e800d0562091c026839f23f619643098767002e19a498f80d701a1013603881430202058407e85c7116e0f0c09a85fd273a17d432c826f0732191a006c30b03fe04d41b292b9023614d424c80eb0bea187c30b835b08ca08fc0068376808f0514805810106c900f6004803701fa00ac38a80390616044c00087670cce005c06b8e36807722dc0a183c3066500e607b800901fa1c5409a91270b8e047400083230226006c03d814b0cd20a7a01bc0090e2a0024078802524e6047401b81ff01e203f40008dcd0cd2027471a4037860203f4078804901ee000409a8323224e044c00d807b1e25009607892730e1203dc179832306020514266838f01fa00fc18f88ef0bce171c0788025006e4ce41cc917e806f03f409a82c921460d0c8e2402581fa012409a83510075002607e85c7026a00242f5807702aa00940788049060200e43b1803705f605141c784cd007747147894037801203f403b802501e2012401c876318ea0c0417a85c70bd60554000878f1c3e00cc130825d06b619a401b8e350c2e1ce411c8228807303f401280090bd600040ef8d050f1e07d470f843501fa171c0008135006e38c471c80610bbe0c9c21f8669008e4a3471a403781fa171c00081351ce639f403085df064e10fc3348047251a01ca012c00901fa0004012802303be00ac01980fd03be00ac07581f50b8e0ba44a28379006e08fc02381d8806f03f42e38001128a3a3c0398e34806710d4000402b809a02ec0c3402381fa000406d8263004500962f58d050b1e036c011c8350869006e5388b1b0cce34f2004ce73000204d40048e590bc6019c33383271cf610fc01280c68013396407e8001026a178c03381cd00be092c19382cd049219a421f800900360b54026818701b23bd200dc04702ea39e2004ce291c4e011c0ba4001805600dc73a802b006e000470b80eb1c4a39a40048039026a008c942801b1cba0784124805e804700e401580370002385c0758e2500c239a41ab8009006604d472084b507be206c3e3802303c207e40838e5c80470d5c01b80fd0056000470b80490316008c01c80090066390425a8e6901ee04aa011d43507a100061ab8037005639d4011800103fe4ccc00d818a804700ac1ab803701fa39d401d8e991cd200e4004803301ee04d401a82230b7e00f400d8e410316019425a83df102646b40cd829b0256013407a401b806e03dc011801a807b00dc07b8009005600e401e813480770d5c01b80fd0056013c00080350075013e0278e7503fe349a01dc037015203c40158e6901ee)))) (q (q (ReplayFast.packedGroup 6 0xb480483f113ce081c13e87d88057003c2a380070046005c1cc82a9033a00ac002802fa6062912011c0f70602262c5118a1d0732289411a807d1441001e007854701ee0c04003898b1446286400b839900fa0aa45128a21190e2b744eb80151401001e1d6800f0a8e143c0038019004a008c390803280330c044c880351335003e1808019005e26440078035802e0e6415491e51339003e017800f00320c044cd85f7130e00d44cc8ead0022007c4c04035805e0c044cd8135001e0eb400c800707b60f3407b86f109ee33046368767092a2624390824500a900be00783ad0032001c1bf80250e42082c1cc84050ac600bc8a98023006703bc05f845502fe0aa493682830346090a011c025073204d4003837f07b60f6410584050ac6008c5088d6f011609f41ae819d22b2279a017c135000e0dfc1ed83d9004a082c1cc84050ac6299c0cb8309011602fc0118a0e804b00945268025005e00545038123247e0bf40ce8017149500be33089dc804b158c012802f002a284c0458f51002e0672017c301029a27a454580cd04ad009609a800707b203dc32591e51a7a0aa408e8017017e02cc9c382d70ecd003e00c8301004a00bc1bf8033006a297c32591e51a7a1e24154806f001e278201ac20b073205dc52d4033804a0064017856302ba511c24b84e5024a1eac3d68837097e0fac000846b0fde35fc3348df4805f001c1e6830102f6125c00484e50ab60aa400b80bf13360f2c4818cc1130e2664804820b130a2d744ce40258602264400c802d055200940928a44805b057400b80bf0166292c5228431288e125c2af8ccc804b0064012802b24c244bc3fb91a28057001452f402586fe0e6498a800514b9006607b8a1901ee0c044c5815d000e0f342b18025225e20948ef91e113ae280400a8a1d0192125c272801910a62ca425f8833066e11cc41f4015816e04d400383d907b6008c76680eb22920052012c0f70602262c00383cd105e222401280bf0552321c4eb8019143a00ac1e08a2504160e64510902f144500ae07580f70602262c09a83d9023a048c8a48a01002b055400a401981ee0c044c5849709ca006409284ab073a1a1c1768a23019e01741058a24804b20bc07b83011316001c1e68025143a032424b84e500320f04255839d144a1a1c176820b019d009609a887b01ee0c044c5800707b20f6c0118a0102460f04512820b0732288406782de80470e2492484651d9a025437193868033125c27284ac802b0eb409a80ef08aa05fc0ea90a4801f02fc9d582ac800f0e2409a857d1e2e118c07780fd0882005418b80190c0a001c9c5926d00f2010c07b82a90186033c007400781ee0e242be813508c603bc2208015062e006430287670bea02f409685391e2e001c052832b0d0e0aa40078283075e1fdc3fc912f2266006c31591f480370c044cd8a1119fa292a007c0f71446286c510862b09ee003a00cc3890afa04d423180ef0882005418b80fd017a04b421c8c6101ee00641fc903b00f618240af8323009604ec4da40199e2e04d423180ef1972005422080fd01ee4e2c1ff926d00f20cfc021807b238650049fd834d03b5005609a846301de03f405e8f17087e03dc08a8891002a006400d938b00f20cfc19280fa803704d41fc810310b9006608a80fd01ee0c7469c833128da07ec35785b91ef638b46428f60802b04d423180ef1e2e02f4448811501d604b429c8007071215f407b85f50c0a0054052831f00e9005609a8605010217d408a844101fa03dc180938b07fe01e41028043063e035c00c8ab106360dd400a4019852a0c0412f859522ca005600a81d6801f151c1d8400d8b46004402c400989ca0a0c8488301001200144c78483132100162af800480130c0414184e5096204d400480ef001a49b408a92371f720494139907727160aec6e682ed1335003614184e5001203bc18083610962010c7b893dd028a043c0074009860213941418361096200240a288b723c63dc4087800d27ba003e1d58273130e266c406830b073201ec10c400d860212c445b91e3071213946be8d81043a04d4049806b071e31ec08083fb0a76116421b809b0355002618084e50506087409a8fb9024a04a400480431ee2024c0878c7b04e626244cd898707f60a3439987390591002627282831f7204840938ed9071210fc6be8d81043a04d40048093011e03b41c78c7b286a3c8c29d842507f6025c2298181006a1dfc169880f24a9002627282831b0212c409a907726660fec00482b32869002693684b1026a4e2c1c781ce800b04941214003800204d407e83010b8e003421f8335105244843c7801b000a0514166800f0032014c0388077168a03dc03d80bf000624548938009073e0e640718a19004607041418038804702a4123894f04ea0ba49ee849f061647140b28ce68013197c8b283970265000e0078071001a04d45a280bf01ee006c03b807b00a60c04002814501fa1e3c000843f066a20b43c888290f360094089826b004600240428003005a00ac0da825880573c6c0698efc804703dc09a809f06be060c21e8e6a801f001400d80fd001a171c180800f01e21154019802b0fd9003e00780050602050c07f82b101fa1e3c9ee8301000a0514012839700460bfa007c0050602050c07f800d0036009401782b1048e003c01b80eb1a59) (q (ReplayFast.packedGroup 5 0x3dc1ce81150c8e3e6200ac00301ee005450d402587d611bc0004015800603dc0068a21143a13b4180898b0abe03240028a230e36057400386250a8e3c3424b88890fe644bc4128a1901d205a2007c0f70ece0036002800301ee288c00386250416289400688891e1a286a006c0f700060c044c5838d225245ac50c4005800603dc5118301131600141058a2514361a444f6801f134a004450c8ead01920f02002c00301ee033a001c135002a082c001800f000e1894180802514ce266c27b837f005a08741419463000a369c3fb8a5d002244bc1d2800d20ee497484f80cb0616006a016c0030602001c312800f002a04d4105802513360dfc53384f7087e0aa405f83c700561fdc897944714ba0e9401690911db202c43cb882b066a477c1c3801b13ce047489584010b3d00b609a80070c4a003c00a800304160094180899b00561fdc897944714ba02fc1e38b2d074a0a1413e800d13ce2de4499808301be18d43238419080100ae180899b075e1d0413e89fd0106279a012c3010bee225c1398147112a0aa413e88010d4a261c0418984802b000c07b8767026a1814001800f000e18940068003001e001c3128af5050a1fdc0a3912914d64a44525400d860226d44c08897001344fc35240038732005c03e82a9000629a48f28a488007005c154828307320024003873306ae0e3c09a800f00fa10fc27b90772122427c3478003023a00348f28335105a1e4400a81e1012639ac8a4805704fe146420e808500620b4a00ac0070c6e06fa006c399000e0c044ce89ff02460144051830b001a26da001c0070e660d5c84f800f075e1fec3d187f722520e64004838f026a01f4318871f0c4a00a40ac8fb902ae01fc082807b1eb611640468499000617d494889b68013005c004819d055200bc52f4009801e005c00a871300120aa200ac017033a0e646778301133212c40ce8301010d003e1808015001e005c0208992801f0054180800f1325008e1ab838f000e189401480f706021c8c24c8ead1b4e0a4412284d70ece02fc1b888f70181005600a8a55002e0e6414c4015800e189400a802313ea1a943fb87f9225244cc8fa86a70416290c9a48a5680470c044c940158602264c1bf8363000e189452786a50fee1fe489791330e5e47d4287868718d605ac8f080c5023a282447e8a4300220a9c4d6860d13bd001e1ab80f70602001c4c98a1b0046293c0128a430732158c52a8363054e022c4ef80151411008e07b800714360c044c980050552005c007cd1f14a9001e180800f0a8e001c011802b02f6266c0048017055100ae0078547000e008c0158a5d077a00144fe82a9017e) (ReplayFast.packedGroup 4 0x14c424d81d500c6009c021804501e1002e00280030fee44bca2387fd0f921fe43e7912900120c0452e84f30042296c47080170aca003456e926119664d449b89373033a0aa40618a0b023a047c06286ad0c922784316931d072e1da413689af0372081c0f5822f0322002a004c00500120e640098a5d19de511c0ce912f0fee00aa009c00900060c0400987f70ff244bc8998ded09e5002600280090d4a00141cc8009003a00ac154400987320024002800306fe10142b187f70ff244bc410913318d6009400a8a3f0036001e5958006802b000c30880b4801300140018a55146e00246f640138d4a0012008d1cf0009003e18080011fb20514201823d0225003600285650c964d2489684330906227c01288f2800f10cc68840058602264c00282a901ee262c1398018800b0c0400b899b01ee262c1e58003131e317c44a880115ea33dc4bd89811312004c4c24003800603dc1808005000e032407b830113160e6451283c11431001e00180f7000e001400b8301131604d41d2807d073228845128add1402286413f83c107ee1b8ca144005800603dc0068a21000a288c0038625026a003c00a83a514363c3427b888f0f4600b400885cb10061a8c20084290045004609a83a50006001c07b909f0656441c0088667134a444430b85f4805b))) (q (ReplayFast.packedGroup 3 0x142b2800b06c62d74004923f06fe1524314800d262a108c01489f313ba281c1d982a88017002403e820b000629ac51f800d1495002607b800900161c9c3b3400b80120014001800b003a0aa400b8a3f14d60034008400b80121fdc3fe912910d2002c00a87ed002629a40068a48802700248948015002e004a00ac00500060ca45204013855204d41d29129225e00240028015002629345439370802b18b41418009000a0dfc09a9291070e120c08e84b91131004e1548283033a44a40048005002a004c5268add00a10056002864926e22932009c397026a0e941d6912f000a0e9c5269261196625043b4811d018a) (q (ReplayFast.packedGroup 2 0x1a007c0f700120d5c007400b86ae002c00480f7001f082c5108a1d09da03dc00180090602032450b8a190906003a005c00901ee082c5108003142e001409a83a5073228645118c9b090618a44eb80830c8a440c27b8a1a8013001400180090416002c0088a410216007c4db401180160d8c0028003021a) (ReplayFast.packedGroup 1 0x301ee002450b8001144a003450c4001800603dc0048a17000a002c4f6839914464d3c444912f1042003c50c8563090647840008a0107d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37986 : (runProg 6 (evenMask 217) (s37986,get4 s37986 0) p37986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s37986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7508 u88 88),(R u1 Z3 1)⟩,⟨(R u116 Z1031 116),(R (R Z5127 u14 14) u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1815,(R Z5726 u103 103),Z1815,Z1815⟩,⟨(R u116 Z2669 116),Z6678,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u12 Z150 12),Z3861,(R Z7643 u88 88),(R u12 Z150 12)⟩,⟨(R u56 Z1214 56),(R Z5215 u106 106),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2032,(R Z6000 u104 104),Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z6840 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4188 u14 14) u78 78),Z7789,(R u65 Z447 65)⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨Z2273,Z6238,Z2273,Z2273⟩,⟨(R u128 (R u116 Z3083 116) 128),(R Z7060 u104 104),(R u128 (R u116 Z3083 116) 128),(R u128 (R u116 Z3083 116) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5057 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5531,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u128 Z2473 128),(R Z6468 u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3331,(R Z7244 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7534,(R u65 Z30 65)⟩,⟨Z1106,(R (R Z5145 u14 14) u78 78),Z1106,Z1106⟩,⟨(R u116 Z1852 116),Z5774,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2726 113),Z6738,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7671 u88 88),(R u65 Z232 65)⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨Z2144,Z6050,Z2144,Z2144⟩,⟨Z2990,Z6866,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z516 12),Z4316,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1463 u76 76),(R Z5401 u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2314 109),Z6282,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7110 u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z922,(R (R Z5074 u14 14) u78 78),Z922,Z922⟩,⟨(R u93 Z1595 93),(R Z5565 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R Z6516 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7308 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R (R Z7570 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R (R Z5164 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,(R Z5825 u103 103),Z1930,Z1930⟩,⟨(R Z2782 u120 120),(R Z6771 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4140 u14 14) u78 78),(R (R Z7709 u28 28) u104 104),Z292⟩,⟨Z1354,(R Z5291 u103 103),Z1354,Z1354⟩,⟨Z2212,Z6106,Z2212,Z2212⟩,⟨Z3023,Z6949,Z3023,Z3023⟩⟩,⟨⟨(R Z559 u76 76),(R Z4392 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3233 u64 64),(R Z7177 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z957,(R (R Z5092 u14 14) u78 78),Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6562,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7346 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7605 u104 104),(R u1 Z101 1)⟩,⟨Z1192,(R (R Z5184 u14 14) u78 78),Z1192,Z1192⟩,⟨(R Z1972 u104 104),Z5966,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6813,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4165 u14 14) u78 78),(R Z7744 u104 104),(R u72 Z334 72)⟩,⟨(R Z1385 u28 28),Z5321,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨Z3044,(R Z6993 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4570,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5482 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6430,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3306 128),(R Z7216 u28 28),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z989,(R (R Z5109 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1759 u106 106),(R Z5672 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2590 49),(R Z6604 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,(R Z7375 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7513 u28 28),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R Z5735 u106 106),Z1820,Z1820⟩,⟨(R (R u116 Z2676 116) u120 120),Z6683,(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨(R u72 Z174 72),Z3873,(R Z7653 u88 88),(R u72 Z174 72)⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u56 Z2038 56),Z6010,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2947,Z6846,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z463 12),(R Z4224 u103 103),(R Z7801 u104 104),(R u12 Z463 12)⟩,⟨Z1440,Z5376,Z1440,Z1440⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6250 u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u116 Z3087 116),Z7085,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5061 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5541,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z6480 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z7539 u104 104),Z35⟩,⟨Z1114,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨Z1859,(R Z5794 u103 103),Z1859,Z1859⟩,⟨(R u56 Z2748 56),Z6744,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,(R (R Z4123 u14 14) u78 78),(R Z7683 u88 88),Z247⟩,⟨(R Z1333 u28 28),(R Z5261 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2156,(R Z6060 u28 28),Z2156,Z2156⟩,⟨(R Z2996 u106 106),(R Z6893 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4334,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),Z5421,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z6354 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R (R Z7120 u28 28) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z927,(R (R Z5079 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1628 u28 28) u64 64),Z5580,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6528 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7313,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨Z1154,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1154,Z1154⟩,⟨Z1940,(R Z5837 u103 103),Z1940,Z1940⟩,⟨Z2787,Z6777,Z2787,Z2787⟩⟩,⟨⟨Z316,(R (R Z4146 u14 14) u78 78),(R Z7716 u28 28),Z316⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2225,(R Z6124 u88 88),Z2225,Z2225⟩,⟨Z3028,Z6955,Z3028,Z3028⟩⟩,⟨⟨(R Z563 u76 76),Z4422,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5456 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3243 128),Z7202,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z962,(R (R Z5096 u14 14) u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5631 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6574,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3512,(R Z7351 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7610 u104 104),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R (R Z5191 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1976 u104 104),Z5980,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2856 56),(R (R Z6821 u88 88) u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4169 u14 14) u78 78),Z7750,(R u72 Z380 72)⟩,⟨Z1391,Z5330,Z1391,Z1391⟩,⟨(R u12 Z2249 12),(R Z6190 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3048,Z7004,Z3048,Z3048⟩⟩,⟨⟨(R Z746 u16 16),(R Z4593 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z5497,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z6438,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3313 128),(R (R Z7227 u28 28) u88 88),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1001,(R (R Z5114 u14 14) u78 78),Z1001,Z1001⟩,⟨(R Z1763 u106 106),(R Z5686 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6616 u104 104),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3574,(R Z7490 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7518 u28 28),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5751,Z1827,Z1827⟩,⟨(R (R u116 Z2680 116) u120 120),Z6714,(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨Z183,Z3877,(R (R Z7660 u88 88) u104 104),Z183⟩,⟨(R u93 Z1287 93),(R Z5239 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z6018,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6853,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4262,Z7827,(R (R Z506 u76 76) u78 78)⟩,⟨Z1446,Z5387,Z1446,Z1446⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3094,Z7090,Z3094,Z3094⟩⟩,⟨⟨Z895,(R (R (R Z5065 u14 14) u78 78) u103 103),Z895,Z895⟩,⟨(R u93 Z1581 93),(R Z5552 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z6496 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R Z7267 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7544 u104 104),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5155 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨Z2768,Z6755,Z2768,Z2768⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4128 u14 14) u78 78),(R Z7692 u28 28),(R (R Z271 u8 8) u14 14)⟩,⟨Z1342,Z5271,Z1342,Z1342⟩,⟨Z2189,(R Z6072 u104 104),Z2189,Z2189⟩,⟨Z3002,(R Z6909 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z531,(R Z4342 u106 106),Z531,Z531⟩,⟨(R u29 Z1473 29),Z5431,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z7137 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z931,(R (R Z5083 u14 14) u78 78),Z931,Z931⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5590 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6538 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7324 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3761,(R Z7584 u28 28),Z87⟩,⟨Z1167,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1167,Z1167⟩,⟨Z1948,(R Z5851 u106 106),Z1948,Z1948⟩,⟨Z2803,(R Z6798 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4154 u14 14) u78 78),(R Z7733 u104 104),(R Z322 u8 8)⟩,⟨Z1375,Z5306,Z1375,Z1375⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨Z3033,(R Z6963 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z574 12),Z4466,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1494 93),(R Z5465 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6406 u28 28),Z2382,Z2382⟩,⟨(R u128 Z3291 128),Z7206,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z970,(R (R Z5101 u14 14) u78 78),Z970,Z970⟩,⟨Z1734,Z5646,Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7357,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3852,(R (R Z7633 u28 28) u88 88),(R u65 Z125 65)⟩,⟨Z1200,(R Z5200 u103 103),Z1200,Z1200⟩,⟨Z1987,(R Z5988 u28 28),Z1987,Z1987⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z6829 u28 28),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4178 u14 14) u78 78),Z7764,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1395,Z5335,Z1395,Z1395⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3052,(R Z7013 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),(R Z4630 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z5513 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6454 u88 88),Z2435,Z2435⟩,⟨Z3317,(R Z7231 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1017,(R (R Z5118 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R u113 Z2614 113),(R Z6624 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,Z7494,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7524,(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,(R Z5762 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z218,Z3881,(R (R Z7665 u88 88) u104 104),Z218⟩,⟨Z1304,Z5247,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6036,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R Z6860 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4280,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1454,(R Z5394 u103 103),Z1454,Z1454⟩,⟨(R u45 Z2304 45),(R Z6264 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u116 Z3098 116),(R Z7099 u104 104),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z907,(R (R Z5070 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1591 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7550,(R u1 Z44 1)⟩,⟨Z1141,(R (R Z5159 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u109 Z1906 109),(R (R Z5820 u103 103) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6762,Z2778,Z2778⟩⟩,⟨⟨Z283,(R (R Z4134 u14 14) u78 78),(R Z7703 u28 28),Z283⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨Z2203,Z6086,Z2203,Z2203⟩,⟨Z3011,Z6925,Z3011,Z3011⟩⟩,⟨⟨Z555,Z4378,Z555,Z555⟩,⟨(R u29 Z1477 29),Z5437,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R Z6370 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3199 128),(R Z7149 u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z936,(R (R Z5088 u14 14) u78 78),Z936,Z936⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5606,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2528 49),Z6544,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R Z7336 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7593,(R u1 Z91 1)⟩,⟨Z1173,(R (R Z5178 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1967,Z5861,Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6807 u28 28),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7738,(R u72 Z328 72)⟩,⟨(R Z1381 u28 28),Z5317,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2239,Z6142,Z2239,Z2239⟩,⟨Z3038,(R Z6975 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4546,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1498 93),Z5475,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6416,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3297 128),Z7211,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z984,(R (R Z5105 u14 14) u78 78),Z984,Z984⟩,⟨Z1750,Z5657,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6596,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3542,(R Z7370 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R (R Z7638 u28 28) u88 88),(R u65 Z129 65)⟩,⟨Z1206,Z5207,Z1206,Z1206⟩,⟨Z1999,Z5993,Z1999,Z1999⟩,⟨(R u49 Z2901 49),(R Z6834 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4183 u14 14) u78 78),(R Z7773 u104 104),(R u65 Z434 65)⟩,⟨Z1405,(R Z5356 u106 106),Z1405,Z1405⟩,⟨(R u12 Z2260 12),Z6214,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),Z7039,(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4652 u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6462 u88 88) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3321,(R Z7239 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u116 Z1024 116),(R (R Z5122 u14 14) u78 78),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1800,(R Z5717 u103 103),Z1800,Z1800⟩,⟨(R u116 Z2662 116),Z6638,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3615,(R Z7503 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7509 u88 88),(R u1 Z4 1)⟩,⟨(R u116 Z1035 116),(R (R Z5128 u14 14) u78 78),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1817 u103 103),(R Z5729 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2670 116),Z6680,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u12 Z161 12),Z3864,(R (R Z7644 u88 88) u104 104),(R u12 Z161 12)⟩,⟨(R u56 Z1216 56),Z5220,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2033 56),Z6001,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2939 113),Z6841,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,Z4196,(R Z7798 u104 104),Z455⟩,⟨Z1410,Z5373,Z1410,Z1410⟩,⟨Z2276,Z6242,Z2276,Z2276⟩,⟨(R u128 Z3084 128),Z7082,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5058 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5534 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6474 u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3333,(R Z7246 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7535,(R u65 Z31 65)⟩,⟨Z1107,(R (R Z5146 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1853,Z5780,Z1853,Z1853⟩,⟨Z2731,Z6739,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7678 u88 88),(R u65 Z233 65)⟩,⟨(R Z1328 u28 28),Z5253,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2150,(R Z6054 u88 88),Z2150,Z2150⟩,⟨(R Z2993 u106 106),Z6874,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z518 12),Z4318,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1464 u76 76),(R Z5402 u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2315 109),Z6286,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z923,(R (R Z5075 u14 14) u78 78),Z923,Z923⟩,⟨Z1604,(R Z5570 u106 106),Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R Z6518 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7310,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7571 u88 88),(R u65 Z65 65)⟩,⟨Z1146,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z1146,Z1146⟩,⟨Z1935,(R Z5827 u103 103),Z1935,Z1935⟩,⟨(R Z2783 u120 120),Z6772,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4142 u14 14) u78 78),(R (R Z7710 u28 28) u104 104),(R Z298 u78 78)⟩,⟨Z1355,(R Z5295 u106 106),Z1355,Z1355⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨Z3024,Z6950,Z3024,Z3024⟩⟩,⟨⟨(R Z560 u76 76),(R Z4396 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5446 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6384,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),(R Z7180 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z958,(R (R Z5093 u14 14) u78 78),Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6570 u104 104),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3503,(R Z7348 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7607 u104 104),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z5185 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z1973 u104 104),Z5974,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2843 56),(R (R Z6818 u28 28) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z340,(R (R Z4166 u14 14) u78 78),(R Z7745 u104 104),Z340⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨Z2245,Z6178,Z2245,Z2245⟩,⟨Z3045,Z6994,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4586,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5486 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),Z6432,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3309 128),Z7217,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z990,(R (R Z5110 u14 14) u78 78),Z990,Z990⟩,⟨(R Z1760 u106 106),Z5674,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2591 49),(R Z6610 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7378,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7514 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,(R Z5736 u106 106),Z1822,Z1822⟩,⟨(R (R u116 Z2677 116) u120 120),Z6684,(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z177,Z3874,(R Z7655 u88 88),Z177⟩,⟨(R u29 Z1255 29),Z5232,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨Z2958,(R Z6848 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z473 12),Z4252,(R Z7810 u104 104),(R u12 Z473 12)⟩,⟨Z1441,Z5379,Z1441,Z1441⟩,⟨(R Z2293 u76 76),(R Z6252 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u128 (R u116 Z3089 116) 128),Z7086,(R u128 (R u116 Z3089 116) 128),(R u128 (R u116 Z3089 116) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5062 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5543 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),(R Z6482 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3351,(R Z7257 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R Z7541 u104 104),(R u1 Z36 1)⟩,⟨Z1116,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨(R u116 Z1860 116),(R Z5795 u103 103),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2749 56),(R Z6752 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4124 u14 14) u78 78),(R Z7688 u28 28),(R (R Z268 u8 8) u14 14)⟩,⟨Z1335,Z5262,Z1335,Z1335⟩,⟨Z2157,Z6062,Z2157,Z2157⟩,⟨(R Z2998 u106 106),Z6901,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z524,Z4336,Z524,Z524⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z6356 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R Z7124 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z928,(R (R (R Z5080 u14 14) u78 78) u103 103),Z928,Z928⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5585,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z6533,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7316,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R (R Z7580 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1155,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1155,Z1155⟩,⟨Z1943,(R Z5840 u106 106),Z1943,Z1943⟩,⟨(R u56 Z2795 56),(R Z6794 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z319,(R (R Z4147 u14 14) u78 78),(R Z7723 u28 28),Z319⟩,⟨Z1359,Z5300,Z1359,Z1359⟩,⟨Z2230,(R Z6126 u28 28),Z2230,Z2230⟩,⟨Z3029,Z6956,Z3029,Z3029⟩⟩,⟨⟨Z564,Z4426,Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z5457 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6394,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3245 128),(R Z7203 u88 88),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z967,(R (R Z5097 u14 14) u78 78),Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3514,Z7353,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7613,(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R (R Z5192 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1978,(R Z5982 u88 88),Z1978,Z1978⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z6822 u88 88),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4170 u14 14) u78 78),Z7751,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1392,Z5331,Z1392,Z1392⟩,⟨(R u12 Z2251 12),(R Z6192 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3049,(R Z7009 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R Z747 u16 16),Z4604,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5500,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6442,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7228 u88 88),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R (R Z1011 u28 28) u52 52),(R (R Z5115 u14 14) u78 78),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1765,(R Z5687 u106 106),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6618 u104 104),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3575,Z7491,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7519 u28 28),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,(R Z5753 u103 103),Z1829,Z1829⟩,⟨Z2681,Z6715,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z186 72),Z3878,(R (R Z7662 u88 88) u104 104),(R u72 Z186 72)⟩,⟨(R u93 Z1292 93),Z5242,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u8 8),Z6022,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2967,(R Z6856 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4266,Z7844,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1448,Z5388,Z1448,Z1448⟩,⟨(R u45 Z2299 45),(R Z6261 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u116 Z3095 116) 128),Z7091,(R u128 (R u116 Z3095 116) 128),(R u128 (R u116 Z3095 116) 128)⟩⟩,⟨⟨Z904,(R (R (R Z5066 u14 14) u78 78) u106 106),Z904,Z904⟩,⟨(R u93 Z1582 93),Z5556,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R Z6498 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3366,(R Z7270 u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7547,(R u1 Z40 1)⟩,⟨Z1128,(R (R Z5156 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1873 45),Z5809,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R Z6756 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4130 u14 14) u78 78),(R (R Z7697 u28 28) u104 104),(R (R Z273 u8 8) u14 14)⟩,⟨Z1344,Z5276,Z1344,Z1344⟩,⟨Z2197,Z6074,Z2197,Z2197⟩,⟨Z3005,Z6910,Z3005,Z3005⟩⟩,⟨⟨Z550,Z4348,Z550,Z550⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3195 128),Z7138,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z932,(R (R Z5085 u14 14) u78 78),Z932,Z932⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5593,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2521 113),(R Z6540 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R (R Z7332 u28 28) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7588,Z88⟩,⟨Z1170,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1170,Z1170⟩,⟨Z1956,(R Z5852 u106 106),Z1956,Z1956⟩,⟨Z2807,Z6799,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4156 u14 14) u78 78),Z7734,(R Z323 u8 8)⟩,⟨Z1376,Z5311,Z1376,Z1376⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3034,(R (R Z6971 u28 28) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z580 12),Z4474,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1495 93),Z5467,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6408 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3293 128),(R Z7207 u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z971,(R (R Z5102 u14 14) u78 78),Z971,Z971⟩,⟨Z1735,Z5652,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,Z7360,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R (R Z7634 u28 28) u88 88),(R u65 Z126 65)⟩,⟨Z1202,(R Z5201 u106 106),Z1202,Z1202⟩,⟨Z1990,Z5989,Z1990,Z1990⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z6830 u28 28),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4179 u14 14) u78 78),(R Z7769 u104 104),Z406⟩,⟨Z1396,Z5339,Z1396,Z1396⟩,⟨(R u12 Z2255 12),(R Z6202 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3055,(R Z7014 u104 104),Z3055,Z3055⟩⟩,⟨⟨(R u80 Z756 80),(R Z4632 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),(R Z6456 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,(R Z7235 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z1018,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1018,Z1018⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6634,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,Z7496,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7529,(R u65 Z26 65)⟩,⟨Z1091,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1091,Z1091⟩,⟨Z1846,(R Z5767 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2714 113),Z6726,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7668 u88 88),(R u65 Z221 65)⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6038,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R Z6861 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4284 u103 103),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1457,(R Z5396 u103 103),Z1457,Z1457⟩,⟨(R u45 Z2305 45),Z6274,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7100,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,(R (R Z5071 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1592 93),(R Z5560 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z6506 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,Z7284,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7559,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z5160 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5821 u103 103) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6767 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4135 u14 14) u78 78),(R (R Z7705 u28 28) u104 104),(R u72 Z285 72)⟩,⟨Z1349,Z5284,Z1349,Z1349⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨Z3015,Z6946,Z3015,Z3015⟩⟩,⟨⟨Z556,Z4382,Z556,Z556⟩,⟨(R u29 Z1483 29),Z5438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R Z6372 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z7154,Z3209,Z3209⟩⟩,⟨⟨Z941,(R (R Z5089 u14 14) u78 78),Z941,Z941⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5615,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,(R Z7341 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7597 u104 104),(R u1 Z92 1)⟩,⟨Z1186,(R (R Z5180 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R Z2835 u120 120),Z6808,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4162 u14 14) u78 78) u106 106),Z7739,(R u72 Z329 72)⟩,⟨(R Z1382 u28 28),Z5318,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨Z3041,(R Z6982 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4556,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),Z5476,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R Z6418 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3300 128),Z7212,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z985,(R (R Z5106 u14 14) u78 78),Z985,Z985⟩,⟨Z1751,Z5660,Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R Z6601 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3543,(R Z7372 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R (R Z7639 u28 28) u88 88),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),Z5209,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨(R u113 Z2921 113),(R Z6835 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4184 u14 14) u78 78),(R Z7774 u104 104),(R u65 Z440 65)⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨(R u12 Z2261 12),Z6216,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u128 Z3079 128),(R Z7041 u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4664 u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5524 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7240 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u116 Z1025 116),(R (R Z5124 u14 14) u78 78),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1812 u103 103),Z5719,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 Z2663 116),Z6640,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3616,(R (R Z7504 u88 88) u104 104),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7510 u88 88),(R u1 Z6 1)⟩,⟨(R Z1036 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,(R Z5731 u103 103),Z1818,Z1818⟩,⟨(R u116 Z2674 116),Z6681,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3866,(R Z7645 u88 88),(R Z164 u8 8)⟩,⟨(R u56 Z1219 56),Z5226,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2035,Z6002,Z2035,Z2035⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4202,(R Z7799 u104 104),Z459⟩,⟨Z1411,(R Z5374 u103 103),Z1411,Z1411⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6246 u88 88),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u128 Z3085 128),(R Z7083 u88 88),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5059 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6476 u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3335,Z7248,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7536,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5147 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u116 Z1854 116),(R Z5790 u103 103),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2734,(R Z6740 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R Z3946 u106 106),(R Z7680 u88 88),(R u65 Z239 65)⟩,⟨(R Z1329 u28 28),Z5257,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2151,(R Z6056 u88 88),Z2151,Z2151⟩,⟨Z2994,Z6876,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z519 12),Z4326,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1465 u76 76),Z5405,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7114 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z925,(R (R Z5077 u14 14) u78 78),Z925,Z925⟩,⟨Z1606,Z5574,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z6520 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3437,Z7311,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7573 u88 88),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5166 u14 14) u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z5831 u103 103),Z1936,Z1936⟩,⟨(R Z2784 u120 120),Z6774,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z300,(R (R Z4143 u14 14) u78 78),(R Z7713 u28 28),Z300⟩,⟨Z1356,(R Z5296 u106 106),Z1356,Z1356⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨Z3025,(R Z6951 u104 104),Z3025,Z3025⟩⟩,⟨⟨(R Z561 u76 76),Z4412,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),Z5452,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),Z7183,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z959,(R (R (R Z5094 u14 14) u78 78) u103 103),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5629 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6572 u104 104),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3505,(R Z7349 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R Z7608 u104 104),(R u1 Z103 1)⟩,⟨Z1194,(R (R Z5186 u14 14) u78 78),Z1194,Z1194⟩,⟨(R Z1974 u104 104),Z5976,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2844 56),(R Z6819 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z343,(R (R Z4167 u14 14) u78 78),(R Z7746 u104 104),Z343⟩,⟨Z1389,Z5328,Z1389,Z1389⟩,⟨(R u12 Z2246 12),Z6182,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3046,(R Z7001 u104 104),Z3046,Z3046⟩⟩,⟨⟨Z724,(R Z4590 u103 103),Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z5492 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6434,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R Z7219 u104 104),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z992,(R (R Z5112 u14 14) u78 78),Z992,Z992⟩,⟨Z1761,(R (R Z5680 u103 103) u106 106),Z1761,Z1761⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6612 u104 104),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3570,Z7390,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7515 u28 28),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5740,Z1823,Z1823⟩,⟨(R u116 Z2678 116),Z6690,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3875,(R Z7656 u88 88),(R u72 Z179 72)⟩,⟨(R u93 Z1281 93),Z5234,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),Z6014,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2959,Z6849,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z474 12),Z4254,(R Z7813 u104 104),(R u12 Z474 12)⟩,⟨Z1443,Z5380,Z1443,Z1443⟩,⟨(R (R Z2294 u76 76) u106 106),Z6254,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u116 Z3092 116),(R Z7087 u104 104),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z883,(R (R Z5063 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1569 29),Z5550,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),(R Z6486 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7542 u104 104),(R u1 Z37 1)⟩,⟨Z1117,(R (R Z5152 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u116 Z1864 116),(R Z5799 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u56 Z2750 56),(R Z6753 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4126 u14 14) u78 78),(R (R Z7689 u28 28) u104 104),(R (R Z269 u8 8) u14 14)⟩,⟨Z1336,Z5267,Z1336,Z1336⟩,⟨Z2158,Z6066,Z2158,Z2158⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩,⟨⟨Z525,(R Z4338 u103 103),Z525,Z525⟩,⟨(R u29 Z1471 29),(R Z5423 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z6358 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R Z7129 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z929,(R (R (R Z5081 u14 14) u78 78) u106 106),Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z5586,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7318,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7581 u28 28),(R u65 Z70 65)⟩,⟨Z1158,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1158,Z1158⟩,⟨Z1945,(R Z5841 u106 106),Z1945,Z1945⟩,⟨(R u56 Z2796 56),(R Z6795 u28 28),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z320,(R (R Z4148 u14 14) u78 78),(R Z7724 u28 28),Z320⟩,⟨Z1360,Z5302,Z1360,Z1360⟩,⟨Z2231,(R Z6128 u28 28),Z2231,Z2231⟩,⟨Z3031,Z6957,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z567 12),Z4450,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z6402 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3246 128),(R Z7204 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z968,(R (R Z5099 u14 14) u78 78),Z968,Z968⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3527,(R Z7354 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,Z7614,(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5194,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1983,(R Z5984 u88 88),Z1983,Z1983⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z6824 u88 88),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4171 u14 14) u78 78),Z7752,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1393,(R Z5332 u103 103),Z1393,Z1393⟩,⟨(R u12 Z2252 12),Z6194,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3050,(R Z7011 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R Z748 u16 16),Z4616,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 (R Z3315 u120 120) 128),(R Z7229 u88 88),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R (R Z5116 u14 14) u78 78),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1770,(R Z5690 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z6620 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7522,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R Z5754 u106 106),Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z6719 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3879,(R (R Z7663 u88 88) u104 104),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),Z5244,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z2970,(R Z6858 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4276,Z7846,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1450,Z5389,Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R Z6262 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u116 Z3096 116) 128),Z7092,(R u128 (R u116 Z3096 116) 128),(R u128 (R u116 Z3096 116) 128)⟩⟩,⟨⟨Z905,(R (R Z5067 u14 14) u78 78),Z905,Z905⟩,⟨(R u93 Z1583 93),Z5557,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R Z6500 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z7548,(R u1 Z41 1)⟩,⟨Z1139,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨(R u45 Z1886 45),Z5815,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4131 u14 14) u78 78),(R Z7698 u28 28),(R u72 Z276 72)⟩,⟨Z1345,(R Z5277 u103 103),Z1345,Z1345⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨Z3006,Z6918,Z3006,Z3006⟩⟩,⟨⟨Z551,Z4364,Z551,Z551⟩,⟨(R u29 Z1475 29),(R Z5435 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3197 128),(R Z7145 u104 104),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z933,(R (R Z5086 u14 14) u78 78),Z933,Z933⟩,⟨(R u80 Z1644 80),(R Z5600 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6541,Z2522,Z2522⟩,⟨Z3488,(R Z7334 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7589 u104 104),(R u1 Z89 1)⟩,⟨Z1171,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1171,Z1171⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,⟨Z2828,Z6801,Z2828,Z2828⟩⟩,⟨⟨(R Z324 u8 8),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7736,(R Z324 u8 8)⟩,⟨Z1377,Z5313,Z1377,Z1377⟩,⟨Z2237,(R Z6138 u104 104),Z2237,Z2237⟩,⟨Z3035,(R Z6973 u88 88),Z3035,Z3035⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4520,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1496 93),(R Z5473 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z6410,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3294 128),Z7208,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z979,(R (R Z5103 u14 14) u78 78),Z979,Z979⟩,⟨Z1736,Z5654,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z6590,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3538,(R Z7362 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z1203,Z5203,Z1203,Z1203⟩,⟨Z1996,Z5990,Z1996,Z1996⟩,⟨Z2893,(R (R Z6831 u28 28) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4180 u14 14) u78 78),(R Z7771 u104 104),(R u1 Z408 1)⟩,⟨Z1400,Z5342,Z1400,Z1400⟩,⟨(R u12 Z2257 12),(R Z6204 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7017,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z767,(R Z4644 u103 103),Z767,Z767⟩,⟨(R u93 Z1535 93),Z5520,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),(R Z6458 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7236 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1791,(R Z5709 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z6635,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7501 u28 28) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7531 u104 104),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5142 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u116 Z1847 116),(R Z5768 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2719 113),(R Z6736 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z7669 u88 88),(R u65 Z226 65)⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2985,Z6864,Z2985,Z2985⟩⟩,⟨⟨Z512,(R Z4288 u106 106),Z512,Z512⟩,⟨(R Z1460 u76 76),(R Z5397 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2312 45),Z6278,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7103,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z920,(R (R Z5072 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1593 93),(R Z5561 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6508 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,Z7285,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R (R Z7567 u28 28) u88 88),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R (R Z5162 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5822 u103 103) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6768 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4136 u14 14) u78 78),(R (R Z7707 u28 28) u104 104),(R u72 Z286 72)⟩,⟨Z1350,(R Z5286 u103 103),Z1350,Z1350⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨Z3018,(R Z6947 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4388,Z557,Z557⟩,⟨(R u93 Z1484 93),Z5440,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6374,Z2329,Z2329⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z942,(R (R Z5090 u14 14) u78 78),Z942,Z942⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5617 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z7344 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,Z7598,(R u1 Z99 1)⟩,⟨Z1187,(R (R Z5181 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6810 u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7741 u104 104),(R u72 Z331 72)⟩,⟨(R Z1383 u28 28),(R Z5319 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨Z3042,(R (R Z6984 u28 28) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4558 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5478,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6420 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3302 128),Z7213,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z986,(R (R (R Z5107 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1754,Z5662,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z6602 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R Z7373 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3859,(R (R Z7640 u28 28) u88 88),Z139⟩,⟨(R u56 Z1210 56),Z5213,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2003,Z5996,Z2003,Z2003⟩,⟨(R u113 Z2927 113),(R Z6837 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4186 u14 14) u78 78),Z7777,(R u65 Z441 65)⟩,⟨Z1407,(R Z5365 u103 103),Z1407,Z1407⟩,⟨(R u12 Z2262 12),Z6218,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u116 Z3080 116),Z7046,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4668 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6466 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3326,(R Z7241 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z1029,(R (R Z5125 u14 14) u78 78),Z1029,Z1029⟩,⟨(R Z1813 u103 103),Z5723,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2664 116),Z6674,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3617,(R Z7505 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7512 u28 28),(R u1 Z7 1)⟩,⟨Z1042,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1042,Z1042⟩,⟨Z1819,(R Z5732 u106 106),Z1819,Z1819⟩,⟨(R (R u116 Z2675 116) u120 120),Z6682,(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3868,(R (R Z7652 u88 88) u104 104),(R u72 Z173 72)⟩,⟨(R Z1222 u8 8),(R Z5227 u103 103),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u56 Z2036 56),Z6004,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z462 12),Z4214,(R Z7800 u104 104),(R u12 Z462 12)⟩,⟨Z1412,(R Z5375 u106 106),Z1412,Z1412⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6248 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u116 Z3086 116),(R Z7084 u28 28),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5060 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6478 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7249 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,Z7537,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z5148 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u116 Z1858 116),(R Z5793 u103 103),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u56 Z2736 56),Z6743,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z244,(R (R Z4122 u14 14) u78 78),(R Z7682 u88 88),Z244⟩,⟨(R Z1330 u28 28),(R Z5260 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2152,(R Z6058 u28 28),Z2152,Z2152⟩,⟨(R Z2995 u106 106),Z6887,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z521 12),Z4328,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1468 29),Z5407,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7116 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z926,(R (R Z5078 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u28 28),Z5576,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2514 113),(R Z6524 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3439,(R Z7312 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7574 u88 88),(R u65 Z67 65)⟩,⟨Z1148,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1148,Z1148⟩,⟨Z1937,(R Z5836 u103 103),Z1937,Z1937⟩,⟨(R Z2786 u120 120),Z6775,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z314,(R (R Z4144 u14 14) u78 78),(R Z7714 u28 28),Z314⟩,⟨Z1357,(R Z5297 u106 106),Z1357,Z1357⟩,⟨Z2224,(R Z6122 u88 88),Z2224,Z2224⟩,⟨Z3026,Z6952,Z3026,Z3026⟩⟩,⟨⟨(R Z562 u76 76),Z4420,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6388,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3242 128),Z7184,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z960,(R (R (R Z5095 u14 14) u78 78) u106 106),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6573,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3506,(R Z7350 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R Z7609 u104 104),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R (R Z5190 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u56 Z2850 56),(R Z6820 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4168 u14 14) u78 78),Z7749,(R Z352 u103 103)⟩,⟨Z1390,Z5329,Z1390,Z1390⟩,⟨Z2248,(R Z6186 u88 88),Z2248,Z2248⟩,⟨Z3047,Z7002,Z3047,Z3047⟩⟩,⟨⟨(R Z745 u16 16),(R Z4592 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5496,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6436,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7222,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨Z995,(R (R Z5113 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1762 u106 106),(R Z5685 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6614 u104 104),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3572,(R Z7489 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7517 u28 28),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5742,Z1825,Z1825⟩,⟨(R (R u116 Z2679 116) u120 120),Z6696,(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3876,(R Z7658 u88 88),(R u72 Z180 72)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),Z6016,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2962,Z6851,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z475 12),Z4258,Z7825,(R u12 Z475 12)⟩,⟨Z1444,(R Z5383 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6258,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u116 Z3093 116),Z7088,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z894,(R (R Z5064 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1580 93),(R Z5551 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),(R Z6494 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R Z7265 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z7543 u104 104),(R u1 Z38 1)⟩,⟨Z1119,(R (R Z5154 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1866 u104 104),(R Z5800 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2754,Z6754,Z2754,Z2754⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4127 u14 14) u78 78),(R Z7690 u28 28),(R Z270 u8 8)⟩,⟨Z1341,(R Z5269 u103 103),Z1341,Z1341⟩,⟨Z2159,(R Z6070 u104 104),Z2159,Z2159⟩,⟨Z3000,Z6907,Z3000,Z3000⟩⟩,⟨⟨Z528,(R Z4340 u103 103),Z528,Z528⟩,⟨(R u29 Z1472 29),Z5426,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R Z6360 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z7130,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z930,(R (R Z5082 u14 14) u78 78),Z930,Z930⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5588,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,Z7322,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7583 u28 28),(R u65 Z71 65)⟩,⟨Z1160,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1160,Z1160⟩,⟨Z1946,(R Z5842 u106 106),Z1946,Z1946⟩,⟨(R u56 Z2797 56),Z6796,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4152 u14 14) u78 78),(R Z7725 u28 28),(R Z321 u8 8)⟩,⟨Z1374,Z5304,Z1374,Z1374⟩,⟨Z2233,Z6130,Z2233,Z2233⟩,⟨Z3032,(R Z6959 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z569 12),Z4458,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6404 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z7205,Z3263,Z3263⟩⟩,⟨⟨Z969,(R (R Z5100 u14 14) u78 78),Z969,Z969⟩,⟨Z1723,Z5645,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7355,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,Z7625,(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z5198,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1984,(R Z5986 u28 28),Z1984,Z1984⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6825 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4172 u14 14) u78 78),Z7761,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨Z2253,Z6198,Z2253,Z2253⟩,⟨Z3051,(R Z7012 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z750,(R Z4628 u103 103),Z750,Z750⟩,⟨(R u93 Z1530 93),Z5512,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R (R Z7230 u88 88) u104 104),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R (R Z1015 u28 28) u52 52),(R (R Z5117 u14 14) u78 78),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1787,(R Z5692 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2613 113),(R Z6622 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7493 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7523 u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R (R Z5761 u103 103) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z6723 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R (R Z7664 u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5245,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,(R Z6859 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4277,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R Z5391 u103 103),Z1452,Z1452⟩,⟨(R u45 Z2302 45),(R Z6263 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 Z3097 128),Z7093,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z906,(R (R Z5068 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1590 93),Z5558,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z7274,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7549,(R u1 Z42 1)⟩,⟨Z1140,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R (R Z5817 u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6760,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4132 u14 14) u78 78),(R Z7701 u28 28),(R u72 Z277 72)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨Z3009,(R Z6924 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z554,Z4374,Z554,Z554⟩,⟨(R u29 Z1476 29),(R Z5436 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3198 128),(R Z7148 u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z934,(R (R Z5087 u14 14) u78 78),Z934,Z934⟩,⟨(R u128 Z1645 128),Z5605,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2527 49),Z6542,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R (R Z7335 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z7590,(R u1 Z90 1)⟩,⟨Z1172,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1172,Z1172⟩,⟨Z1960,Z5856,Z1960,Z1960⟩,⟨Z2831,(R Z6806 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7737,(R Z325 u8 8)⟩,⟨Z1380,Z5316,Z1380,Z1380⟩,⟨Z2238,(R Z6140 u104 104),Z2238,Z2238⟩,⟨Z3037,(R (R Z6974 u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4526 u106 106),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),(R Z5474 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6414,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3296 128),Z7210,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z980,(R (R Z5104 u14 14) u78 78),Z980,Z980⟩,⟨Z1737,(R Z5655 u103 103),Z1737,Z1737⟩,⟨Z2575,Z6594,Z2575,Z2575⟩,⟨Z3540,Z7363,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3856,(R (R Z7636 u28 28) u88 88),(R u65 Z128 65)⟩,⟨(R u56 Z1205 56),Z5205,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1998,Z5992,Z1998,Z1998⟩,⟨(R u49 Z2895 49),(R Z6832 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4182 u14 14) u78 78),(R Z7772 u104 104),(R u1 Z421 1)⟩,⟨Z1403,Z5352,Z1403,Z1403⟩,⟨(R u12 Z2258 12),Z6208,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),Z7029,(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z776,(R Z4647 u103 103),Z776,Z776⟩,⟨(R Z1552 u78 78),Z5521,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6460 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z7238 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z1023,(R (R Z5121 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6636,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7502 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7532,(R u65 Z28 65)⟩,⟨Z1096,(R (R Z5143 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1848,(R Z5771 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z6737 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7670 u88 88),(R u65 Z227 65)⟩,⟨Z1316,(R Z5251 u106 106),Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z6048,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,Z6865,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z513 12),Z4314,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1462 u76 76),(R Z5400 u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2313 109),Z6280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7109 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z921,(R (R Z5073 u14 14) u78 78),Z921,Z921⟩,⟨(R u93 Z1594 93),(R Z5563 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R Z6514 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z7307,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7568 u88 88),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R (R Z5163 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R Z5823 u103 103),Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6769,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4138 u14 14) u78 78),(R (R Z7708 u28 28) u104 104),(R u72 Z289 72)⟩,⟨Z1353,(R Z5289 u103 103),Z1353,Z1353⟩,⟨Z2211,Z6092,Z2211,Z2211⟩,⟨Z3022,(R Z6948 u28 28),Z3022,Z3022⟩⟩,⟨⟨Z558,(R Z4390 u103 103),Z558,Z558⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6376,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),(R Z7176 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z943,(R (R Z5091 u14 14) u78 78),Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5625 u103 103) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6554,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R (R Z7345 u28 28) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7601,(R u1 Z100 1)⟩,⟨Z1190,(R (R Z5182 u14 14) u78 78),Z1190,Z1190⟩,⟨(R Z1971 u104 104),Z5962,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6811,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z7743 u104 104),(R u72 Z332 72)⟩,⟨(R Z1384 u28 28),(R Z5320 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨Z3043,(R Z6987 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4560 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5479,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6422,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3303 128),(R Z7215 u88 88),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z988,(R (R (R Z5108 u14 14) u78 78) u106 106),Z988,Z988⟩,⟨Z1757,Z5666,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z6603 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,(R Z7374 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R (R Z7641 u28 28) u88 88),Z141⟩,⟨Z1212,(R Z5214 u103 103),Z1212,Z1212⟩,⟨Z2031,(R Z5998 u104 104),Z2031,Z2031⟩,⟨(R u113 Z2933 113),Z6839,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4187 u14 14) u78 78),Z7778,(R u65 Z446 65)⟩,⟨Z1408,Z5367,Z1408,Z1408⟩,⟨Z2263,Z6224,Z2263,Z2263⟩,⟨Z3082,Z7054,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4732,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6467 u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3327,(R Z7243 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u116 Z1030 116),(R (R Z5126 u14 14) u78 78),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1814 u103 103),(R (R Z5725 u103 103) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2668 116),Z6676,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3618,(R Z7507 u88 88),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37986 ok37986)
