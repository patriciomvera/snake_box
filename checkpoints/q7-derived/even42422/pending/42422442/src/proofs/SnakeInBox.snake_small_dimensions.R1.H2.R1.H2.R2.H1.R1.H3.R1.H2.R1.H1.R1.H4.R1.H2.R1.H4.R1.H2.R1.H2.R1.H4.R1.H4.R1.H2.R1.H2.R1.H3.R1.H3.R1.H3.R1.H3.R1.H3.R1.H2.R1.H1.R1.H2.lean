import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939356204) (lf 8781532985775163473976) (lf 57349)) (node (lf 105015105872015) (lf 1144014369366392862) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653250196) (lf 98961281613876) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 1130533260654116912) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11476770955) (lf 136352327295040) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 136352327368768) (lf 6510338079) (lf 6510338079)) (node (lf 3358987) (lf 8559955857719852957704) (lf 3358987) (lf 3358987))) (node (node (lf 14295474325) (lf 105563585773596) (lf 14295474325) (lf 14295474325)) (node (lf 12685058205) (lf 7379481350381815316524) (lf 12685058205) (lf 12685058205)) (node (lf 16040927463) (lf 136354475016270) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 6124985643284297842702) (lf 3342661) (lf 3342661))) (node (node (lf 10773348923200854310916) (lf 1144000075715428380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 7379508373079091216430) (lf 15638012101) (lf 15638012101)) (node (lf 15638077617) (lf 698139315632504846) (lf 15638077617) (lf 15638077617)) (node (lf 10940022812) (lf 8560036930209727168534) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 1335443) (lf 864786790463569966) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 5235114014) (lf 12953460911) (lf 12953460911)) (node (lf 1549291054145634376) (lf 9371900851529957670964) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905574121656) (lf 1130517868833275972) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 94567463469188) (lf 123156241842252) (lf 94567463469188) (lf 94567463469188)) (node (lf 171528109367348) (lf 123157516910646) (lf 171528109367348) (lf 171528109367348)) (node (lf 123709958095056) (lf 9298122889031309770816) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490077) (lf 9076680864566774104072) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 8264916049926136627228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 1116991675177533484) (lf 8523341855) (lf 8523341855)) (node (lf 197919140249672) (lf 9372081019704308629600) (lf 197919140249672) (lf 197919140249672)) (node (lf 3277145) (lf 7674593210272011567118) (lf 3277145) (lf 3277145))) (node (node (lf 1035923583015338118) (lf 12214255646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625501773) (lf 7896071250339426730030) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 738675560972320788) (lf 2007157) (lf 2007157)) (node (lf 1144003926019784732) (lf 6789149506826970382372) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 10000375941) (lf 98961281540148) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 1144030862041055262) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827027) (lf 900819986133090358) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 1130538760359821392) (lf 2089087) (lf 2089087))) (node (node (lf 11678113926) (lf 136353669611587) (lf 11678113926) (lf 11678113926)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 1144024264971239496) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 7822230220953321111580) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 68726792478797) (lf 1044920334828765192) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309929) (lf 9076680867865308987406) (lf 3309929) (lf 3309929))) (node (node (lf 59926672416805) (lf 954857684640038942) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 954858784151945262) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205941) (lf 1130500273559961622) (lf 136905641205941) (lf 136905641205941)) (node (lf 5235040286) (lf 8781587017975575740452) (lf 5235040286) (lf 5235040286)))) (node (node (node (lf 1122439) (lf 136351656992822) (lf 1122439) (lf 1122439)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 1117015865104793654) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 7674476113383164837896) (lf 3187075) (lf 3187075))) (node (node (lf 1225023082331209736) (lf 1144052854756982908) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1008923970718318668) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 9076545758776975998988) (lf 3277113) (lf 3277113))) (node (node (lf 86441664369572064459407374) (lf 8265006121918684200988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503908999) (lf 1144008871808450604) (lf 15503908999) (lf 15503908999)) (node (lf 13503516619794991923246) (lf 792710508485935116) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3187075) (lf 6789194534027151147028) (lf 3187075) (lf 3187075))) (node (node (lf 1433647) (lf 864790088797028382) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9371954891426951331886) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 1130517866820010022) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 1335372) (lf 9076680881059448520742) (lf 1335372) (lf 1335372))))) (node (node (node (node (lf 286727) (lf 954857684640227372) (lf 8560226106682844512324) (lf 286727)) (node (lf 8781442908838841073806) (lf 954868679756480542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 136351522062388) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968232630) (lf 1130537658700693552) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7453250302387237781643) (lf 1144019866924638272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604047) (lf 963875879145553984) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 7674584199774221926408) (lf 3490065) (lf 3490065))) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 7895990184446622285868) (lf 16980091037) (lf 16980091037)) (node (lf 16577847527) (lf 139654620758094) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 6124994650483552600078) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565637) (lf 8265105201110486532124) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 7379517380278345973806) (lf 15638012041) (lf 15638012041)) (node (lf 130857723101360) (lf 792711602964226062) (lf 130857723101360) (lf 130857723101360)) (node (lf 819744752848519196) (lf 7231916392896497319958) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 1409359877) (lf 954858789453594670) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 16643620894) (lf 3691421747) (lf 3691421747)) (node (lf 189122443116616) (lf 9371954894725486215220) (lf 189122443116616) (lf 189122443116616)) (node (lf 2089211) (lf 1130533261996294212) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 139646433067075) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 827427) (lf 9371954901322555981888) (lf 827427) (lf 827427)) (node (lf 3440927) (lf 8781695088973470040072) (lf 3440927) (lf 3440927))) (node (node (lf 1237129) (lf 6715398554930970476572) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 819749695416352812) (lf 12819292335) (lf 12819292335)) (node (lf 15638241481) (lf 698136016694919176) (lf 15638241481) (lf 15638241481)) (node (lf 3391835) (lf 9076545759876487626766) (lf 3391835) (lf 3391835))) (node (node (lf 3154485291) (lf 639006) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 9371810776238875213870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13724904574675183108148) (lf 1130504671472320532) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 95668450738206) (lf 8781397866791225835556) (lf 95668450738206) (lf 95668450738206)))) (node (node (node (lf 13221666949) (lf 136351522775092) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 136354475016222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 963870381587398710) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 1130537662458789992) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5435940877) (lf 136353803845699) (lf 5435940877) (lf 5435940877)) (node (lf 2056381) (lf 639052) (lf 2056381) (lf 2056381)) (node (lf 1089999768121016482) (lf 9371954905720602493000) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3457325) (lf 8781316788803793485836) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606868) (lf 9371756723147742019612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 8265042159511796252716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13429720636300764741676) (lf 1071941932593037320) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3309933) (lf 7231799298206673846292) (lf 3309933) (lf 3309933))) (node (node (lf 90673421238059478307651596) (lf 1135001672419213342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223439) (lf 1135002771931119662) (lf 6510223439) (lf 6510223439)) (node (lf 139104664330421) (lf 1062934734277804054) (lf 139104664330421) (lf 139104664330421)) (node (lf 123151745310750) (lf 7231916401692590342182) (lf 123151745310750) (lf 123151745310750)))) (node (node (node (lf 11208417415) (lf 900825483422752832) (lf 11208417415) (lf 11208417415)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 1144050657008795702) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 9076428662987640897544) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 810733698323562524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 123159664394326) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 1135030259721961548) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 8560081960708442816524) (lf 3473723) (lf 3473723))) (node (node (lf 1843393) (lf 7822320292945868685340) (lf 1843393) (lf 1843393)) (node (lf 126458200129670) (lf 9298113870836938735660) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040911023) (lf 1130511268005314572) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 8560117993903508357140) (lf 3416479) (lf 3416479))) (node (node (lf 61026049810471) (lf 954862082686615582) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433429) (lf 8264961099116549947444) (lf 7852433429) (lf 7852433429)) (node (lf 136905775538359) (lf 1071947981182058534) (lf 136905775538359) (lf 136905775538359)) (node (lf 15033720928) (lf 9002947947960004640806) (lf 15033720928) (lf 15033720928))))) (node (node (node (node (lf 1138821) (lf 1135001675037114412) (lf 9076843033735778336848) (lf 1138821)) (node (lf 1450033) (lf 1135012667535654942) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 963869282075787316) (lf 16577716439) (lf 16577716439)) (node (lf 136905775554793) (lf 936849887965347896) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3020136461) (lf 963880277192015939) (lf 3020136461) (lf 3020136461)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603743) (lf 1144019866924728384) (lf 17114603743) (lf 17114603743)) (node (lf 3211543) (lf 7674638242969750470664) (lf 3211543) (lf 3211543))) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 9371729710346070769708) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 1135043459767304276) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 8559964868217642598414) (lf 3457359) (lf 3457359))) (node (node (lf 1026919682161262724) (lf 9298167905236374257692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249731208) (lf 7896026214343152943150) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986913395) (lf 936833944174329870) (lf 7986913395) (lf 7986913395)) (node (lf 89620667269148) (lf 8781442895090918227990) (lf 89620667269148) (lf 89620667269148)))) (node (node (node (lf 4630618117) (lf 1135002774548742190) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 117653516173342) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 864791189114060854) (lf 1007711) (lf 1007711)) (node (lf 8389566573) (lf 1130538759554515012) (lf 8389566573) (lf 8389566573))) (node (node (lf 3154370575) (lf 117653516173379) (lf 3154370575) (lf 3154370575)) (node (lf 16711622837) (lf 117660629778496) (lf 16711622837) (lf 16711622837)) (node (lf 942147) (lf 954873077803089992) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 6124958620587021942796) (lf 3178789) (lf 3178789))) (node (node (lf 1515669) (lf 783712102304301084) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 747682759421771784) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8560081961807954444302) (lf 3514795) (lf 3514795))) (node (node (lf 11745452171) (lf 2031646) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806795) (lf 8265042160611307880494) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905641320629) (lf 1130517865612050452) (lf 136905641320629) (lf 136905641320629)) (node (lf 100066497314846) (lf 8560081973902582349860) (lf 100066497314846) (lf 100066497314846)))) (node (node (node (lf 1006706695) (lf 864791188510081078) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 139654620758046) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 1144014369366573110) (lf 1663131) (lf 1663131)) (node (lf 1148553160883421374) (lf 1130537662727225452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288440841) (lf 136354475016259) (lf 3288440841) (lf 3288440841)) (node (lf 2056383) (lf 2031692) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 123151745400908) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 7674521151578461880332) (lf 3506479) (lf 3506479))) (node (node (lf 12684861589) (lf 1116992773615435804) (lf 12684861589) (lf 12684861589)) (node (lf 117111478853765) (lf 1008900880974053420) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 698136016963354636) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 6789140490831622602772) (lf 3482023) (lf 3482023))) (node (node (lf 130304007577741) (lf 900815587817930782) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 9298113871936450363438) (lf 15101206729) (lf 15101206729)) (node (lf 9150688575524852891828) (lf 936838892849070116) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 139648916504606) (lf 7231952430489609371686) (lf 139648916504606) (lf 139648916504606)))) (node (node (node (lf 4899020807) (lf 105558351306816) (lf 4899020807) (lf 4899020807)) (node (lf 65424633159703) (lf 105564793733166) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 8265042170506912530496) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 6789041405042750504968) (lf 3482023) (lf 3482023))) (node (node (lf 10182981046450943836164) (lf 1008892084880654364) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094009373) (lf 16644833376) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 1144052852273938508) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 7674674273965792755724) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 1008892084881031196) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 9371909854331165917228) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960209) (lf 1130531059214909452) (lf 16040960209) (lf 16040960209)) (node (lf 3359103) (lf 8707908119275567382548) (lf 3359103) (lf 3359103))) (node (node (lf 97318524510375) (lf 1144013269854748702) (lf 97318524510375) (lf 97318524510375)) (node (lf 117112149942421) (lf 864790089736650804) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440087) (lf 828759098861748272) (lf 136905775440087) (lf 136905775440087)) (node (lf 16912449603) (lf 8560118009296671146032) (lf 16912449603) (lf 16912449603))))) (node (node (node (node (lf 1204359) (lf 810743601377476654) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 954873077803057182) (lf 4362477613) (lf 4362477613)) (node (lf 6510272597) (lf 1144013269854961716) (lf 6510272597) (lf 6510272597)) (node (lf 136905708437736) (lf 1062950677531951160) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95118293049483) (lf 10939383884) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 9298113881832055013440) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 7674728314962298044424) (lf 3375389) (lf 3375389))) (node (node (lf 14429642899) (lf 774704902915325980) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 197919140266084) (lf 9371954913417183887446) (lf 197919140266084) (lf 197919140266084)) (node (lf 3424597) (lf 7231862345302922264590) (lf 3424597) (lf 3424597))) (node (node (lf 10847144907794593103878) (lf 9372080982320913285148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 7379562416274619760686) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 1130533258372415502) (lf 16577880275) (lf 16577880275)) (node (lf 954852741669879836) (lf 8560172038198548529174) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 9463472261) (lf 864790088998453300) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 139646433083422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703804) (lf 1071971070926241872) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95667109314694) (lf 139648916504654) (lf 95667109314694) (lf 95667109314694)) (node (lf 516139) (lf 139650862661696) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 963880277192065096) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7674485122781442850828) (lf 3326245) (lf 3326245))) (node (node (lf 237595) (lf 1116988375568859164) (lf 237595) (lf 237595)) (node (lf 12953559217) (lf 7822284272944942678060) (lf 12953559217) (lf 12953559217)) (node (lf 16040943787) (lf 882790748243132424) (lf 16040943787) (lf 16040943787)) (node (lf 3178857) (lf 8560117990604973473806) (lf 3178857) (lf 3178857))) (node (node (lf 1417261) (lf 810742494416699422) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1008901980485681198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 1130533258775068692) (lf 139104933028069) (lf 139104933028069)) (node (lf 109955995164702) (lf 7674728330355460833316) (lf 109955995164702) (lf 109955995164702)))) (node (node (node (lf 2617368583) (lf 954863187500105782) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 105564659515436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321741) (lf 8265096208204882935862) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 6124949611188743929864) (lf 8523620417) (lf 8523620417))) (node (node (lf 1225005487863463944) (lf 1144037459110920259) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1400987) (lf 2031694) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1008922871206674508) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 7674584201973245181964) (lf 3424565) (lf 3424565))) (node (node (lf 10551816850382935736334) (lf 864776895462899740) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276696404100) (lf 963864884029276204) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 738675560435449868) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 7231871355800711905300) (lf 3252619) (lf 3252619))) (node (node (lf 8707655931444491223180) (lf 1008901980485435422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309199059) (lf 9298122879135705120814) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260727) (lf 792724804284579878) (lf 69826975260727) (lf 69826975260727)) (node (lf 12080930868) (lf 7674728331454972461094) (lf 12080930868) (lf 12080930868)))) (node (node (node (lf 109960357789828) (lf 963875879145463872) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 116559910174766) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 105558351380544) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 8707502788712033533960) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 17047683198) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 1144030862041055310) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 9002947933666353479692) (lf 3195205) (lf 3195205))) (node (node (lf 1466531) (lf 963856087936253980) (lf 1466531) (lf 1466531)) (node (lf 7047094345) (lf 1135043457082949676) (lf 7047094345) (lf 7047094345)) (node (lf 16040730801) (lf 1130534357749841932) (lf 16040730801) (lf 16040730801)) (node (lf 3342721) (lf 7674584207470803320854) (lf 3342721) (lf 3342721))) (node (node (lf 131403519221927) (lf 963870381587218462) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 9298023803242437673012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 1130517867491098672) (lf 140204310421687) (lf 140204310421687)) (node (lf 810742501865848876) (lf 9002947953457562779696) (lf 810742501865848876) (lf 810742501865848876)))))) (node (node (node (node (node (lf 155653) (lf 94568939372588) (lf 9076680890955053170744) (lf 155653)) (node (lf 131403384938639) (lf 900825483422728222) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 954862082686812212) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1071953478740197424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 139649654702126) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054863) (lf 1135012667535753280) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 7231799291609604079624) (lf 3375377) (lf 3375377))) (node (node (lf 12147925125) (lf 109961632350236) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 783720898263105580) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 1135030259721961550) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 6493920524759159963662) (lf 3375437) (lf 3375437))) (node (node (lf 10773348927598900822020) (lf 8265096193911231774748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 8264952088618760306734) (lf 13490495625) (lf 13490495625)) (node (lf 130857723298000) (lf 738675560569667598) (lf 130857723298000) (lf 130857723298000)) (node (lf 774708756574732316) (lf 8707610882799672016918) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 729663413244969092) (lf 900815587818102830) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953460909) (lf 116553870311454) (lf 12953460909) (lf 12953460909)) (node (lf 1549291054145634376) (lf 9298122882434240004148) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 1044942876092203076) (lf 1024123) (lf 1024123))) (node (node (lf 94568470126730) (lf 123151745384515) (lf 94568470126730) (lf 94568470126730)) (node (lf 12416639157) (lf 16644489270) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 9371909865326282195008) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8560226073697495678984) (lf 3522845) (lf 3522845))) (node (node (lf 1237141) (lf 1116987276057215004) (lf 1237141) (lf 1237141)) (node (lf 12953575607) (lf 9297969755648862617644) (lf 12953575607) (lf 12953575607)) (node (lf 16712016103) (lf 1144052860461236348) (lf 16712016103) (lf 16712016103)) (node (lf 3293529) (lf 8560036925811680657422) (lf 3293529) (lf 3293529))) (node (node (lf 1035927981061849222) (lf 12885426206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329415221) (lf 1130494775867523092) (lf 68727329415221) (lf 68727329415221)) (node (lf 1144000075715338268) (lf 7231871364596804927524) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 11074117765) (lf 954862082686738484) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 1008923970718318622) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 900819986267308086) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 1062977065811017832) (lf 8523800687) (lf 8523800687))) (node (node (lf 95667109314694) (lf 1135023662652096579) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 16644636744) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 7896161336625625464904) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 6789068428839538032652) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 7896017197248293535772) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 9371810775139363586092) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 1130531058946473992) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342697) (lf 8560226076996030562318) (lf 3342697) (lf 3342697))) (node (node (lf 59926672416781) (lf 963864884028997662) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 963865983540903982) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641074869) (lf 1130511268676403222) (lf 136905641074869) (lf 136905641074869)) (node (lf 116553870237726) (lf 9002947946860493013028) (lf 116553870237726) (lf 116553870237726)))) (node (node (node (lf 10134610055) (lf 1135007172595253302) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424645268) (lf 117659287601196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 9298167919530025418806) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8559919828922833928200) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1144052852273938499) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 16644735060) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 136353803845708) (lf 15638241477) (lf 15638241477)) (node (lf 3309881) (lf 6789194529629104635916) (lf 3309881) (lf 3309881))) (node (node (lf 1581213) (lf 1116998271173656604) (lf 1581213) (lf 1581213)) (node (lf 15436792008) (lf 7896161321232462676012) (lf 15436792008) (lf 15436792008)) (node (lf 17114718443) (lf 1130500272888872972) (lf 17114718443) (lf 17114718443)) (node (lf 3219847) (lf 9002803822876323872788) (lf 3219847) (lf 3219847))) (node (node (lf 26941189316623) (lf 900818886352863262) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933445) (lf 1135043457217167406) (lf 5704933445) (lf 5704933445)) (node (lf 13798732086115580952630) (lf 1130531060959739942) (lf 13798732086115580952630) (lf 13798732086115580952630)) (node (lf 14228414548) (lf 8560226090190170095654) (lf 14228414548) (lf 14228414548))))) (node (node (node (node (lf 548871) (lf 963864884029186092) (lf 9002947964452679057476) (lf 548871)) (node (lf 8781505959783715651726) (lf 963875879145439262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856248672278) (lf 1135006070465986612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1107982275759226928) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155085) (lf 109956263641155) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 12080218164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6375989279) (lf 1008911876090347584) (lf 6375989279) (lf 6375989279)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298023808193998979228) (lf 8264925065921484406828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1958119) (lf 1144052852273938510) (lf 1958119) (lf 1958119)) (node (lf 3539277) (lf 6493929531958414721038) (lf 3539277) (lf 3539277))) (node (node (lf 810742502000967812) (lf 1117010365801742364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035269) (lf 819750794793762862) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857454665904) (lf 792718756098211854) (lf 130857454665904) (lf 130857454665904)) (node (lf 864780749122306076) (lf 7674638250666331865110) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 2483101701) (lf 954858784151855150) (lf 2483101701) (lf 2483101701)) (node (lf 3691405331) (lf 138546787221534) (lf 3691405331) (lf 3691405331)) (node (lf 761931) (lf 1135043457619820596) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 1071964473856475204) (lf 2056435) (lf 2056435))) (node (node (lf 2080497675) (lf 116559171977294) (lf 2080497675) (lf 2080497675)) (node (lf 16711622839) (lf 12885524544) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1135043458425126976) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 9076842994153359736840) (lf 3473695) (lf 3473695))) (node (node (lf 1515671) (lf 7084333436405832597532) (lf 1515671) (lf 1515671)) (node (lf 17114325175) (lf 7896026213243641315372) (lf 17114325175) (lf 17114325175)) (node (lf 16712016073) (lf 698139315229851656) (lf 16712016073) (lf 16712016073)) (node (lf 3473755) (lf 6789194530728616263694) (lf 3473755) (lf 3473755))) (node (node (lf 11745468587) (lf 14227767326) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 900815588220796974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724936101521842143284) (lf 882790749048438804) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 95662008287262) (lf 6789194542823244169252) (lf 95662008287262) (lf 95662008287262)))) (node (node (node (lf 13221798021) (lf 1135006073083625524) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 1135030259721961502) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 1008906378532192310) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 1071986464089030764) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3288457225) (lf 1135024762163740739) (lf 3288457225) (lf 3288457225)) (node (lf 1564851) (lf 14227767372) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 1135043458961997896) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 6124994649384040972300) (lf 3506477) (lf 3506477))) (node (node (lf 10478164998020038606860) (lf 7379517370382741323804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 94563235102764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484331) (lf 1130534357481406472) (lf 16980484331) (lf 16980484331)) (node (lf 3162479) (lf 8559964871516177481748) (lf 3162479) (lf 3162479))) (node (node (lf 95119232770189) (lf 1144008871808172062) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 7896161322331974303790) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 1130534358420930582) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 16644333598) (lf 7674638259462424887334) (lf 16644333598) (lf 16644333598)))) (node (node (node (lf 1237127) (lf 105564055633984) (lf 1237127) (lf 1237127)) (node (lf 65424767508519) (lf 139649520484396) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 9372080996614564446262) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 5534662808028219293704) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 85767007485980) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 16644751446) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 1144037459110920268) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 8707655913298387664908) (lf 3506491) (lf 3506491))) (node (node (lf 15033958556) (lf 85767142080540) (lf 15033958556) (lf 15033958556)) (node (lf 15436791942) (lf 9371900847131911159852) (lf 15436791942) (lf 15436791942)) (node (lf 17114718383) (lf 936833944040112140) (lf 17114718383) (lf 17114718383)) (node (lf 3473789) (lf 8707691946493453205524) (lf 3473789) (lf 3473789))) (node (node (lf 61026049777679) (lf 1008905279020367902) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 9297978767246163886132) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672231) (lf 1130534359494672422) (lf 140204444672231) (lf 140204444672231)) (node (lf 15033172035) (lf 9076734924254977064998) (lf 15033172035) (lf 15033172035))))) (node (node (node (node (lf 1204357) (lf 1135001672419401772) (lf 1204357) (lf 1204357)) (node (lf 35737416622125) (lf 1144019866924613662) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038103) (lf 1008905279020580916) (lf 14967038103) (lf 14967038103)) (node (lf 136905775554745) (lf 1130517868027969592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5167620109) (lf 1008916274136809539) (lf 5167620109) (lf 5167620109)) (node (lf 9076653869361651826838) (lf 16644472884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 7896161332227578953792) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 8560081958509419560968) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 139648446742556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 1892519) (lf 1144050659022061652) (lf 1892519) (lf 1892519)) (node (lf 3490127) (lf 8781325797102559870990) (lf 3490127) (lf 3490127))) (node (node (lf 1368103) (lf 9371954881531346681884) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8264961095818015064110) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 1044920335231418382) (lf 16577896691) (lf 16577896691)) (node (lf 85767007789084) (lf 9002803823975835500566) (lf 85767007789084) (lf 85767007789084)))) (node (node (node (lf 2483200005) (lf 1135002771931029550) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 123151745400862) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 864791189248278582) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 1130531063778312272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5301854223) (lf 123151745400899) (lf 5301854223) (lf 5301854223)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 963880277192048712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 6493893502061884063756) (lf 3195173) (lf 3195173))) (node (node (lf 12416360585) (lf 7822203199355556839452) (lf 12416360585) (lf 12416360585)) (node (lf 4362543153) (lf 7379562415175108132908) (lf 4362543153) (lf 4362543153)) (node (lf 15906726091) (lf 1130494775062216712) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 8707655914397899292686) (lf 3162467) (lf 3162467))) (node (node (lf 15772016811) (lf 16912449566) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 9298059828740921819182) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576213) (lf 1044920335634071572) (lf 139104664576213) (lf 139104664576213)) (node (lf 100060054863902) (lf 8707655926492527198244) (lf 100060054863902) (lf 100060054863902)))) (node (node (node (lf 1543577607) (lf 100066497495094) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 1144052852273938462) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 1008906378532208694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 1130537662861443182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5435924489) (lf 1135030262339436640) (lf 5435924489) (lf 5435924489)) (node (lf 1466539) (lf 16912449612) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 16643637324) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 8559964867118130970636) (lf 3522863) (lf 3522863))) (node (node (lf 14832345229) (lf 9297978754052024352796) (lf 14832345229) (lf 14832345229)) (node (lf 125358554284229) (lf 136350985191468) (lf 125358554284229) (lf 125358554284229)) (node (lf 16980484269) (lf 639588121155059724) (lf 16980484269) (lf 16980484269)) (node (lf 3195253) (lf 7674584206371291693076) (lf 3195253) (lf 3195253))) (node (node (lf 130303739076749) (lf 95662746484766) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 9371900848231422787630) (lf 15034097864) (lf 15034097864)) (node (lf 9298262528114529304756) (lf 1130517866685792292) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 139646432993310) (lf 7674674288259443916838) (lf 139646432993310) (lf 139646432993310)))) (node (node (node (lf 1188989884648439812) (lf 954868685058244672) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93696104730989123407855654) (lf 109962840309806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 1117002671636152384) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 7231763262812585050120) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645553156114) (lf 136349911072796) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8389107757) (lf 138553498501216) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 963886874261880910) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7674728317161321299980) (lf 3473729) (lf 3473729))) (node (node (lf 1351843) (lf 136349911449628) (lf 1351843) (lf 1351843)) (node (lf 7047028805) (lf 1117015864433705004) (lf 7047028805) (lf 7047028805)) (node (lf 16040960177) (lf 1062934733606715404) (lf 16040960177) (lf 16040960177)) (node (lf 3383707) (lf 9003056024455457079316) (lf 3383707) (lf 3383707))) (node (node (lf 97318524510351) (lf 900819985864507422) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007206597) (lf 7822284277342989189172) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440055) (lf 882802294390292528) (lf 136905775440055) (lf 136905775440055)) (node (lf 17046986878) (lf 7674728336952530599984) (lf 17046986878) (lf 17046986878))))) (node (node (node (node (lf 1335431) (lf 810743594935025710) (lf 1335431) (lf 1335431)) (node (lf 1369129474381430828) (lf 1008916274136809502) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167561) (lf 8265096207105371308084) (lf 5839167561) (lf 5839167561)) (node (lf 136905708437688) (lf 1130534360702631992) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293049477) (lf 5235114051) (lf 95118293049477) (lf 95118293049477)) (node (lf 1405158271937331252) (lf 109963377180726) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 794705) (lf 9371900858127027437632) (lf 794705) (lf 794705)) (node (lf 3391773) (lf 8560172030501967134728) (lf 3391773) (lf 3391773))) (node (node (lf 14429642887) (lf 774704903049543708) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 1621353597059760200) (lf 1144050659156279382) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424599) (lf 7674584203072756809742) (lf 3424599) (lf 3424599))) (node (node (lf 10847144912192639614982) (lf 11543085086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 864786791067549742) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 1071941932995690510) (lf 16577880243) (lf 16577880243)) (node (lf 963859940924637212) (lf 8560226081394077073430) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 10000343173) (lf 98966985867316) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1008922871206674462) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 1116998272918487094) (lf 1810635) (lf 1810635)) (node (lf 1139548161054572732) (lf 1130534362313244752) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 9597698182) (lf 139646433083459) (lf 9597698182) (lf 9597698182)) (node (lf 1007679) (lf 13422395464) (lf 1007679) (lf 1007679)) (node (lf 1876131) (lf 1008916274136858696) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8559928838321111941132) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 9297942725255005323292) (lf 253979) (lf 253979)) (node (lf 869299194305118384) (lf 7896071249239915102252) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772246187) (lf 1130511267736879112) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 7674728318260832927758) (lf 3211625) (lf 3211625))) (node (node (lf 26941055131685) (lf 864785690750451742) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879407095822) (lf 136351119409198) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104933028053) (lf 1130534358286712852) (lf 139104933028053) (lf 139104933028053)) (node (lf 10939367454) (lf 8781532974780047196196) (lf 10939367454) (lf 10939367454)))) (node (node (node (lf 2617434119) (lf 954863182198366262) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759972) (lf 109962706092076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 1117009268034928694) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 6493884492663606050824) (lf 8389402689) (lf 8389402689))) (node (node (lf 1225023080049508360) (lf 138555109433468) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 2056363) (lf 16912449614) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 136353669611596) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 6494001588452941152268) (lf 3424567) (lf 3424567))) (node (node (lf 10551960965571011592206) (lf 864776895597117468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125358554259588) (lf 1008900880974069804) (lf 125358554259588) (lf 125358554259588)) (node (lf 61030076637231) (lf 747682759690207244) (lf 61030076637231) (lf 61030076637231)) (node (lf 3277175) (lf 7674593213570546450452) (lf 3277175) (lf 3277175))) (node (node (lf 8707709976289488486540) (lf 136351119163422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309215443) (lf 9371909855430677545006) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 1130500274633703462) (lf 69826975031351) (lf 69826975031351)) (node (lf 12215148598) (lf 8560172046994641551398) (lf 12215148598) (lf 12215148598)))) (node (node (node (lf 1006739467) (lf 1008911876090232867) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 117659421818926) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 954868679756578880) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 8781289765007005958152) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 95667980976156) (lf 12147925139) (lf 12147925139)) (node (lf 12953559197) (lf 139654889193596) (lf 12953559197) (lf 12953559197)) (node (lf 7986864231) (lf 1008923970718318670) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 9076734909961325903884) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 1008892084881047580) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 1144050656337707052) (lf 5436416009) (lf 5436416009)) (node (lf 15906709713) (lf 1130537656284774412) (lf 15906709713) (lf 15906709713)) (node (lf 1335363) (lf 6494001593950499291158) (lf 1335363) (lf 1335363))) (node (node (lf 105015240155279) (lf 1008906378532012062) (lf 105015240155279) (lf 105015240155279)) (node (lf 990909030104334484) (lf 9371810779537410097204) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 1044931880975925296) (lf 135805995245751) (lf 135805995245751)) (node (lf 819749701120606252) (lf 7674728341350577111096) (lf 819749701120606252) (lf 819749701120606252)))))) (node (node (node (node (node (lf 286725) (lf 94563235029036) (lf 8560226100085774745656) (lf 286725)) (node (lf 7010555477762724118670) (lf 105558217064478) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151127) (lf 963869282075770932) (lf 5839151127) (lf 5839151127)) (node (lf 9372063017957968363734) (lf 1130534360165761072) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11476787339) (lf 1135012667535679552) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 100067638165556) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 1144019866924712000) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 7674521149379438624776) (lf 3408145) (lf 3408145))) (node (node (lf 14295408773) (lf 10469605404) (lf 14295408773) (lf 14295408773)) (node (lf 12684992669) (lf 783720898397323308) (lf 12684992669) (lf 12684992669)) (node (lf 1908967) (lf 1144037459110920270) (lf 1908967) (lf 1908967)) (node (lf 3391821) (lf 6789068429939049660430) (lf 3391821) (lf 3391821))) (node (node (lf 88255274414894044026257412) (lf 1117009266290098204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638077641) (lf 9371756733043346669614) (lf 15638077641) (lf 15638077641)) (node (lf 130857723297968) (lf 747682759824424974) (lf 130857723297968) (lf 130857723297968)) (node (lf 783715955829489692) (lf 8781397859094644441110) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1089541) (lf 95668451000366) (lf 1089541) (lf 1089541)) (node (lf 105564995961004) (lf 117653516156958) (lf 105564995961004) (lf 105564995961004)) (node (lf 189121772027976) (lf 1117015864970575924) (lf 189121772027976) (lf 189121772027976)) (node (lf 1040507) (lf 1130531062973005892) (lf 1040507) (lf 1040507))) (node (node (lf 774704907278172292) (lf 16643620931) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 1117015865775882304) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 9002947931467330224136) (lf 3359007) (lf 3359007))) (node (node (lf 10134659209) (lf 9297933718055750565916) (lf 10134659209) (lf 10134659209)) (node (lf 12953575599) (lf 9371756731943835041836) (lf 12953575599) (lf 12953575599)) (node (lf 15638257865) (lf 698134917183275016) (lf 15638257865) (lf 15638257865)) (node (lf 3342681) (lf 8707610878401625505806) (lf 3342681) (lf 3342681))) (node (node (lf 8486322024707295297670) (lf 13422362654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 1116998272381616174) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 792718756500865044) (lf 68727329169461) (lf 68727329169461)) (node (lf 1335326) (lf 7674593222366639472676) (lf 1335326) (lf 1335326)))) (node (node (node (lf 13221601413) (lf 963869282075697204) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 136353803845662) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 8265042165009354391606) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 1130533264412213352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1006739465) (lf 1144030862041055299) (lf 1006739465) (lf 1006739465)) (node (lf 1548459) (lf 138551887888456) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1117009269242888264) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 1116991674103791644) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 1062934733338279944) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195245) (lf 9076842997451894620174) (lf 3195245) (lf 3195245))) (node (node (lf 59926403915789) (lf 1008900880973791262) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465229) (lf 1008901980485697582) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 1130517865746268182) (lf 139104664461525) (lf 139104664461525)) (node (lf 117653516083230) (lf 9076734923155465437220) (lf 117653516083230) (lf 117653516083230)))) (node (node (node (lf 11208351879) (lf 1135007169977540662) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 9371954895824997842998) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 8707493781512778776584) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 10469228572) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 138552693194836) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 1144031961552699468) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 7231916387398939181068) (lf 3359035) (lf 3359035))) (node (node (lf 1843357) (lf 9298023790048298139676) (lf 1843357) (lf 1843357)) (node (lf 14362935430) (lf 8265096202707324796972) (lf 14362935430) (lf 14362935430)) (node (lf 16040943791) (lf 1130504670935449612) (lf 16040943791) (lf 16040943791)) (node (lf 3375485) (lf 7231952420594004721684) (lf 3375485) (lf 3375485))) (node (node (lf 61026184060967) (lf 98961147199518) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433477) (lf 1144050656471924782) (lf 7852433477) (lf 7852433477)) (node (lf 140204444672243) (lf 1062940781927301158) (lf 140204444672243) (lf 140204444672243)) (node (lf 14362001475) (lf 8707800042780114944038) (lf 14362001475) (lf 14362001475))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973979692) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 1008911876090232862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16577650899) (lf 1144013269854945332) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957162926262) (lf 1130538758212337712) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1946263563) (lf 109956397858883) (lf 1946263563) (lf 1946263563)) (node (lf 9076653869361651925158) (lf 12080234548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 136352327385152) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 6789194527430081380360) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1116988376642601004) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1117015867118059604) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 7231799294908138962958) (lf 3359055) (lf 3359055))) (node (node (lf 1026919682631049378) (lf 9371909845535072895004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 819750794927980590) (lf 114912455598217) (lf 114912455598217)) (node (lf 129757943038128) (lf 882790748645785614) (lf 129757943038128) (lf 129757943038128)) (node (lf 864776894858919964) (lf 8560081966206000955414) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 4630585349) (lf 1008901980485607470) (lf 4630585349) (lf 4630585349)) (node (lf 7717969971) (lf 139646433067038) (lf 7717969971) (lf 7717969971)) (node (lf 1007709) (lf 1144050656874577972) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427))) (node (node (lf 2080497671) (lf 116553870327875) (lf 2080497671) (lf 2080497671)) (node (lf 12953526453) (lf 12885540928) (lf 12953526453) (lf 12953526453)) (node (lf 843843) (lf 1144050657679884352) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 5460875833932270125068) (lf 3490079) (lf 3490079))) (node (node (lf 12416376969) (lf 7379481341585722294300) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129425608) (lf 1130484879457419272) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539291) (lf 7231916388498450808846) (lf 3539291) (lf 3539291))) (node (node (lf 11611234443) (lf 14362001438) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 7822320302841473335342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104933028083) (lf 1130511268542185492) (lf 139104933028083) (lf 139104933028083)) (node (lf 98966985670686) (lf 7231916400593078714404) (lf 98966985670686) (lf 98966985670686)))) (node (node (node (lf 7231862348606289805445) (lf 1144013269854871604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 1144037459110920222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 136351656280118) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 1130534364192292972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5435940873) (lf 1144031961552699459) (lf 5435940873) (lf 5435940873)) (node (lf 1564843) (lf 14362001484) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 9372081006510169096264) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 6493929530858903093260) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663780156267462668) (lf 819740899189112860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 954857684640301100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726061) (lf 1098963530357309448) (lf 15906726061) (lf 15906726061)) (node (lf 3211631) (lf 6125057704176870785044) (lf 3211631) (lf 3211631))) (node (node (lf 97318390243469) (lf 819750793317302302) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 8265096203806836424750) (lf 6510223437) (lf 6510223437)) (node (lf 9298276040563618513076) (lf 792723704772952100) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 16643547166) (lf 8560081975002093977638) (lf 16643547166) (lf 16643547166)))) (node (node (node (lf 1368199) (lf 105558217089088) (lf 1368199) (lf 1368199)) (node (lf 65424767508503) (lf 98967723868206) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 900825483691229248) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 6124958618387998687240) (lf 3350935) (lf 3350935))) (node (node (lf 46731190509587) (lf 954848888546902044) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074909) (lf 138552827412566) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 138555109113932) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 9002803818478277361676) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 954848888547278876) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983726) (lf 1130517865075179532) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506557) (lf 8560172037099036901396) (lf 3506557) (lf 3506557))) (node (node (lf 91276186993368266130636814) (lf 136351521865758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726246480931749908) (lf 7379562419573154644020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672215) (lf 1130537658029604902) (lf 140204444672215) (lf 140204444672215)) (node (lf 2031779) (lf 7231952435987167510576) (lf 2031779) (lf 2031779))))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 109956263641118) (lf 3288719405) (lf 3288719405)) (node (lf 16577650839) (lf 136351522078772) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 1044936279022436408) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5167751181) (lf 136352864206915) (lf 5167751181) (lf 5167751181)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940118) (lf 8265096213702441074752) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293463) (lf 9002803816279254106120) (lf 3293463) (lf 3293463))) (node (node (lf 10256777044238822162438) (lf 6641602571436743295004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1117015867252277334) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 9002686725987477143566) (lf 3539279) (lf 3539279))) (node (node (lf 30239724199943) (lf 1135043456009207836) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772246155) (lf 1116992774823395374) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 1130531059349127182) (lf 16443662547) (lf 16443662547)) (node (lf 89620667285532) (lf 7231952421693516349462) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 4630683653) (lf 1144009971319988270) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 16643637278) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 7822284278442500816950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527037) (lf 1062963871671484496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301985295) (lf 16643637315) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780468) (lf 16644571200) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 1135017065582264392) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 6789041407241773760524) (lf 3227941) (lf 3227941))) (node (node (lf 1515657) (lf 7895990175650529263644) (lf 1515657) (lf 1515657)) (node (lf 11806208975238779568176) (lf 864785691555921964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726059) (lf 792718755695558664) (lf 15906726059) (lf 15906726059)) (node (lf 3195235) (lf 7231952417295469838350) (lf 3195235) (lf 3195235))) (node (node (lf 15771984011) (lf 17046683678) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879407095882) (lf 9371846805035894243374) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104664576181) (lf 1130531059751780372) (lf 139104664576181) (lf 139104664576181)) (node (lf 105564055535646) (lf 7231952429390097743908) (lf 105564055535646) (lf 105564055535646)))) (node (node (node (lf 2617319431) (lf 100066497511478) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460757) (lf 95669054717996) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 136351656296502) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 5239505895649074839560) (lf 8523849825) (lf 8523849825))) (node (node (lf 5436219405) (lf 1135030259721961539) (lf 5436219405) (lf 5436219405)) (node (lf 1466523) (lf 17046683724) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 138546787237964) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 6493992581253686394892) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 9371765730346996776988) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561655931012) (lf 1135001672419475500) (lf 116561655931012) (lf 116561655931012)) (node (lf 139104127590573) (lf 698139315498287116) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309941) (lf 8560027921910960783380) (lf 3309941) (lf 3309941))) (node (node (lf 6936768500368374268044) (lf 954858784151683102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 8265105211006091182126) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 1062939682415673380) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 11544059948) (lf 8560118003799113007142) (lf 11544059948) (lf 11544059948)))) (node (node (node (lf 13490004103) (lf 954868679756505152) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855638) (lf 11677564974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 9298059838636526469184) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 7674485120582419595272) (lf 3547567) (lf 3547567))) (node (node (lf 10182981059645083369476) (lf 1134992876326076444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 139653010145376) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 136353669611598) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 8560172032700990390284) (lf 3506497) (lf 3506497))) (node (node (lf 1368227) (lf 1134992876326453276) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 9298167914032467279916) (lf 4899512329) (lf 4899512329)) (node (lf 16040927441) (lf 1130533258238197772) (lf 16040927441) (lf 16040927441)) (node (lf 3473791) (lf 6493992586751244533782) (lf 3473791) (lf 3473791))) (node (node (lf 105015240155303) (lf 100060793061406) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510330671253) (lf 8265006135112823734324) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775308983) (lf 1130511270421233712) (lf 136905775308983) (lf 136905775308983)) (node (lf 17046683715) (lf 8560172052492199690288) (lf 17046683715) (lf 17046683715))))) (node (node (node (node (lf 1204363) (lf 819750800632234030) (lf 1204363) (lf 1204363)) (node (lf 106114751783085) (lf 1135017065582231582) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272585) (lf 1117009267900710964) (lf 6510272585) (lf 6510272585)) (node (lf 1121531563521933496) (lf 1130537659237564472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 774704907278172292) (lf 116559171977292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 171527639580724) (lf 12214452278) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101321425) (lf 8265105220901695832128) (lf 15101321425) (lf 15101321425)) (node (lf 3440925) (lf 8781532959386884407304) (lf 3440925) (lf 3440925))) (node (node (lf 14429905047) (lf 7822194192156302082076) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1621353597059760200) (lf 1135043460572610656) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178841) (lf 6494001589552452780046) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952352403462) (lf 11677319198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 864786791201767470) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 1130534357884059662) (lf 16309182643) (lf 16309182643)) (node (lf 1008892084880957468) (lf 8707908120375079010326) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 11074084997) (lf 98961147322420) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 136353669611550) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056413) (lf 9298023804341949300790) (lf 2056413) (lf 2056413)) (node (lf 1139548160517701820) (lf 1130537660848177232) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95667109314694) (lf 963886874261880899) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 13422411848) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 136352864256072) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 8707502790911056789516) (lf 3211559) (lf 3211559))) (node (node (lf 221195) (lf 9371729701549977747484) (lf 221195) (lf 221195)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 936833943771676680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3228009) (lf 8560172033800502018062) (lf 3228009) (lf 3228009))) (node (node (lf 59926672416811) (lf 900814488306286622) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339945998) (lf 1135002771931103278) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028021) (lf 1130537656821645332) (lf 139104933028021) (lf 139104933028021)) (node (lf 5100822558) (lf 8560226089090658467876) (lf 5100822558) (lf 5100822558)))) (node (node (node (lf 9597689991) (lf 963870381587324982) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 11543347244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 1117010367546572854) (lf 6510321693) (lf 6510321693)) (node (lf 211114689265728) (lf 6789032397843495747592) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 1225023082331226124) (lf 138555109113923) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 2056347) (lf 17046683726) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 1135023662652096588) (lf 6778560549) (lf 6778560549)) (node (lf 3178809) (lf 7231871351402665394188) (lf 3178809) (lf 3178809))) (node (node (lf 10551960982613777399830) (lf 7822284264148849655836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503909065) (lf 136350985207852) (lf 15503909065) (lf 15503909065)) (node (lf 69826438094895) (lf 1130494775330652172) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342711) (lf 8560036929110215540756) (lf 3342711) (lf 3342711))) (node (node (lf 8707709974640019669132) (lf 1135002771930857502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1117015864567922734) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390102) (lf 1130511269750145062) (lf 13798732086116386390102) (lf 13798732086116386390102)) (node (lf 12886237248) (lf 8707745999584586399782) (lf 12886237248) (lf 12886237248)))) (node (node (node (lf 80396297311661228071944203) (lf 1008911880586788928) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015777091735) (lf 123156980039726) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338127) (lf 963875879145537600) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 9076437670186895654920) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 98966515908636) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 6715398563727063498796) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 136353803845710) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 9076842996352382992396) (lf 3260741) (lf 3260741))) (node (node (lf 29140078338053) (lf 136349911466012) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028745) (lf 9372080991117006307372) (lf 7047028745) (lf 7047028745)) (node (lf 15906709681) (lf 1107970729880502284) (lf 15906709681) (lf 15906709681)) (node (lf 89620666892316) (lf 7231871356900223533078) (lf 89620666892316) (lf 89620666892316))) (node (node (lf 131403519221903) (lf 136351656099870) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364884) (lf 900818886621462580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323415) (lf 1130531061630828592) (lf 140204310323415) (lf 140204310323415)) (node (lf 864785697394393132) (lf 8560172056890246201400) (lf 864785697394393132) (lf 864785697394393132)))))) (node (node (node (node (node (lf 155655) (lf 954857689941966892) (lf 9076843020541638803512) (lf 155655)) (node (lf 8781505959783715651750) (lf 105558351282206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7986667543) (lf 1008905279020564532) (lf 7986667543) (lf 7986667543)) (node (lf 9372063017957968363702) (lf 1098975076504469552) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13624270987) (lf 1144019869408149568) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 105565196386356) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 954868679756595264) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 8559964864919107715080) (lf 3457297) (lf 3457297))) (node (node (lf 14295670933) (lf 10469621788) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 138555109113934) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 6051207674188580175886) (lf 3457357) (lf 3457357))) (node (node (lf 125906229502117) (lf 9298113862040845713436) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 7084369475098456277038) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469257216176) (lf 1130494775464869902) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 810737553593761820) (lf 9076545764274534137878) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 872488965) (lf 95662746656814) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 123151745384478) (lf 1466419) (lf 1466419)) (node (lf 189122443133000) (lf 9298167918430513791028) (lf 189122443133000) (lf 189122443133000)) (node (lf 2072827) (lf 1062957274601717828) (lf 2072827) (lf 2072827))) (node (node (lf 94568470126724) (lf 138546787221571) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (node (lf 827459) (lf 9298167925027583557696) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 9076734907762302648328) (lf 3408159) (lf 3408159))) (node (node (lf 12416376981) (lf 9371720694350722990108) (lf 12416376981) (lf 12416376981)) (node (lf 17114341567) (lf 7084369473998944649260) (lf 17114341567) (lf 17114341567)) (node (lf 16712016101) (lf 1130480481410842632) (lf 16712016101) (lf 16712016101)) (node (lf 3359067) (lf 8781397854696597929998) (lf 3359067) (lf 3359067))) (node (node (lf 1400875) (lf 622622) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 9298023799943902789678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13724936101522781667380) (lf 1130500273425743892) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 94568939094046) (lf 8560036937906308562980) (lf 94568939094046) (lf 94568939094046)))) (node (node (node (lf 11074183301) (lf 1008905279020490804) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 1144031961552699422) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 100060793241654) (lf 1826971) (lf 1826971)) (node (lf 140204310388927) (lf 1130534363923857512) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288457229) (lf 1008923970718318659) (lf 3288457229) (lf 3288457229)) (node (lf 1548443) (lf 139651399532616) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 9371909869724328706120) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 8559955859918876213260) (lf 3391789) (lf 3391789))) (node (node (lf 10478020865789331144716) (lf 9297969746852769595420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115943860034904130) (lf 7896107278036934131756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13429788191944845590604) (lf 1130533257969762312) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244397) (lf 6493929535256949604372) (lf 3244397) (lf 3244397))) (node (node (lf 90671650296583557193433100) (lf 136350984929310) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465225) (lf 136351119425582) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461493) (lf 1130531059885998102) (lf 139104664461493) (lf 139104664461493)) (node (lf 123156241842206) (lf 8707908128071660404772) (lf 123156241842206) (lf 123156241842206)))) (node (node (node (lf 1171591) (lf 1144014371850010678) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 16644407340) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 1135043457754038326) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 9002641686692668473352) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 774704900767727644) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 139652204838996) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 136354475016268) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 7674638245168773726220) (lf 3391803) (lf 3391803))) (node (node (lf 15101075613) (lf 9371810766343270563868) (lf 15101075613) (lf 15101075613)) (node (lf 15436677254) (lf 1117009267363840044) (lf 15436677254) (lf 15436677254)) (node (lf 17114718439) (lf 882790748511567884) (lf 17114718439) (lf 17114718439)) (node (lf 3391869) (lf 7674674278363839266836) (lf 3391869) (lf 3391869))) (node (node (lf 61026184060943) (lf 98961281417246) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704818709) (lf 9372080992216517935150) (lf 5704818709) (lf 5704818709)) (node (lf 136905775538391) (lf 1130533259983028262) (lf 136905775538391) (lf 136905775538391)) (node (lf 15033172003) (lf 8781587019075087368230) (lf 15033172003) (lf 15033172003))))) (node (node (node (node (lf 1106053) (lf 136350985904172) (lf 9003056057440805912656) (lf 1106053)) (node (lf 8781505959233624260750) (lf 136352327270430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 954862082686828596) (lf 14430134423) (lf 14430134423)) (node (lf 9372058511608756486326) (lf 1130511270958104632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 24740957888523) (lf 954873077803057219) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076653869361651925142) (lf 116560312827956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 1135012667535769664) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 7231916385199915925512) (lf 3162391) (lf 3162391))) (node (node (lf 30238650327047) (lf 16644276252) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592311) (lf 9297942734051098345516) (lf 4362592311) (lf 4362592311)) (node (lf 2023655) (lf 9371954912317672259668) (lf 2023655) (lf 2023655)) (node (lf 3408207) (lf 7674521152677973508110) (lf 3408207) (lf 3408207))) (node (node (lf 1026915284114751620) (lf 1117015863359963164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 7822239238048180518958) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990771) (lf 1130511268139532302) (lf 1990771) (lf 1990771)) (node (lf 900805692213452828) (lf 8707655918795945803798) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 2483134469) (lf 136351120121902) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 116553870327838) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 7379562420672666271798) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1130537660042870852) (lf 2072701) (lf 2072701))) (node (node (lf 3154239495) (lf 117658683621454) (lf 3154239495) (lf 3154239495)) (node (lf 136902151184565) (lf 116561118134336) (lf 136902151184565) (lf 136902151184565)) (node (lf 876611) (lf 9372081002112122585152) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 6051171644292049518604) (lf 3522847) (lf 3522847))) (node (node (lf 1220745) (lf 783712102170083356) (lf 1220745) (lf 1220745)) (node (lf 1144019871287656622) (lf 1116992774689177644) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7449976939) (lf 738675560167014408) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 7674638246268285353998) (lf 3318163) (lf 3318163))) (node (node (lf 15772000427) (lf 15033171998) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 7896107279136445759534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641320661) (lf 936833944576983060) (lf 136905641320661) (lf 136905641320661)) (node (lf 98960543219742) (lf 7674638258362913259556) (lf 98960543219742) (lf 98960543219742)))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 138555109113886) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1135007169977614390) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 1099008061853302892) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5436219407) (lf 136354475565152) (lf 5436219407) (lf 5436219407)) (node (lf 1564827) (lf 15033172044) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 117653516173388) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 7231799293808627335180) (lf 3457327) (lf 3457327))) (node (node (lf 10537312397) (lf 8264961085922410414108) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115943859833552900) (lf 963864884029259820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980484325) (lf 1130537656016338952) (lf 16980484325) (lf 16980484325)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391))) (node (node (lf 130304007577765) (lf 864786790262095902) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223433) (lf 1117009267498057774) (lf 6510223433) (lf 6510223433)) (node (lf 9298276040563618382004) (lf 882795697320525860) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 138546787147806) (lf 8781442903887011250214) (lf 138546787147806) (lf 138546787147806)))) (node (node (node (lf 1122313) (lf 105564055650368) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 100067235512366) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 900825483825446976) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 6493893499862860808200) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 963856087935860764) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 139652339056726) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 139654620758092) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 7231952416195958210572) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 963856087936237596) (lf 303139) (lf 303139)) (node (lf 5436416069) (lf 1117010366875484204) (lf 5436416069) (lf 5436416069)) (node (lf 16040960233) (lf 1044920335097200652) (lf 16040960233) (lf 16040960233)) (node (lf 3539325) (lf 8560226080294565445652) (lf 3539325) (lf 3539325))) (node (node (lf 91277957943850287122169870) (lf 1135006070465789982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319301) (lf 864790089602433076) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 1130538757541249062) (lf 140204444672183) (lf 140204444672183)) (node (lf 16912769148) (lf 7674674293757002055728) (lf 16912769148) (lf 16912769148))))) (node (node (node (node (lf 1138823) (lf 1144008871808360492) (lf 1138823) (lf 1138823)) (node (lf 4362477615) (lf 109956397858846) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951382) (lf 1135006070466002996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 1130531062167699512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 42334217805837) (lf 1144024264971190339) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1117009268706017344) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 7674674271766769500168) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044239291965446) (lf 7084324429206577840156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 810742496027377708) (lf 4228309039) (lf 4228309039)) (node (lf 1621353597059760200) (lf 9298167937122211463254) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375445) (lf 9076473702282449567758) (lf 3375445) (lf 3375445))) (node (node (lf 10847144912193109418018) (lf 1144050655263965212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15705137290) (lf 9371765740242601426990) (lf 15705137290) (lf 15705137290)) (node (lf 16443662515) (lf 1062934733740933134) (lf 16443662515) (lf 16443662515)) (node (lf 85767142006812) (lf 8560117995003019984918) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 138546787237918) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 7896071254737473241142) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 1130533262801600592) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 43433863667727) (lf 138546787237955) (lf 43433863667727) (lf 43433863667727)) (node (lf 516157) (lf 138551351017536) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 1144024264971223112) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 7231763265011608305676) (lf 3309861) (lf 3309861))) (node (node (lf 101165137297544) (lf 8264925057125391384604) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575601) (lf 864785691690139692) (lf 12953575601) (lf 12953575601)) (node (lf 16040943819) (lf 1130500272620437512) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 7674674275065304383502) (lf 3309923) (lf 3309923))) (node (node (lf 8633859947400709554314) (lf 783720896249823262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423588720623630) (lf 963865983540887598) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 134706483601589) (lf 1062934734143586324) (lf 134706483601589) (lf 134706483601589)) (node (lf 105557613084702) (lf 7674674287159932289060) (lf 105557613084702) (lf 105557613084702)))) (node (node (node (lf 1543626759) (lf 100060793167926) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 1135007169977630774) (lf 6510321749) (lf 6510321749)) (node (lf 8523849793) (lf 5534653800828964536328) (lf 8523849793) (lf 8523849793))) (node (node (lf 5436219401) (lf 1144037461594194016) (lf 5436219401) (lf 5436219401)) (node (lf 2056371) (lf 15033172046) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 963886874261880908) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 7231862344203410636812) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 7379562406379015110684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357748953220) (lf 1144008871808434220) (lf 125357748953220) (lf 125357748953220)) (node (lf 1135037413930598572) (lf 1130484879725854732) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162487) (lf 6494001592850987663380) (lf 3162487) (lf 3162487))) (node (node (lf 8707709976289488486564) (lf 963865983540641822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1117010367009701934) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1071946881670430756) (lf 2023543) (lf 2023543)) (node (lf 11678277678) (lf 8781478932684030279718) (lf 11678277678) (lf 11678277678)))) (node (node (node (lf 13490004101) (lf 963875884313002048) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957911) (lf 11677581358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232471708) (lf 9371846814931498893376) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178761) (lf 8559928836122088685576) (lf 3178761) (lf 3178761))) (node (node (lf 10182981059645553156100) (lf 1144000075715035164) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953559221) (lf 16913465468) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 1135023662652096590) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 8560226075896518934540) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1144000075715411996) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927409) (lf 1071941932861472780) (lf 16040927409) (lf 16040927409)) (node (lf 3178881) (lf 7231862349700968775702) (lf 3178881) (lf 3178881))) (node (node (lf 97318524477583) (lf 954863182198259742) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470204565) (lf 1116998272784269364) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 936845489918836784) (lf 140204310421719) (lf 140204310421719)) (node (lf 783720904101576748) (lf 8560226095687728234544) (lf 783720904101576748) (lf 783720904101576748))))) (node (node (node (node (lf 1335435) (lf 864786796906020910) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 1144024264971190302) (lf 11879702701) (lf 11879702701)) (node (lf 6510256201) (lf 9298113875234985246772) (lf 6510256201) (lf 6510256201)) (node (lf 136905708339384) (lf 936856485035114564) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85771370446980) (lf 116553870311491) (lf 85771370446980) (lf 85771370446980)) (node (lf 171528109367350) (lf 116560447045686) (lf 171528109367350) (lf 171528109367350)) (node (lf 15101305041) (lf 1117010368217661504) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 9002893888271801679880) (lf 3473693) (lf 3473693))) (node (node (lf 118209782145171) (lf 7895981168451274506268) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 8264952087519248678956) (lf 8523341871) (lf 8523341871)) (node (lf 197919140266056) (lf 1144050659827368032) (lf 197919140266056) (lf 197919140266056)) (node (lf 3211609) (lf 7231871352502177021966) (lf 3211609) (lf 3211609))) (node (node (lf 1035927981531652258) (lf 12080021534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 1130537656418992142) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1134992876326379548) (lf 6494001601647080685604) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 13221568645) (lf 98966985883700) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579221) (lf 1135023662652096542) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810587) (lf 9371810780636921724982) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 1107999867945271376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11678113930) (lf 1008922871206674499) (lf 11678113930) (lf 11678113930)) (node (lf 94905178124558540946620442) (lf 116561655005256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 1135017065582280776) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 1286299) (lf 810733699934355484) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1116998272247398444) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1130517864806744072) (lf 1941613) (lf 1941613)) (node (lf 3260777) (lf 8707745986390446866446) (lf 3260777) (lf 3260777))) (node (node (lf 26941055082509) (lf 94563100622878) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1144009971320061998) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 792718756635082774) (lf 136905641205973) (lf 136905641205973)) (node (lf 10939383838) (lf 8707800041680603316260) (lf 10939383838) (lf 10939383838)))) (node (node (node (lf 11208302727) (lf 1008906378532118582) (lf 11208302727) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 11543363628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 9298122883533751631926) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371))) (node (node (lf 1225023082331226120) (lf 139654621061246) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9224227824150015983770) (lf 117661971955796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1144030862041055308) (lf 15906709733) (lf 15906709733)) (node (lf 3211577) (lf 7674593209172499939340) (lf 3211577) (lf 3211577))) (node (node (lf 10551960982613777399822) (lf 7896071240443822080028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14430052487) (lf 1135001672419491884) (lf 14430052487) (lf 14430052487)) (node (lf 13503584176538450182190) (lf 792718755963994124) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3449251) (lf 8781397857995132813332) (lf 3449251) (lf 3449251))) (node (node (lf 8707709976289488437388) (lf 1144009971319816222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1089988771796639890) (lf 9298167915131978907694) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13798732086116386258998) (lf 936839992360697894) (lf 13798732086116386258998) (lf 13798732086116386258998)) (node (lf 13423108168) (lf 8781532975879558823974) (lf 13423108168) (lf 13423108168)))) (node (node (node (lf 9597722763) (lf 1008911876090257472) (lf 9597722763) (lf 9597722763)) (node (lf 135802505339063) (lf 16644423726) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523620447) (lf 1008911876090331200) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217))) (node (node (lf 12147990677) (lf 100066027552796) (lf 12147990677) (lf 12147990677)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 1144031961552699470) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 5534689832924518449166) (lf 3293509) (lf 3293509))) (node (node (lf 10773132750418740527108) (lf 1134992876326469660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399365) (lf 7084360467899201519662) (lf 14027399365) (lf 14027399365)) (node (lf 15906513073) (lf 1130538755796418572) (lf 15906513073) (lf 15906513073)) (node (lf 85766403506204) (lf 7674593214670058078230) (lf 85766403506204) (lf 85766403506204))) (node (node (lf 96218744414351) (lf 1135007169977434142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 900818886755680308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323383) (lf 1062946279485440048) (lf 140204310323383) (lf 140204310323383)) (node (lf 864785690951942188) (lf 8707746009480191049784) (lf 864785690951942188) (lf 864785690951942188)))))))
set_option maxRecDepth 524288 in
private def p26801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c827eec265034a02fc78f8d871b0a3f261bf836706ca12d425e8413081e3f24229839700220d5a7e4c49f07a5367684481e101ce0344069807100aa0144091812b1b3a3f647e58f211eb63f4c0fe8fe71bc2377c132804f0176021c008801d0242100c2098415081e3fac22980071e4a3f942ec8f299fc63c9e1c086b89e4b13a41ad400787c20fcc00382471fd136760f0807100aa01440278f1d1b3a3c7c1bf807100aa01440278da706ce3c8c285850f1e4e3ca42ec857f1e4936760f08265009e07f405d8da70022007409084151f920dfc6ce83669f933f7c7ed8fe10bb215fc7ee4f1d9f923c741bf80bb06ce00446cec4b506ad001e003800120911a2e3b1868a8eab1d843a5466b8cd61d526cdcd9d1b36114a841c51d03061acc39d508186fe0d9a399c4f100960d5a2ecc4fb00160024266852f0a3a1ce433087330e9612cc2ec855ea0fb1cbc37f506b8a160daa073c0e704ca034c0298055009e41ac83e81a51efd41f609180d300e20154028804f034a3c847ad80b9003a048420180f0a0d70994073906b00a60154028804f034a02fc78450778af23e12835c12320d503c61f38007000203c2824c0f520921092359c7630d6541ae02781a500e20154028804f001600046d380bf1e023c8c1f384d102a20d3479386f90a1619941b5871f1b83100c2124da7870a1ae628283668ca313d426880090002418c28e80950e8606041a4c66d0d7102260a1808884033c9c0fac3e702a107c60fa81f105bd0546005800109a213d41a440e784ca039c06880d300e2014c02a805102a23c3c0918201009e002c000836709e6144c2828f5b1fc60f9c1cdc4d106931474820834c84030d0c069807100aa01bc027800700020e44282836b080641ac7ad83e701e310941a4871f0ec6024c34580f082a30154027907c81cf0994038805300aa013c0a880e704020d9c2bf85131f060e9455d4201870a15fc2bc807100a60154027906b1f0a3e0c6d38f8081cf05441cd8071024604ac1008165093e1274840826500aa014402783850ca23704090906b06d600740a080e71b0e12f4798c39708a53706027805504ca19441a1807100a21054207861f07f642247808f231e520f9c83b8093130919461a181fb207e07f40fb80bb010e00740908415081e194430f83fb08a637ac6f78da30c860f9c689420184ca01c402a8051009e15fc2bc821f0b0241ac1008f231e4a3c9c6d3c3a520c5080613281fb017600740908413082a194430f8201012a299a100caab159e196456a415181a201c4029805500a2013c0a883d320e6127c24e8123009e0d941b385051b4d0546027805101a241941cd826500e2014c02a90831ef63c2c1c281750a26080405d820303fe3e341b5801d1f22134420184f502a2125c2908721884e1cfc2cbc74f0e4105462688dc1001600040b5851b0e76199437c834d07ce0f947a38f9302a203fc16f85970471369e02790650806103c6d38453010e3cc26d3cda7210a37f2043c0870175420e091826501a201c402a8051009e422478e8f5701760e141f3801d1f9a04842019082a1130994843c04f20d53cc67818f31210b0f9c841c4d100160004826834c9e1f3c3c0fb8f7ea103087c388ca5b0122240a219c513040d0e6e1cd808b01a21c440498432a0ff08843385065a07e362a219c0530442099402a804f14ba0be40d581d502e641940958432a0fb3f2c835c513123705d40d1471b88d211745ba4671864a0cea219d0591ef50e6e388906b01a610cc338839b02c6014c028891b02c61c6c0b190650566243a48dc8e7123604ec246815920f70edc83cd0570d55419619290648e37087447c443381a641ac219471181220254338c163120910ce0b1816900a2014c19284328cdf18a4327443391ca2434489813b0902056431486a90d56241c33786710e361c441db83bb08661564823864f0bae124c205890aa0ef13dc822507583ee3c32839cf7b20e3144c1b3506f8a22068a835c319061e41ac4d1506d8356082a835d06f06320c5c8368093133a0c648358319061a41c419d82f9137d41c618c82b3136141be048906d8632058c472506b843a266a834c51306d506960ba85130349419e37c87630dbd419617c833aa0c713d4822470d8ee61c32346c74f0d191d1e3ac8746a0c3164c2e54423a096108a824d0490d15417e236830320bb189c31e505b8ec61be282cc51303451bee3a387590df5415e33887108d8f1da436350558cde1c6a829ca1302c623da828c6ff0e5e1ada827c2f920690d26005800106924136212904b8df241263b1871e8db31b643af869ca08f18a4325504580160004268834b20871474820c6f90ec61cea81fc143017540f60d58206a07712d4303503985a6083a81bc17702f20b7a81ac1ab03b540ce1628206a063017403c8011017540be338868701b91a6e37886898ed21a6a339c6730d111b5e3b486d6a05b0bcc234901aa05708bc0d582ff05bd40a609c846902912e26188830f1711409e2768358a04b1ac4369c7610d7502fe05f8017018119d633a86d28d9f1d4436746cd8ee61b32811c3d707f91d9e3b48766a0431bbc352c7730d491ab639886ac8ee31dcc3b8501f8e721d84399501d88fa120451a501b827202440a5901981ba405e34d87690d094056048809316a5404e29e82d908a5) (q (ReplayFast.packedGroup 6 0x4202306c02d069a42041f08fc309c2183284ec1e30331426e2978fc0a13315dc7e0509785562baa84ac333053d424e0fc8150a12342440308e88a1230df48484fe99fd21b0a848cfbf009e01b40358fa51ef213e48488f53005242340395091a11e04c47db508f89f209a47ec8f1f2111423633f86ed0e86146a845c00f002e13347df81d183a20282844c4cd0a39421e261856ca10b07940cc50838986172a840c33d09b641de1f2834ca0eb3ebc0658f571e353c561c18f14a0e701b4838506787ae105a831c59309da132282cc12f1ea541561f3834ca093014c08a800300e541160a78f5ea03f09c47ec4fe98dda1d0c28c4fe78056009c76c4fe38e8201cc7efc72f0cf90a4e287806106d10a4614882cb05253f7627086170a593c260b78f089fb305c47e54fd782e209ac0cd8fd39e3e147a7e7c17103323f3679480729f9713e402d819a9f93164c309860a9f5305c407182690336045435f874f0d25098e033836684bf098c161825e9f4f01b482c4fa1820211cc1fe4f939f262fe41798b129f270ba417182e516453e3e7c78f918cb6196457d4f8f95e6195c57a4f8d887a10dc195864c9f1717bc0034f8982e6010c0c545d5816602d44ce45cf8baa12e42e7464f85920b0432746c98ea21b227c3c1a903dd0fc61f884529f07164c2e6427f8b2613b42e6427984fe09e416f4f818dda1d0a0c0c16f005e07140c04f7b80fe02e2306c5930ba1182630484bf0c191d7e235835a8db71d7c36d4f5f80fe027a7adc143027e027a1ecc3d90b3d1d4e3b187529eaf01fc05d4f4d82ee06b40114f4784d6066a794c6d30ced1d663b186788dab1d6436a4f238a363c860cc8f1f8da61ce2004c01900113c5e0d582048e331d7c38c4f15807e0d622ccc4c90c5616642294f1380920d620c2c16f20a206121a5c33d069519b633687009e1f05bc0c04f0b8c563c2a786c33d09a20dc41a54f0b8b2a114a784c24309a600cc0c14f0789a20dcc28e4f018b9218ea053c39308b20e9a051c0a30022029a77fc3cd01b9367631484930c0219323a5d04705060832370c13b063a02dc0af46dd8b8a16cc264463d8c520c9c248864d0a120bf4236863d085714c433143af8922199a1d4c3a908560eba333c629064e193a332d0550d51198e313863b0c7a164c27384c88cc308842c2465180920d5230ec00d0cca198a209c537072d0fce03583f2881f18a42f2864d0882167a1f9c4150a1e0daa1f7c32d0ca503c627183528183134c0c040718556187a003c32b208d000600380d101a6014c02a8051009e00047c58f7f1e1e0e6a000c00701a2014c02a80011ef641dc02a8001000e014c02780511e12030402a8001000e014c0278da71f0213d40688f7b00e207840788f7d06fe15fc1b38f830a1e14bc2668f870a421ce4330874b03ff190c2af40f180a601540688f7b00e2418c1d2857f1f05000607880070002013c028805303fe0e6e289820182ea06820ffc1f703f23c4a078c0010a2605d400380d100a601440278f0b1f22080c0d04001809e05d428981a101e207dc003807100a6014484381ff050604c41558f171dfe2b0c27d838506fe3c4478683e7000107fe07881f7000e144c0ba807100a60144037804f1b4e0d9c788837f09ea04dc78680010ca20f947838f15008e13bc12b819081e3144c00380d100a6015402790731b4e0dac1bf8f8d08063e24003805301a201c427a8175208a000432880f1074a0f947ba8f471f1e3e4c023825709ce06420fec1fd017d07ee184816a83eb0fbc1f9845283e7125c0b5415182ea141c0d0412189ea147a073c08503fe02e2043c6dd0dc2198433387570e7e002e2f084a50a39002600e80ba8003002c000839a800f3674069807100aa01440a880e71e4204ac0918f5b000e3f4c02780bf06d602ec0fd81fd096a13042878505002200747f38fe302423f741468fa5045e0642003c12b1fa6048c7ad840301e23f642078413080637846ef804f017e02ec04381f303fa004400f84531fce001c7928fe50a7a3ca47ee80091f4a163c27884c906ba0d62073cd9d00a2015407381231e0207d4100429d8b861872100c05100aa36146c38071009e369c7e4836b1e463c7c285820083eb3674028805501ce048c7808d851b0e01c4027840301e23f2478f40e7809e02ec00f801d0022054405f81fd03f6369c09581231b3a039c03880551eae0dac1b28121096a143c1bf828d045e06440fa8fd11faa3f5c3288fa083eb3d340fa8fdb1eba0a747d34f4d9fbe3d7c14e8fa883eb07d47ac86511e9907d67ee81f51f453d5e0278da70256105408e8f1d8c3e2a8a0a8c1231b3a0344069807100aa01440278fcb1eae3c741f38da71f9a05440788fcf080641aa004c4f50016002429784cd0966407c28f4d9d8a26013c6ce836a853b1374005800107ce090c1a6906705393e1680a8973012a248a6cec513023a05d402781a28ca718a432945d98e7e06963a786e081cf034406980e71b3a0994029805500a2013c2ec8f8b1efe3c3c0d245d984ca014c02a8051009e3fa47be8f7b1e120dfc1b3850b0a1e3e147c3857f1f06030402a8053009e369c7c0807103c217627f4c05300a2013c28981a5210241d47c44fe182e6012c0114fdd8486002400084f509a6420a6cec0e704ca034c02a8051009e36740d28fdd017e) (ReplayFast.packedGroup 6 0x10547e284f706fa09940439094829f045c1be8053029e3e940b884f904d618340cd414f8806045c1be81751f4e09940a787451ea5053e0299075029e07c2789c1171d120df47d48dd3208a3de41408fa51f021aec3b0867720ea3c4a140c175050141166e9811706fa42147d28f810c1b183435d4f81822e13e47c0904506d542160ba8fa705063f1420390969f533a243a281171d120df47a9813700d63ea40358029022e01cc33f86ed0e8604848358fc0a0d333147a950458a26142c7d28fc11f7b05c48424fa980aa41a47d24f81822e01b40338fa51ba23c6a6e9c0551ba605d47d24dd380aa014c7d28f7905030a047d34dd189f241da665c4d109ea146a662c02900e61d6e33f86ed0e86147a3a7c51121691d3603690688e8b03448228ed88dff3e0433f460d8ec219dc3068072882310446e846e58a0a1af2349c06b082a0da208bcfbd0a0a045c1b686930d7f01841b346938d26003c7448fbd022e0db41ba8fb909c60d5a35ec36d06cd1a4e08b836d0d723ef233dc7630e89178626d83eb0b51157e0e184d7074a163a27fcfa920b1094e3b986e5057d053e349874f0cf5045e7de814f009e01b403580671f4a3de478d81712126094c30a86171f8a3f0c13884ff080e16442f0875b0eba1d3c37686bf0d2e045c0ce4253a126019c78d80611d1201ac7bc806d1f4a141402780cb1f5e426c7dc8cc506be094c7e28271080e15dc7e0864318ba001c68d4253867a15f47df84d704a61bfc37c87630e5e1af43a687370abd33166e9852d1fba137c7e18fbf0c620f946658cc508e218da849c06b00c201b47d28e891f6e013c0338f1b1ef2424c06590cd1f5d424e13481710a0a066c35d86bf0ec21d3c33b869300e6412401684031f720e041b140f581c60f9c01a80f4a0ef05c484e5075805201ca7a3c30304b1045e0588116829f3ef40a78e891e4f14141c483668cdb05d47d344018bea0a421ffc3ff08721002325c6970dda1c922efcf7b1e3512a601c807884f71d84347414f9f7a053c2ef827b0c2e3f0c26a84db1f7e3ee43368ed901a242ba13dc5df029e42a425484a304f63e9402a80730cfa1cbc360819921563efc26b8f2684f714140ba8fa721360a0c7dc84d704f63efa2efcfb70bbe14140d145dfa152053c83a8ed90002432c0398fa50cfa1cbc360864b0bbe3de47a38fc4a0eb053c85d90749e8f42a428284a9094610541b483811f72136c7e185930c1609941448fa500aa433a325c4a90946178e134819a834714ac1b3414f829e430c2f181a31f6e185c7e190a900e619e433f87630dda1be4392864a8bc7015402890a11f49068e854814f00e619f439786c120ee3f142ef81a31f49177e0b88f468347053c854807320ee3f1433f86ed0eba141486181750346424c1328fc10bbe3de429585e28bbf101c32185dea0ef19fc37687250cf21d8c37c90a90c223f0c325c64b210241da135c26b04d2429c7e250998c8607945414fcd8df20f9c3b1871f0851163e29785488abf05c42bb8fc109fa07ac297858f033a157c13286410c0d07c60718114829f053c02880012181053e0f88fc5029e3e9484c8fe721a23de47e684ff02e2066c135812b1f6d42660a78fa503e23f148548f571e36032c7d78fcd09fe05c40cc81eb2131434627f817104e2433e7e6819a829f053c854c5052151053e865814f1db1432e06880c51f5e42868658f1a829f428478d80cb1f5e01cc84d8fb9067a054433c87630df20d341f38f53029e087c05150a180e6432c7d786790ec61be485050cb83ee0542850c50521964282864c4c10045431602a8072a1471be43b1867900e519b626f90c48c1b034476c8029219107c60f88fa5214619b430650a3804a00b47dc84e307020d5a336c055214619b47db50a380aa01cc33c867d0ec61cbc37c86c1214601540b8819b219b13f484c460d8a061834854c02d2141374620684528c1b07c4306466da15201ca306cfaf1f4a015484d80731f7219fc33690ca850b04c403980291ea507c62818dd31ba205d40d081a321360a141448fb91ef20cf4016805300e619e43b186f90c1a42041a690cb1f860f847d784e10b26172c18181f0a19700b419e80d11db20d341f390c9a08a3d4a863c4e3218b0e0485f50c39f5e032c06890c19e363d5c76c50458082032c8228f1aa17f01141ab50bd8ec61be484050bba1363ee42be84d71f7d42e62f284c8850f0a1414382dea15f15f47d747358ec61cd4259466b8cd61bfa3abc7610ead3c9e7938fb8a13714141c084e30a5941de2718fb89e27049c7a9458f8b1e12cc2bb909a9b83000c08a464b8a0a192c1c08fb9067a00b483b464b86d237041f08f1284f73f146e98175034609ec2b7864b215e3f0285bc17100aa3d1e27f8f46a16b0a0c0d150b386660a82858c33d005a0d32855c56f0afa42ac7e050af8c862be2854c6790ec61be485486b907023ee419e802d069a0f9c1298f531f8a09c4856c1271ef142ae0f28fae84a70cf412950a980aa05c433c867d0ec61cbc37c86c1033612b427f8fc50d720e047dc8253805a0d3484083e70c1a3f0c1298f52a147099413490a3214f10547bc4f1387ca0fa47dc8f131ea5429634486a6a14714141b4860b0702164c7dc909f1f8542867dc838106cd1d663ac86f88bc704741b445df8bc612ac2ef509f805a))) (q (ReplayFast.packedGroup 6 0x1742815c25103210d660258358a04f07ac397501f839a161a80dc37f217d018e03180baa027138c1c590be8e9f01243a74fe787563f8e35e868e9f7b13f47de4fd9849e06427ebc06b0d713f4e26e834a9f9714147e54fcf820e09727d4c3e71f513f3603386b8953709a454d4fcb870a098a7e2c02f037e3c3a0cdc05b04d2066a7e1c4ef03213f0621b84169f7f04640744fb989ca063a7dbc03709ba3ebc12187010692060a7d7c3e706993ea626e8f0f20a20d32350c91b04020644350818e9f4f13c40c84fa5859a076a7c0c4f1031d3de60e6818e9e4f01847934f5380c21ae2791c07f039a0282790c05520e91c2610187089e371cdc395465f8d92197a78ac23707b13c4e0d984c89e03410425143f78e76145a0dbc3f706b5020629c8081036d3b661ce8f0c9d1311b427f45df80b6177a6e9c6810d3137467e686e89b3b11ac1fd4cc586da128a28fc6d30a3d1dce267851c8e5700c4395476986760b0c14544db89b60d3214ac2c105291d8e28186150a591d8622084a08ea3017c0fc45218d5e10d228fc73909471484251851e8e9f0fdc813474b80c20d923a1c49109411cde820872c8e6301646e8472f89f20662396c4d10a351cae1cf8f0c8e5318842c9861e8e4f133c290472389d20d5a389c44107f907e60fc87098a1a08021b4c51306d11c1e27c8fd68e0b01547e746f986561d2a37bc2f12035192e27c864a8cfb13e433e46ed8c5a404a060c16f01811bae3138f008c7b18f41d740a78786029a0a4c1390291056609d815882bf04ec0af46338c4618ca0bfc16f02fd060e0b78182829704e40a5414d827205320a3c139028d0d1e19e8346869f0cf41a74161827605820aec13b02b9056e09d815a833b05c40ce419982e206620cbc171032d191631286448dd30dcc66246af8dee1aba351c6f70d451b9e39887128dc31cc4384467f8dda19fa326c72f0c991b0e39787228d2b1cbc34a46bd8ea21c1a343c7510d0d19a63b486688c9f1da432746938ed21c12340c7730d0101f63b9807c801b1d8400644b38e6e12ca21ac72d08691a3e39584348d031c9c21a46698e5210d215fc6eb057d197e37482be8c9f1b9c15f407d8d0201f2006c65f00191936334800c89b3142c1b143d98c560f620c0c4d903011926248864e8c7f122c37040e780ca039a074c14101d1167e315859e836f05dc0db463b8c52192231cc6290c99055e09f8156832305cc0c8418d82e606320c7c173031d14f6316853c8c6f189c31d45d98c4e18e227fc6270c6d08e60bc8238831705cc0c544258c4e18fa142c06905090a7e2878692822f0cac6ce4113822604a408b429386e60fd20efc5930c1d068602f817503ee068208bc68f0226045c02f829f0a261af20ecc1d9058a077a08bc68f022d09ae1b9826a822f044c7bc8fa500b6045c27c8fb7053e0db427f829302250a7e7bc8113022e3edc14f8fa502e213e41348fcb0d861bb439287431e0e14747dc84cb07063c541f084250527100c20382931f890a7e08980610a260d9c14f811307063ee408b84d102ea144c0898061034207e47e084f50a2e1be439d429f853e176237cc7630df2331482c45d98e9e044a14fc1171f6e3ebc0ba811307063e9c7dc826509a20ccc14f85d90a41331601a826a8ebb01843adc50b06cd1d3e03090708d7713a485f46a1865240aa34bc6a1057e1cc4375468f826a044a33ec1710242079479040bd802202f2325c17103ca3c8a306c49307dd178e29884c887eb00d4783904104d50a2678f851c850b05d4144906e83a30e441b3419f8c9604520a7c175050614440cf412782ea1d3a089ce89022e0df4005ce89029e3e9402a800b050a3d4c856814f1f4a045c27c851f050a3d4c08b8e89024e053c7d284f90e8a3ee4024817108061ce43a087610e5e1a3c35d867d033201cc0f080031fce074408942859d12053c7d2811709f233120a7c00b024e100c0a78e8884d70cf42689054810f00b4039400b810e3ebc744800b009e01540288fa51e3607dc0008f7b1db1002e1428123024e045c7db8e891ef2002c7e2826b0a1e0fd430681170e8a178c7dc43f5822e3a247bc812708061ce43a087610e5e1a3c35d867d0bbe41247d282650cd909ae7db81751f4a09ac3f685f50fb50a167448117024e3d4c83a867f0dda1d0c09b84151f8a13dc28f412787ea0a140938696850b3de41fa875d1f4a3a24029875b05091a6e34d83348eb7045c27c867f0cfa1bb439787430d82147480f84cf1f8a1d6c7e1475da10a0fd23adc1170eb63e9433e872f0d823f64132850f1f911d6e28882831f910fd61fa81230d2d1d160168fe31e0d1a5e744874d1f4a015408b84f920d10fd67448fb7022e3de4029874d1f4a13e47e985de8017101c00543f187ea0fc22f1c1170a3a42242678fbf1f86418c29881211f81002e136869709ee002a1a6c33d0699066e0b8819a8bbf05c427c85e283a3074405885de83a3021c7d78117002e422c0e89090810f3a247898745010d002e3a1875d00151d1608b8403029e3e946e9837d050a045c27c837d0eb5053e08b837d02ea3e9c1408265029e3de434bc6ed0cfe1a5c824460d894614820a7c75d0e86045c13282831f8a13dc00540879d123c4c08b837d1f6e053c7bc84151f8a13dc043866d1f4a01547eb4087822e100c7db814f1ef2) (q (ReplayFast.packedGroup 6 0x134c0ba851d09f23762017c1c11bf6357c0c082d9058e05b437f817302ea07546e68dd9005e134c27c812d0fbe14743ea873b012e416c1a583831be51bfe0e08dfb011e37c40c0816d0dfe1dee0a0814300451bfe01f803d007637cc6e68fb71b4905b61b99145228d04b609f8780811f357c0e08dfb030204b48a3812b1b7e0b640a082c7027e050c011817302da05d40ea8dcd1bb200bc02d8135026234d46d280010f021f543bd80e30cf2023c30e412d838237ec6af8447089a009484891431bb2049c705812d082e1bfc1b683688dff424489c913a825b382c0968d3506fa000437f913aa28f0db41b987231be5450e8a1837d06e634d48a2c03f1be5450e27c90911abe145c89cc0250e761d0482d8fdf2272000469a513f882e0daa89dc4f70a3944e601f803b1be61ba46d2509189a2134c6f9804b1b993c2602580491b9a3c246d241c18282050c0e09091004543262dd8636a123357c0b982c705b2075409f8e2b8faa02443c041c38282050c86441c1830215ec0e18181038237cc01e803b1b4a0b1c16c81d51abe04fc21f844d07ce0fec2bd8df7073e38ac048896c9bd315ec0c041c1830207046af41c39bee34d40698d5e838300fc69a857b01a637da0c0c1c1038637fc6af8de91be600fc69a818106da0df489c4181807e34d40258dcd004a42440c04de98386357c6ff81c1004a135c6f481c51b9a00f40238d351b4a0dd483887010cfe000289cc6b91bf537a60e18d5f1bfe0b1c16c81db1bd138ae6e6803b1b4a38ac12181351be138ae16382d52285070e0e18d73018e079e81f8d968387070416382d903b610fc22681e71c5644e489f803f007a00ec1fd875b03860e1c89d41c383860e945a69145018e40fc6c05145827e246416382d501de450e58b9141826a096289fc1c103ce38ac16382d903b644e481f80c71a5144ee06a8e1ea2730094692803f007a00ec6b3913b1ab2355489c8d6f0aea450c6aa8d67087e11341fd83e7169944e606086b720fa09aa715c0d1226d2d2e0a1820301851d263a4907d06951ad635a804b007e34ba35acd39007a373a0f3c2d9059e079c81f820a83cf079c35a8143018e2d2c05c8d28969703440f3c2c705b2076c0e08b4b1c5644ec16382d903b6079a35ac2c705b2076c0e08b4b1c5644ec35a81e7a27a35440f38a548d6b070401f82c705b2076c5a58e2b2276050c89c81810d6a1d1c2af80c70172363289cc03f0286373c1d28b0303ce02e46c14e2ba27635dc89c8d49007e37a4715513981a235da6f4c3a514b92d2e0e0803d169635dc0688d489697050c0a08fe1038200f416382d903b644e40a181c3227e0e945818b4b018637a25a5cb03088e0b3c10085110ca62d5c2ae8b4aa27f034469c513ba27e44ec6b9513f837e070c6ea4de9a27e079c0f18de8a27f1144223843f089a36140f28d9aa27b050c06141c1858e0b640ed81c11bfe357c89e8dcd038a44fa89ec141028645120e0d13d0282050c8a081c1038635648a2c1730045450e8a183a3073a359a8a1cd6b074a387a8a0c2c705b2076c89fc14102861f54011513d858e0b640ed8141028635cc01181731baa06fc3ea48018126200289dc1c11ab144e601e8d25226f050c06580bb1aa11bae23883030dd544d604b814aa15f0f0c22c8097029642bc894513389d2139c1fc5131861211d488c905d0b5a449a897c62d0a6f14dc229512d82ee05d4102512b88fe189409c845d0cd144a622c83aaa24f153c2a584c8a24b16d42e384c8a24712fc25a85d0a243117488e511f8892110c20b511d85e202440a5511b88e616ec88cc3090c6d42ae23290ab21e943ce23a90f2a2270b941099112a22f130c2e95115865a08362f684930c71082610682cd0411444e0d481c8a2230f5434051018ad6443a300c6012201443e196866ea21b15740f7510b8d7a1aaa884c46d20b9441e1ee80e8a20b0bf482e51038872105a880c11d051d43fe2498666a1fb022c0e350fb89d6063a33ac1ef0cea0ee287cc6d103dd0636275818ca1ef17bc31c46d18d5a1b4287ac54508ca18ca879c30920b943c62b58f8a87570e4c1d550ef8b7a18da259c64d096543b62a8854d0991438618390e0a1d716ec874c30721cf11b431b50e5820e0ff2871c6db0d51438623690d2a1bf13b41ab50dd80ca082a86dc1d521b313ac0c850d781fe097286ac0650045434e2a9905ca1a341e41dc47758a1e0d8a204c0b7091618942ae83b90e1e1c5482b86690d5e1dd40b084090c89433e245811120f60582866c3d707f1432e16681d6a16b025c85a50c3864a082a860c22904a542d61a290b5215e0ea285dd0af074d42d6175845f012e03bc0a646758cea1c52857c6bd0d3d42b628786be8edb1b843b650ab8ed61af41d550a987fa0fe4853c0490e45428e82b83b6a14313940c6509d80d60d9277fc095016208540af8eff212f1a1c3554fc589ba3f1284ac3e7006a41341a65093807a063a0aac041021604fc0aa845281cb039411c50918d6e3f7c000c00100e51d66033875a89b700b48519080805300a483a875904d50fae1f584da8e130194384508b89f23c1a842c06b082d41c601483751f5d05fe121817e86b313c41ac506f808e13bc12b8190a0d301141aa506389a63f1282cc4f100960d6a82ac02b00e541467ef90498e82128a822c4c3096e) (ReplayFast.packedGroup 6 0x15483a86790cee416c3698fbd20e2010c01d84dd1a99029606b8e1e8053002c0078da7014a00a4005800f004e010c02080450076111c167843f089a0fec06b8e1f1b5e05541f3856f024e19bc71c8e3f0c862b9a0aace1f1b5e044c7db8e10814b002c01d857b01ae377a014c00f0dca002e005837d0051002e0058029811e37ec7ad800f01963d5c6c9400b811e01bc01d813f02860b540148025005a00ac0e180a506fe074c005402985aa023c1a18155011e00a41a185e11aaa011422845e1811e0b540148343007605040a184511fc20dfc0898e391bee377c269843288a340fc6f980cb1b190dfe274901a8053023c0148343801e3d6a014c2d5005205560aa81c1207e11420aac155007500a61bf84d1011e0d0c6ec80551eb601040148da4868740fc0658d85068610ce02a864a86ff023c1bf806d1bad0dfe6aa8043008201b45a5843306fd11460658d90886704fc05181b90866014401444339f52360a1bfcda5019636021a1c451088e10fc2268d2e85ab079c00780d7019a4192135c4f90a35079e7ad808e8387053c6e741c18ae200ea0c9c37f0e4505562b88df6829f010c0aa412785b20b3c0a790dd024d060e02580c0830319ac2f0415589d6074c0c740c1839e43ea01dc03b0d6e38d40e081811c4e064c6ea803700760db40e1807303ce36dc0c98dd50d6e38d401d83851c86060471384dd006e0db416e84510282111c226867920b61acc1a6834b030603041f0823b02aa02546b941e78d6e38d401d83851c860604713836d0052070e027805103cd064e0c9803d1a8a003c021826a83271adc71a81931c8604fc0a18581013e023a0c9c03b0d6e38d40c981c1870e35120c9c1811c4e13440b9803b06da050409f8143005a008c02780291b6e01cc33c905b069a427c1f081c11c9d060635b8e3506fe00ee01d818100ce365a0c0c1811a8a064c7138d59018a35ca0c9c1931bca01b401d41938076070c0c9806b1b91070e0e18343087e11340988db707f60f9c55f4193821a070c0c982cf05aa38641458a9a838706041ba8d448303018401dc1811c8610cc7138373038635cc81f8d97007603146a2403b8e6e10cc713843f038635cc16c82c7027e113401d803d07f636dc0ee83e712d232c404b8b448e6f40fc6cb81c31ae6031403c8d448867070c6b982d902820b1c0a18fe103ba10cc011903f0eb6365c0ba8de505b204fc1678e4b041e07ac380c78501221fda219c03f1a8a070c135cd73207e03146cb41c38302390c6ac8e270eb6392c0e18025007201046a28db706ee09ac27a8d590e6e389a0e1c1811c861d6c72584f51ab2389c2688141027e050c0e1809d1aaa008c13181b91bca05cc6cb8dd500b207ac01b843286931c041a48f0e9ab301147ad41819ab21adc71a81811a8a37fc81f80cb1b2d356635b85811c6906062548581030135560a0814302ea01b401146b79ab2365c35b8d731eb600e46aa443388663c3a6acc6b71ae635646ff8d5b0286019c10f80b89ab3356435b8d7305b20b1c10881d71ab704fc0514d598d6e35cc0218f5a9aab03346a246b78d6e034c6a246b781921adc6cb4d25a056064412783fc8ef712340af46b780ba40fa35ac447059e19ba0f1c1e30afe023a1cdc06d0735178e0938416871b0e342f180c5019234f22f1cd25019a35aa1c6cd291aa2034c6c841e3827e111c21f84a102d506fe156833a811f023c0df81e3018e032c69241e3804e078c0338d5083c706fc04780d11a52019c01341bf80c2009a047c0271abe019c6c580c500c234d2017c9d7016a28c2013c181004e023c01780c389d200fc1c68356805f00bc16c82c7018605cc0ea87d50bc606fc81f81751ab60b3c8968d5103c61f5a2f1c13f0f0205cc0488d5881870b1c16c80270ef600f40ea80c3005e1ad401d8025027e178c6aa8dab037e418c1b988f90d6e024c83e8fd28bc7113421f803b07f600f46d085e306e60f9c03b8abe9b430b1c09f82d514c223e4077914114ad1ad601d803d00de04fc21f844d0d6a35646d083fb07ce359e53080911211030e6b380c3011d359e6b38d6f005e37346ebd03f05b20b3c105839a9b9b0b641678207227a031c6c94d679bd2023a2f1c5e31acd36fe1558d9b823a17d4147408f811e00bc81f8d9b019e35426cdcd9b011d178e0df8dce811f35ac01780c7207e3642013c02f004e178c0478d3c8bc7178c6928d9b81aa00ba6a6c56f1bad34be81f8d9a8fbf16b42cf46ff86ea0dec70f45e3805e023c013c027005e37a46b780d11a8110ce8128198818715c40c040278302030c2b8802706fa0de469e40c3804e0df4013836d005e34940638d2905b20b3c0a180c30866098a096c4c30aad023e06b80d11ad5009e01781410286023c0138d251a723f8469790630d6605b2013c02f226e4144000c0270001023e01784d1028204fc096851d05261cec3a0905b0d663f7c0478d251a5600c47e2834d210234bc1f08d4d008e070612b810a825b04b40b6c73b094504b627c81410286416c35986e909461d047ef808f1a4a34c46958fc502ea34bc0238022811f00b40009136805f06046af81c11bf6023c6f8802f1a6a009c1be80010cf23f7c82d86b30e8204b46f984d12102422c783913b1c0e376427984f51c16139c2c981750bc6380a096c14102863f847848dcd0046)))) (q (q (ReplayFast.packedGroup 6 0x2ec44ec8bc502be0f1c2a1d02f0d55099e17486230c1a1a9c35586ad0d261a1c367854301ba04ec1338b49078e2d6a306c15f0c1a286c51981a9078e071c06e86738ce61b2a37ac55b1be61bbc35286f513b2057c23c863a8deb1bc434986ef0d4a18ec2a184930459156e70f85ed0bd60d8a2a1c9c5146636dc51344b3938a362c47843ef9616362c49b43b18dea2cb2139c2730c5e08ec32081b3208e18ec165843702d60bfc07f815704b2074c0e683d30b1109ce57885ed0bd618bc11d864103660d8a116ccd115d108ae1eb8fa083d30af40f4827283db0c740af4195816a322a03ec22f027e0c0407f8d3504b213bc70c818f07de010c3b2402b816a0c5c0d4821505e6188c09c846901221bdc6c586990d3e1b3412986870d9207b40f7822b045a03640e481c709fa06542ad83b10a8600ac03e84b299a302c418e8daa8c8f2acc0d9ce4b15222bd40d98cd10c8d37a68898d898d921a7a323c2e90c4617543238dfb017e089453e8d891bd229947038aa09c3f1754174862316e62f746308a491bbe04ec703c6ab0d4a1ab436786ef04cd191e31482ff15e214ac30f86210bd617942e0816b027e03fc70385630c8e40dc2644e07827e0bfc3148e07206e19bc87684c90886365a703c2ff05960b3412c817321da13242c2853d039a10ec0ab494f8d4a37a237acd8b129d1b9e37386f49bff0f1406e4cd19c0e33446fd82e91bbe1a9c3638dfe9c0f33440e5c16b05fe0cac1178629027e03fc69a82df04b2061c0e5815708e6172c25f85f9051a0a3c4c7c06904011bee6ef8b73131e390c35345498df615226d2c6cd0d31334629585ef0c3d22864fd8c53091627ec703815e8ecb10dc0ab46e5a07a144471341b383662bc2306c9c51b4a2d6a0d9caf51c962a440d98cd1043e0e2c2f5856b221e11e42218f8b1c0618341968f130a5618a43b2876b0d4a1af470f8ad71b6e1b9431085c11e1e22847c04db788ca15146db4cd1843e08441c585eb0ad6443c23c844708863e2c701860d065a3c4c29586290dca18842d085c11ef22d446688301206e3e04787c57f1e1d3e06705853d099133466688f0f9c7e0d6c6e74cd1877e289c6688f0f12e202cc37b4f798c4634a45b689c516b6387c5b2813b0d5e0f5437f41b3871617ac2b58f8b0a560cb42c28f5b0c4217042ab81b31c4d3d6e1c585eb0ad63e2c19681ab1c4d3d4e188831313b1387e5968b6d1c3e2712705c2d3058a0b647054f218466167a0c0c18107d53c6e12d825d008e063a789c2330b62103a787c46508d225c2306c5ed0c193c2631f831d21f13bfe10a81a905e611942a280951b5e1b2c3708efe84df07b413781589dff0eac6454e4f8d4a057a725ce351521390e3448d8a9b9317fc6e44e3f801e0daa71cc21914c938d61588af09c4f081c032820a9c3f04440ae4e19865a18a42ff85f91c15384602283909c1740dc78982de9c0f314c05989fa9c070c4c18789fa9bff2f745b98ce7035236ba6fdc21704322c2a6f9c3111be536961898da480cb019448d4df78a56162a6f9c30f172537c6196906c99b302c40af498393060e3c66c4de994fa2b5c31f89ae9bcb0b7c81b81af0991092e17f824a9bbf2f74680863f14913766567838f121917562ea8ad69baf408419a4dd5808a0d6a6e8c21714f9373e1c8806106d53736059848b02bd092e0eb824b05bd042608481569b9317e42644db7812a0eae1e283aa9b5f15146c14dab890e057a6d2c0b302bd36862b5821f0b09365e0d7853c9b27010c7bc4d918222121c0ae4d8d820e0ffa6c5c469223936162f485f30991360e04a81c89b031b843654d738a56187a6b5c5650ad213226afc319219d356e18e8efe8e5f0c94397428986fa0a226acc4f92111355617890ae86e30dc478d4d4d86e637426a4c4ed06a5351627a90888c030cac3004d3d878644a269ac30121ad05fe1be8f20806700cc0bf4d3180aa409a09ec0351f5d016602c907680fb04f403e4abf85e22afa35bc3030d6d19ae17a866a83cf01840f34d2f806e3f4a695c375213d0fae01a83ea9a530bcc87a41b789da06da658c04b1f012d2e17e9108968b11d488c436980da0da255fc46722692a6e233869b226925a6248832b0c71255e172821906691cde231911c871f119c1c7472f844240cc19d46ff8726117c21a46e5886e11042e190e48d6f16f42ec4677840e082c03f90d48cd711a40a545e192ae024c63644d38bda186a228c327155111360808156871f024c0a5438b865a15ac823437f891618e431d830d0ab243440af42bf8bd642e2133c30f042606a419a82bf04ce07b2060c03d01810d0e19680be85ab0154397428989a2410c84f41e7870e12a20dbc049036d07061c78f528333134c846905482ab29fc10b8ab4814b003c1b3403b85120662005c00b02aa00ec69e8d35014a033c694403b807615ec0f3800b02aa023c01d8d410382352427a8d5506fe010469c82931a55079e0058155014a34a401d8d3100b234c40478d3506fe15c469c8d4903ce15ec6a041e789a20dcc32540a5811e0d0c0524155811e05547ad41c38252105a0aac00f0072009a005c00b03cd049e0328f5680530e2c391400b8052003c013800b007615ec6fb80cd1eae362a052cf57004d00a60078027001600ec014857b00820114052812701ae36ba093c0450dfe) (q (ReplayFast.packedGroup 6 0x21ec0918c8b005609bc61c8ca9040317bc14741cb844e08bc12983171871040e17b8151020617cc10882010fce06a44a781ca8403054405e8bdf16160fbc10089d90d3208bc30086a508620ae470341958a561882081c2f704ae040c0ca41cb81220bc405e86990d8a1d9437d419582a202f4259819505e208540d48431044e08bc0e5443181220bc405e825b04ba05ec2ff8764832b02f45b9410384ae0bdc0a880bd20a2040c2598227045e065417881a90397175469081cb149a10c434c45d585e204e431282530d32362c579419589662dd438d8b771e260bd435386891e1d040e12d825d02063ee4310415182a20654139c07d12c1065613985c902a2175432382f1012208540d489830d3e1b240e4853f00fa0c0c82e8455042a31fc0ca86f7078a322a323c0bd00fa2cf22eac07d174509ce0a880bd047601f46538ba3167a11a46c582150d321b34139864718e2065437b83c7191509ce59e8ba3042a06a4645826f863e02d4886422d8a1e181a0a8c1510b9202f43f58273045a27ea0f7c31d0d4a1b340af81ef08f23de2116c2150baa02fc051822d11e228ec5198a2708c60f1437b422d842a08b44bd89710c7e0f1404a8542845b0c7409d81a9042a0bc404889831aa61a6413782530d4a22841138601045927ee3f582730b92243425989830d321a944d7826715e910c6352843104ce31924c1c2f10e6e260a139c7eb0b920bdc49b8bcd01221cdc34f868704e60c9c19d82110baa2f146ff8bb884e724dc39b86990d4a27645f0832104e51fae05e85bd16e51f9e05e8a648bff36240e345f98d463f122f9c32706750ec60488fae82a3054417b83b1045e0964191812307363f4a259c31d063e293212bc0bd0fcd093627384e10b0508065ef8b9313b20fbc5e283191691054605e84ef04ae063c008800f0086418c1268cb102e602e41d884b30baa05442f982010a1a17fc82345f3851a17e46e485cb0ac6199c220843707f512ce1d884ef017a063c008800f0172095c0219063049a32c40bd90510fce12cc0a88af08537112c21e83fa82a30cc414d820102a217cc30f429b84ca08ec146861105363ce47828d4d1e690a6e14d86df20b61fac532809112191fae7568ebb0dd23ada3f3cbe113b20c847f043b1817a175453e87e718c60ec44fd8c530d320c742458e4e8fcf2bcc3f387eb14ca24340158ad6a0cb1a6418f86a504cd12ce0d380b1149612cc4e282f50d3e02440d486c9038d418e05c833720a2299448685d520ab02447594fe197be2f844ec8fe107dd414653e821514c940fe1e29033816a0372817d01701c140ae29285868e8f1d1c39e4dd19ba22aca814d0cb06753d6e192821d0675387e1938f5a8b8f0bfc2e385550bb102f670f80bca04f154c2c24dd985ea0e3a05ecdd91e6602f41928ab29bb33ccc05e8dd9064e2aca6eccdd91f51409617a9028a037148c30f4fe18d321a9413945b187b6179c2d88f209bb302f41868af314fa26bc57a82670d4e1a240b1890d05ea37627e9c22f051502f67998ab3055a02f27e2c76f0c653ef604f81d4817b3ccc55980bd05fe0cea737ce6f1d66034c7974fb79cde396c0648e90817b088c7d4405d80ba02f403c4faf8cd6405c06c4fa99e662aca7c0c22f0bde0a327bcc5590cdd3d6e111833a80bf082c102850d00be246a28ec36d0a393cce198807c821311cc0844f2d866a1bbc3528dcd1a013c4e4e2826716153c3e1c7911d16a1360e0d48d829e07170c083825e9c97175c2ac864480fb2bc40b5807d1c8716f45a24e1f95e238662a986b680fb01f45794e079b9a08b45e24ddf9b9a343e059854299b3154c87944318d4a02c4137843102bd2ec6852838e969342946e6476581d6041c0a4814708c602445b2469b861e1a6c1c746f5812640620d9c2e7071d01f671a807c81e71a94040c3131b9901f632b816b0dea0204317823b036603cc07f830100fa33245bb8a4d1a0a0f1c18980b31b9a1a9c35586930d0e1d940ab808b0432037203ec56b00f903ce04086f502d618bc11d81b301fe03ca3b2c47319d6343c2a2809501ef0f2c1a283a881e70c0457a8e390ad6443c21b8157011626bc56b8e0301663734355868701ba0f1c560400381ee000c07946fb838e05ec12f46f58102195c37a46e5843e06ac37246f5843e2bd47ad8af08dcb0cb42b586e507151ab61cd82908c1b18b40d782de8ab70bfc0c385c104b509be09d86a50d9a09bc12942738baa1dea133c48d19b1072e5bb8d8b13250206040862f1f1d069e47880b1126d02060d381cb04ce08bc19585630c5205ac09f830101fe34d416f903704b2020427781571b923e32133c1a70396387c05f85d51bf6159c317823b0c8206cc0b580ff04ce0d8c201861f0c3615bc2bb85750b8635247818f2d1e663cbc26b836f2129099e2f683628397069c0b5813f01fe0bfc2b3856315e2072c13382cb04b209740b985b10991099e17f8629206e3c4c26441cb830e170412f41a784ce3e2c0e5832b045e1bec07f830104b205ec09f862905be069c37d8dfb05d219bc5b98ddf086e1a9c0ab86c721f9072e1338f8b0c5e072a133c5d50c5e08ec32081b304e637ec6f982e902d6099c5c98b2d0352156c35388a08ab71b1c6d78c4a84cf03fc1808dfb1be6156c37a90470c760b2c21b847904b2055c0bd808b04ce) (ReplayFast.packedGroup 6 0x522758ceb101a239b27c0c2a51f0109be1e6826ea04f088c813467785ce45222aac3070aa9002e16c800b0a7e0b1c0ed46018c0219da204c32108112a6e1788a9a92db25bc20c896ca2bf0bc40a5514985e24522781c50f0c1d08c61588f0281f703ec118515d88fe120423d8a46a2b713b41ad41ed816207b2730c0bd0196031c0678e60a2b307640c3852ca2af035c06a8e54a2ab144c2644ca197a210645ec4c99993210646505153883228220dac1b50a79454610a8b42a29f085c10c8b10a29b31dc20f8c9a8e0f0154383401d803a004c050514b88ea10928a4c2f5168104261808108a28f117437b514585ce052a87ad0f51345450e275855684630f741184b03842e2c0a841c4e72106155a8a0c5db193d44f622e845908ae25b289cca3d0832291289bce5d1d1a035474b51358faa08643ee4d139a361064689412d897204b2896c54f06b5239e04988e6a127086410b87f690ef24dc43b4fbf89d6424a118c2311f7d44a622d845d08b225d288cc2cb07b1443e1e68c6c9bcb0bfc6f2510d87b617dc20b498788b6117422b8986a21330f449b8ca0a1fb13a41a94dd589d2375287dc2cb05820982492c2e705ca0ba449250f980c200f403c49bb812a024447545cb89da172a4dbc9b7137543de16982c504c1432e8658c9e8ef71dec77150f58432266a872c093122d437610a8ba0a193432486e50e388b6116464149bb937608544e750dd94e2085452c50d7897e12d42e550d59346085c4ce49b78432085c4db50cf88b6116422b8cdca197106464b50c98432085c52a50ab8a8a0bcc85550c1929e429449b487b8032003c08545af8b5e21ea32fc4710cbd42e618a8313149942be23886dd0c6d427e1148fa6a12b0a644fd8256a123002411c4f2988ea198a0bfc2d51e5205fa073c0e7050d423678d84c8a11713bc2e9508795422a4414c8ab28e6b1cd4613507d8022003c05d45558aaa3d8e2dc85d8848b09141218f62a0ef0a9c19d42398b3608e2838c5d720c708a413ac31904e93de624480b51ef108fe27385d2847b170c7e7414d827208f411f814ca0a30c9410e8dfaa04304d430f4267863e099a7f0c2fd1c6b0c8c71a46d984521b627e2c2fd1c0d092617182489f87175c30c4fb98b4218627dbc5e70be243b22ccc50f0b313ea651389c5035208540f78a329f4f06a4175864e9ef315746ff4f39897e421a24ac49508a52ec65d88dcc9e670a646eb45ff803e006c2ff46d985da1b644a74f1b803e006c05c4f138bda419a787c317218116762ce83dd047137ee159833a994b154c3f585d898c332946fd8c609dff08dc1464ecd8cae292a0efc61f03be1882737c53f0b4218ca39ac29918c5168e2d187349c9f17d430f46478c8e234a46bc8d7184d38d6154833a9c0f11c48644dff87260f141dc46d981de1b626fdc299184927ee35289fa9b2319142ac820e9aa7164c3034d2f88ce0eaa65dc53f22092f8617e8636979b16e427f4bb98a0a13225c9c5bb0c41197e2dd84fe847f090c11f865f038d08f6175823c96b7164c8918606848309040e34b0ba04224da4fdc6ef12ad27662ac858493270a6463242bd8622255a129c30f12ad06ee0dd8252847b1a6434f82530d920af411e81c69323010c272819093071a94366497ba14a1b32356c5f5023a1ab24b0c57d0c3d16fe2df8620929f0bb423180ef029124de18c8d90924312d42e648f180963e9a13ac111090e09d4871815c91af30a432b8bf49143024c2fc46d98db2092243dc5bf099117e623482f50bf219aa3f5c1db03ae010c7e145ab803e005404f40418086010412c45a7a14a2afa252c5ab094a169a062cef11d2e031479b47e78b7a06523bdcedb04d23b323b2c017001e028238dc48d0642057237dd0a50e6d1b36190877a8d8b0db469746759a9e18c46a34671861e0cd2015c02b1f51175627284e104bd00ae2ea8221005517567d482ad0ba9182e288860a8c8f21f432b88d68c0305dc0ba8206824f082c09382068bff02ec8964069839601a410245d59f5200ac218c2f70ce1095e18c8dcc8397082c102850d1235054618190ee80fb01f468e40bd9f6e39bc06280cd1dcd01f60e58d1e805738d40a8807d04ae00ac879853f0dd6054405e8ba3167a325463f845f012a2834645863f07df442c1d5425782a201f412b42b9865643da139c25909de0972137c3c5079632ea12bc151194e02f459e8ba31dfe31fa113c2691cb107be18f80b50aba12241e283930ce9072e32b8ca4820737ec0818ba283932dd432b8b7682f7096c2758f1a82a3058c015c02b1219040e10b8215167900ae081817b00560c0c0a886eb0bb214fc0e4864682f700ac18181510dd6176431b853f086e040c0e4817b0be615cc33341c985e2024410a81a91306069e6c481c882f7040c0a8802b060618dc22a85d90a7e02f45bb831f02f61a9c789417b817a2d44049869307562d6a081c15100560c0c31b84550bb214fc37580bd16162ee404889830d3e1af41d58bc4805700ac139802b132202f449082f3126e06a410a810313260c9c47881a703de1b146d78970820700ac49b831f017a24840d4821511e2099c35586cf04de25ea015cf330272054405e8103194e2e8c59e862305e6362c048821503521a6434f86c9038e05ec12f81cb04b60b046528d8b0d321b340d4821510fe))) (q (q (ReplayFast.packedGroup 6 0x2ee41fb4283800213345dc83f71a760004266853f1772416c3a9872d1a4e07346c98f8909de08ec6a783e50cea1292135c03109ea00042668bb904d61cec39c905b0da60a0c1bb821b050a34ec6a7872d07d6349c1498d2c850b0ddc82d8001099a2ee41428d311bba37b439683eb1aba368c149c1cd22e90a16000855920b612ac1bb84cd17720a4c27b828505a913de6ee8d870e5a019c7bd8d5c895713345dc82db05a2078410782d51bba1cb47188d5c852713346f6829303c20b521bbc62b0c4e4552149ce2f1b3e1cb40338f7b1af50a1631386290c622bec2ae8ada85072ee469b821b0e8a376a135c001099a44ea127d05b0e76351210dc4450896144c336806d05020a0c89f4197800a000428a853f032d079e7748da2832f08444ec400189ca0004722814f0afe35c46fe80d1031300c46a140018c5a18ac21e86270c52112c0b980010a16132427584ef1c52394402983d1030f0fe41f28ae515ce19545704053a0e63962000c0010afe38a472684f50062351c0168e291772014c728906f052636e2029d08120823c1a018c38721f100060c380530002450c7004001800239340a78fbf1af203446a540019772332c39d874120b63f7c8a18001005a00c46a381e71ae900068a18bb90002063c27790811ca100065dc803d0086351c0008d74830f2ee416d82d102e638a47168df509d63ba46ee820703ca19f45398055070e34ea029cbb902e6014c39084eb1dd20482029c4e5177218b422782dd088a10f4314817300a63814700814f09d6358c77485990062376c706864315f21864135861e80a71cec82d8bb900a639340a78d7900621ba484090b080a713d431682db089e18ac16e82c9088a10f40b980530a1e166487684ef03b639440f382891a8d014e39e86d503720b6c16886270c52061c10380531bde07945418a810cae086a0c3c2db0c560b2422282d1089605cc1cd85130cda01b477490ed03120dac0ed8601023e105a029c2db05a2081c2728bb90c52014c3218ac715f20e1c30f83771a65014e3149098800b2ee431682db089e18ac16e844505a210f431481731c421394719824f000a38dc27581cf21da3ba42cc8df909e6142c6f082071c8238ec0f28ccb150629cc39c835d0da629ec2ed8196800b093c71084e51c6613445dc853f000a38ec6a2873b20b61cb480f8d6c800b093c0b9862b0c5a142c264818709ca38cc2558e3d1c422ee4251873b0e82416c7ef83eb1b62001427c84f71bc239041428dc500a604bc69f40059c7a388482d8e3309a20cf421e862708960fe484083e5000a0d1c5728a8f0a82168a255c4e51c663884316862b02e613bc83784c91b6213cc149424f9c42139471984d1177205cc1278d6d228638dc396905b0e7612ac71e84ef1dd235646f051438c5a189c8a144ab9c420e9431885a11c4210f4313844b07f20f9466e424f89ca38cc7108bb900863e240c7823b09de38f48be824f1b62060626883eb0302416c25583f6a2fb010c0c78f8905920b5c8be82728a93152439641cf8c5a189c27581cf0aad460606a8df4a2ff39440a78d7aa2fb03fc051472d80621cb28bdc39d073e355e6dc814f1aad4556277906f04a20a6c2e94fd99f1e3f6269acd35014544ee5dc85169fb33f6455c50bd958e0f4457a4fd99566195455b4047808e3f62858ce5320de36ea5dcc36d177243e48584bb986fa13945dc8e2506da1cca858cbb906da1ccc69d4bb986e613941ba8d4306da43e2272c17309ca2ee272cc5791cb1014e0298086a11735ec7ab8d9e9e47382425190bd0e7507461df851300da074276cc02d1db13ba6316862b22a9399606b8dfc8c0b18ac31485110c090dde1bb862d089e0b74222843d02e639946f7859909de37b476dcf011a5539961bb84d1005a18ac31384f722760a4c39d8da320b6093c732908107c2422c6f6422d8c5618a41164e6589a20ddc858474589f201543a28df484d71344315862704a213bc2e983e1069a41041354e598c5a0b6c16886290a161d64102856c977318b43158bb89c63010c7914d6f8c5a113c16e8445087a1664718472d874a0d2a043c377010d1c9e31686290a1615b228cc62d0c5605cc27884c889ab13541f2839d068d0486316862b02e6146426484f30a161cb40908e2c8e4339346658e288a3313ac277851909f21c9c6f64519a1121dcc728405987a215d4051851900b21d7473140598a32028c2b883d10e4235bc73284cd20e6016472c4d6f87a21d72390c57907a21d7472d4519814615d42b8857907a214643908ee91db63bac1be84971ab21cfc2cb850b06c6100c2134721814615d41e887210a161d6c1b18017001e123c209837d1ae235bc1ba8ef506aa0d5c1f88eb189da45ba390c519014615d42b883d101961c843ac8ebc8e43032c03784970eb2142c1b18eb11d76100c3908d588a330f44839405989f2146439c86d300b21d6472a5179855e41fa8bbc6111f0545d61278f88807713e401d50ef860611b4877418589ba06121f4c3e9151d1d260e68cb08abf0e9401887490abd45ce16082c3053e0da4145434f88d61d841fc4185830a0d3a8b8c3690bea19b2814c2f9205113ee17e85d883ff13ec0ff516f88d6408a8b6c2b3032945ae8129169a14a05728b3c22f05463f3a8b2c32d208d458e2828362a2c302dc868514985da) (ReplayFast.packedGroup 6 0xe0c0028d27053a0e8c56840318a7e000428c84f1177218b422782dd088a10f40b980310e661d242929059000a3ba42cc80d31ae235746bf87071ac900c60008519177200b428085070a4a148c65e82db05a2081c3148a73158e035c2ae8e04800b0004278804b087a112c692400180621394002806f03a20002018c03d09ca00140008bb900623994266804f1bea377402a803b0c9607843938e2c809f000401e8bb9000a13940188e651db2416c39d8120806300c42728005000203340698d951c6235c2018c03d000a00045dc862d0c5213340278ddd1ab200ec39c81e10da600c41d18d691b2638c425a8d8f1a6215b4716404f9772001401e80011e023b6201ec005000200c401e8e29073e35d406b8e011c6203346cc403d806213940028001177218ac0b9814f09d6073c8a190ed1dd2142c01e839f1ae235e46b18d5d09a210ca01ec17309d63ba40e784e5000a2ee471280f91bea377402a867c8063001403784e500020efc1c88bb9157500162728004805b0efc2c640058002001401680311a8e34ec0a781251a4e13d41b8403180020b5c2258173007a018403f80f9024a00c46ba804f1b3201440678e0080a301fc07c8125006235d40b9862b0c5a393428584c909de39442688061007a00045dc81f9039a379c0c580a300a208ec07f818122f500c603f80f9024a05cc315862d1c9a142c26484ef1ca20f940188001073e2b2a092c0010c5a18ac0b9814f09d61324279850b06e235e207cc62d0c5605cc7148e2d09d603a628584c880ff000403f8e29029e073c8c08d6880ff13d40008bb909a2145c39d905b0e561ba403f917f20de355a03fcbb909ea000426885170e76416c1f583e5068e04bc8bd4031887a112c14d906f07f100b600280011c8a053c0e78d7101aa37f2002c001177218b43158173000a00b40188e251c8e142c26484ef1c92135437e868d025204bc09a8dc71b6a385c12380f4806300c471681730c5618b428584c909de38bc5dc843d08960fe403f8ddd026a383c8478dc3024a383c16482d71b5a09cc12383e880ff00043a887091bea033c6c7403180020184168843d05ae112c0b9839d0062144c3368ee909de0fe407481f91ca60f941b58cdb00fe366a074c17300623ba4277800101d238247298709019e367a074c17300623ba4277844b087a0fe4000839d07ca2b2a03fc44508960a042f14031977200c46f58129026a372c8478e1a806300041ce84cd0c5a18ac0b9850b099213bc02880311bd901460b9862b0c5a142c26484ef09f2014414b862115a101460b9862b0c5a142c26484ef00022ee402890431e1901465dc803520862ee41a383e51b7a04cc1bb402d800a14fc00083bf177218b431581731a86352c69d850b099213bc6a7802d21121cec82d84d4805b350c27c8d3300da07e42c64005800200b46a18d3b09ea001469b805106e2349a028c0011a762ee46c984ef02da353a002c0010ab214fc002404f80fe3d7c01180f9025203a2016c02d09ea1334000852f17720144277813d009e38bc6a2873b0e7219ec3aa81871b1e38c46b483a30c62151a0c3c3b30ac207840f5839b1bb9013e5dc805109de00b427a804f177200040b6839d099a00f416b867b20b6163c39586e9037235ec6de818b026634d20b6c24f09a904f62ac853f077e161a028c02d007a00042ac853f077e063c80f803d031e06e42668001177201446b483a31a8a1d1c2c74051807a063c0dc84f5099a00045dc839d0b1e19ec027c73b211100b601e80010a5e14fc5dc8e2509ae0e740168dfd009e063c6c981b90a9235c2027c4ef1c920004712839d006310f4313844b07f20f943188cdc805b15640008005877e08442c34001800a00c400084e503110006027803109ca38940028001005a135c2728bb900a2378c02a90c509b619e4724905b09de41bc396813d1b263b1a028c4e5177205cc1cd8ee903ee13bc6ca8e4900a2136a027c4e50062013c7238e25005a001400084d717720b6c1688dfd0abe35c40b6839b00da3d5c105416d9bfa391c6f184fd03ca1c12027c03109ca389400280010c5a18ac21e8627089605cc28584c909de39241fc83e50c622b92018c00500022ee431682c905a2189c31484cd032e013c71680310a1615e469d80530ada0f440f08fd900760cec10d8ddc809f065c002804f0c5a18ac0b980311a96142c264805309de0f446a7843d0c4e18a42258186810f2b9432a8ae68077015401d404f832e00140278579177218b43158173010e13bc83784c91b7613cc1fa40879db6394a027c197000a2ee4316862b02e6021c27984c909de079c0b6905b009e128a0b6cbb902d9079e0168f22810f00042668bb9208600042668bb904d6146c027c7411fbe2ee400084cd0e5a00b469586e9218a032c04381e7009e422a135c62d0c5605cc702850b1a5613242778e08832f001400084cd177213d40cb803104d637d469b802d050a146c82d87411fbe0a2437490c503ce3822135c005032e09ac01884f500020a0c142905b052600042668bb902e60ddc28d87390e821b4c7ef83f71c5e13bc7748d6f216e37721fbc4cd17721cb45dc802d0dd24314043805103ce35ec7188d9e83cf05cc277906f03cd0dde7078e1d0dd241bc6d44293800a00040cb826b0b42145431386310c422bda142c4f5099a)) (q (ReplayFast.packedGroup 6 0x9b213ac5db04e9027e3da878b002a05cc00f84912202207c78d809f10d602c40498eaf1d5a090c75a45cd8b3217342ef81650ef9177e17785df0cae05943d045df86260fac2ef8299066a1bbc3528dcd02ca1e522efc1650f1117362cc86570bbe0c4c2e645df8fa212441f591010bbe0c3c188881c8bbf0bbc1f585df0d121bc419a82990f61177e6ec87ba8b9b17346ec87e08b9b166417786990d121a943788dcd0cae0cd414c85fd07d621522ccc029109605940b48787106e16646ec883a8b331eb418985988b930f446fb45a78abe1fba014c1650051168e09d848b0b4504961e884a080531e942d38029024916a64fd8dcc824b049400a801f013e1e0418985a90b92255c3ea45c986261bbc37886a50d1237340d988988b530c4c171817702e643a418381d50b76084419a86ef0de21a943448dcd129e22aa092c1690f160bb409282ab081f213c18c826d90de2ec443541258f16005400d801f017621bc059809f10d6024c75a40298f4a169c092816900520fac106826d0bc60a6418985a884db04841f58169052e1a9c34485df027b197c2bd8b92805304942d390e102d205d40bb813d081e123419085c90f161ff442782ed012200a434c86a50ee21c6c366826704da02a46c8881e8b93103c17182990ff61e2404880290d321a9401d885480530a5c00a85df028e03ac014440f910e0a64433413d802a05a414b817502f20a2c086812300521e043ee87f30faa1f8c189848d22d21cda092c5a70582381c2e4830d02d217dc09081250b9a2d2443741258036007c05d846d05824174703830d052e169c171829921c218042078329024a1e5445588b9100620942318625012206a40a64125824a1e843cc87850f221e6c22f813c824b2ec4092889c881f103c3c48bb110a518062608175098e084484983290412183c2b7861e8bfb373445c45f78582381c26380210b920f7c23682cf0c4e131400f849d1e61178e43b884e8b930b04703829702ea05a420085df0d321a942e445df8b9a0a643c4894f10b117363c5894f10e517260ba8297080205a418685a90532373443745a99b9a2152200c11d0801169e0b2878702d220dc3d683130b4e16662cc86988b4f06cc41d45a387263f9a1ffc5bb204500a6236865f0b760ffc31083fd00521d822ccc6a51b9a20fa2c8c4931e25163e09f8627061240da2b0c4912201157e32b87f28a931204246848b1a09151e160828a8a8317ac2f291270cbd14be14c90628a37152c28d866f086e110c82e82c50a79146e16082cd20ba10ec29e45199b92001a28ac5fd0865141e14c86d88a0315ac32940bd817a39848ab8e7501a23ae227bc0950126249a27ac1cb09e3005c007809e89cb05b4399823089b7188c2308668830306041c7442b88561a62267cdcd0792343a255c217206512961c983c52145128e0868158889f1384830413d827604f2225c5fd0bee1322222c48103d9069e04881a7224110ce249863a832711b424784a10cbe16ec8b790cd0092064a215c6a50c7d0fd6248846d0c720fd43374425a2c218fa207c855115622bc3df8795218220fa204c07700ea008a1fbc637086e10fc31c9037057d0fd6284842b20b90fae2f7896887d3019c1b240e98a6203a21d9cf0b03ea174a1d1c0d9202e052a1cdc52b0c310dde703865f05860b0420790470ace449a038c5ef00e10dc60228dd506b613b421243478a66020c1cb42dd86ce12f41cb42d7892617b431d429d8c5610f4313844b0b9a173c27683fa8003000416d82c903aa1aec135425985a60b1412c429b99de19646404293892218ea144c327208d0a162d386cc84d70b6c135428387264342140c2b320fd09ce7e4863884d700040eb42518a86057a07cc21d01f1091e17b824683130aac0c44197865a065a127c2c50be5091e157833a843718fc1c980b707864342100c6a503d907e600086a083ef0c1c2a985d883d70c1c86941e78352074605b8f08839f11c40d2c5532209065e2b5820a831f0c9c106418b8612055a0c4c22f065608020c3c52b0b19061609a81948307024c75c41819bfe1c3434c416d8b8636320a7c32b1f0104f61c983c5081104ce10e904e824b2d244a7412188da1d0a07cc3251e2d01fe2368051891e1282027cfe90bbd012e01b8184808f0bdc8bc403b81661b32018c093217500b601c8e10800b17248b3400387f6437c1fe40018002000c1f09058800700c4002800309ca38ca001c031000a000428c80030a1638ea001c005006200b4709800111e208ec5dc80031bf2128c39f81a52165000e0028031007641bc6d8800111e208ec65881b917721d240c18d6d1c6e13346a2873b0cf61a2c2c78093000500ee0188005000214642798bb91c7a1dcc002803100021464478823b1c7a133c39d87530b5216442878e40805b000447884f1087a112c128802c806300ec00088f10062416431386290b862bc401ecaf90caa2bda01dc00107a21cca018c00109e210f4225802d0002416400088f105920b5c7e7402d808e0ff482c400580760014000802d0e92060c6a380d31ae900b6016800501ae38040a780d31ac500b60028d471a6e053c06a8d26800b14fc0028031005900ee000838321f100c6000853f000a0efc28c85010b110016272800120b21d24399803111e213c4316844f05ba111421e81730b32) (ReplayFast.packedGroup 6 0x428c347463582ca05a43c6407d80fa18d432d86591a4518d603e8cab0caa32b2300c1ab043e1faa2fbc33f068219a22d7c3930b5741ec0af458f9622196457f41ef835208540f7454188ce1bda28cc215035236dc6c08674899306c404443d9859640e200ac01507b10dde00a8376898f005430044c5802a1502260c0150a31102600a840881d30054074444b802a112a1fac01507e912ee00a90ae888f0054794440f802a16ba19cc0151f6d0bee00a8dc8857f005415f426d802a43b2133c0151ad5074600a8d84834700548984179802a449a0bbc015224905d600a86dc82cf005431e410b802a198a05cc0150991008e00a802280530b0c31a859e804315740f34015805200540bc87dc802b1fbc00a802102ce09b200fc2e30b55006e04b8de9157d005600f801b002a088401481a30215007e00d801f002a087c11087fd10de221c05c887d05f6362c34c86a500761ed205cc015044217dc00dc01b0029007e00a80b9003705dc0ba856b065a083c00d801f017502e600a80290442220c05c8266802b00a400a81798fde196c0d187e8802b005411187dc821702e43234015802a00a43f7840f02d2089200ac2250672131426084bb002a131c00f810b02f2027484681d10e02163a0e8c225067205e42238667098e12ec26284c1211a005400f810b013a08440e887a7016238ac6a841d18ab206a4382877d03a21e52382c0910b1f163c6a8412588d6049217dc1650f15059e0b3840f021704fc17d8178817302e408588868dfb0e3c8908b548a63162c298858c846b08d488346f58bd208dc14746d9894204c438943d988e216ec32f854f0a9618dc30c82c30a460f6426445bf8a4e16fa209c465072610d2041c08308251b5610f90348d5b0c248a546a18b86065427245419f160aac2f785630ace16bc30d43778a8216ec1bb418b8792062a26ac36f09a90146235805088030aac20043ff88e20ffa346c2f91eb5140619685008cfb11ac86640058606001233dc4e122ed184e166861284d70b241354679870e1d720a6c2f1029919d61798dae83d30c5c0f4423d856208f2325c2ab1c9d184e16d8e0a8c03124c22586388bff08dc2cf4231842a157a0b6c231196205b20bcc17702f218a419382de8bfb0cb416f45ab86263ccc49b4249853208a4124458f8b1e02d405987a88b1f209405887be83bb024c2af4173879240ca014c029060e05dc0b9855303ba43cc2d5438d842e157a014c015003e0284014420182620fea0c5c215016a451a014c6270316080401482fd066e40dc21f91050afe088478d838c805300a40b5818b044a00a42c7832d0bf9178e2408d5a86530bb41c74201831604d40378211005204bc19480270f021fa43f087d908ba0bb41e682008317062c09781350652008489a81730faa1f843ec80951daa3b041218ee2865305e40b98f4683170084014818b08ea05aa0c5c02100520ca40c5816a86530ca42f145fd8fd217de3ee86590fe5178e010913502ea04c409187db0faa1f8404a877a86530084014816b0052163c1948f1b017a0efc01090c90faa1fa43d287d70fc202542af45df812a444a2e6c3df1e6100a601487ec8b4f1bd40d945998ae215fc1044029a1de00a22afc4450162150a145c2ab0d59099e0d188d2837f440c25041a38fda06fc01482b10982006c2d385ed0346187a12dc1dd0afe0752100c201205e052a100c091100106fe260801b06d506ee10086988217195444140b98cb61964470402788ea062a010c02700421fb4160817902e60abc12d85bd064e1fcc3f78169051500862af8027064e1fcc014828b004e008419287a90f4e1eb40d482eb06461ec41868229064e1f44312816902c61f1c3be81390d2e4482010c027064e1fcc01383250036007c05c813b06460c34010810b02c606fc4308267045218943538fa7101d042e09d8021004e0c9400d801f01720c8c00a8163013a06fc08587fb03761e220dfc015003e02743fc87870377085405890548217189409d8229037e009c191830d0b9a3e9c7e285988043009c192801f0c4a0c8c1868015004205cc3fb88311032207417582290bbe3f140b1882902161e1404e8737012203bc0dd45df864a20ba2e6c8631022427c42541bb8d323afc0dd8ec08b33009c1928327102a1fe43d387f7100e1e0c832894e8abf203c013832706460c94186884911be1f2c430882f0c4a04ec1148fa7037f1a9c133402782d206fc01386290b32157c4674599804e06fc31388da8abf195446f41bf804e06fc01486270c521fbc207c7f3051719543f441bf804e0b240df4027802a05dc00d8179003e0a2c17e858f004e0b7a145c28b0faa05a417d87810fde1fa4234911d0d321a943d2848103da17fc3eb428b82ee05e416f80150036007c09f8027813a009a136c2f9002a05dc0b9801f04463ef204fc48f051500a61368029013e0aac2078219042e1f543eb86e50abd103e13685cd00510a2e23583d72046184c20b402980521fba136c02904da05a4441426d82d2027c41b82ef02ca0aac3c5840f0f69027e0b487dd013e00a413687ee813f00a43f78029013e03ac0b48165024617340ba817911061e2c3da90250d321a944378dcd04ae0c34145884e813f05a401487ef013e1f74136c2170fae15842af409f8b320bbc2e681650f161ed404f88870642))))) (q (q (q (ReplayFast.packedGroup 6 0x146a1dec0310f9222cc01883bd10fe0c4c1c084690c4604e41a0833f091619a425386a70c7e20b4468832d00620834463811121e2217a1dec38108d2188c09c803106820cfc468818f118e1f2424386690d4e22cc49b863f10be43c441643ad87020cf41a080ef07d90e0622d803111a200c422d83ad070223621d6c33f068200c422d87c902760ef445f83ad11aa1184463848709b61a9c20d88930a5601c42ca44618062116c1de88bf075a235423086230f920e043ae88d8870300c422d83ad11aa0e04018845b02c61e721d6c03108b61f241de88bf0f3a228c3a38499118e119446c8b4521e60eb42d685b90d4a03a47c58595926e217a232c03108b60ef445f87c90e8e228c3ce8465075912661de874708b600c445187c9117e1e741d6846511b21d5c0d1446582760d0419f86250d1d0eb6879853f168a168419e8341067e1c0c38b83ad07da022c0758026877b00c422d87c908b600c4459845b0062126446a813b0062228c23283c50c7906be83c83bc835b06bc0d68f30893300c422d911b0f39116e24c845b0f2e126c3bf813b0c79102e08889370cca102a22dc7070b2a116c32c878c88b71c1c2ca845b02c6196443a841f10d1116e2ca87270e0e116c2ca872b0e5b0d740d1472b9186115c45b847f0c4a0f2439585f70e1e1d4405987ce8e5704ec3e745958b2a058c44488bb07921cb22cac45b0e0e1cec2ca878b168a43cc3c484e70b5a03a47c5874509361e14395885a8f0b04ec22b863c8e8b22c420c88ac8b2b0c2423a813f092643cc2ca835d0a9605e45a2810b07b63c2c20b83470e89165687984930a96153c5a2844b0866142c07483670b2a42123a2c123004d174627385d08e77238c46184190e8a2372383c45b0e0e446c0b188850e761f3a3a2c8cb0ee61dea393c1630cb22202383c163110222941e6870688b7116c0b187450276196c3c287268f1f18fc410478d82c61e1a3c5c8c9083223023c4c7c508321f0a3c3c879083221d23c2c3cd10d91e0e0d185f120351e0601d88b28efb122445945158ace14523bdc8cb031e22123b9c4930062235419f910105ae22dc41987050ab21f3c23e80b7077a41e40af475d8276124c018833f22020b5c459882d0ab2122c05b85f70e1e0ef21dac33f08fa0ed2290c4810a4211123abc56705ad1d4e1e1873c8ea30cfc23e83b68e930acc6b944658062116c23288a28e8f00c43a388bf08be228a3a3c45708b2227a39dc313116e0f2439d474582c6196c3db471b8432007a356c65b0cb2238a1c0c65710fd0dc6184847506e2009c02481b706b613a43564031806205a43db803102d21c6c444838110d221c41e3873d0ac2208239ec31d09611c9e438863d86820cfc39380b309160aec31e471b80620e040b4886910da0f2c0b480310f6e1c6c43844ad867a0d0419f8139012612b2395c3190e4d1c6e19087268e2716b41334031870200c4445889b0f7a0f1c39547078f9a1cac45a463586c60d9425a800f06ad00c60b2803087830d5c33e40318782124488083810061145e1b187750e0100c6382851700620f2c3bf87270f2d145e44685170f1d16ae31a87b887830e04383871b0e7a1c4c1c0834f112a1f3445a83c10b550d3e23584a1088216ec32f834f214e0ff238dc3bf0e7a1c4c1c0871b0b570c542d580310e4e1e5c18a8727223622d238dc71b0efe446c3e6473d87021cf42d5c8970f72223418a80b3078a16aa39ec3cb0e5a0c5432b873b8f9e1c9c45b472d8fa622ec395c3130e4d1c8628782628e271c4c18a87210f860e0444783cb115a1c9e05985aa8e431c4c0b2845f0682189419f87210276123434086690d4e1a640d9803b0f2d1c861c0877f0e3700c43dc471387021c1e44b816500621e8a382c31106261eaa018c3cb00611c062b382928dbb12dc1cb468f891a1a02323c35321fa13b427f463590462234258c0b70b550fd616782c707e90e061c084b10c69145e1e28030896312c41c087bd0a2e00c231ac1650efd177635e83ac8a2f0f143e044b182d21edc1c0c3d1070212c428b81210db9145e1c085dd02420efc28b80b30162226c4138031065a1e5c18483f48a2f0c4c2d5889b0a2e00c619e833f0366119c01845ab867e122c2d545dd896222ec189848b096202cc6e686ab20ae177445444b18c6a123419f8647077e226c05984b08c8f18d424683210c4a04ec323889b1b9a1a9c2fb816508c61e4a323c3810c6a11b444f88a50b761b640ca4635891a18941c0813b06820cfc87086350166201428b84671ba6447231ac48d0c4a04ec36686a70d5617dc82b84670a2e177619f83c5076d145e0b2879689630edc38a86af0d9912b67f183a6894f04ec1a0833f086a1abc0ae43818d1e18d40b283810626188c09d8341067e129c34086690d321a9c25683131bb2373444d44ad9b9a1e5a253c46908ca1e4a1c0c48b091a22ec243848d09160db424b84b1067a12b425388b5084e1c7436187570e821774458820d0bda0cb41a1882701623d041c085171e8918d632384610c4604ec1a0833f02d218d438086810d3237644364701891621c2323c64702d221d2323c46b0c8e0f4425084910dbb05a4444464786421234311813b06820cfc0b488710c6a11a4323468f916e05940b4879f110a0c4c1738bb1114d198e1738bb08c8f10d43578dcc8c7b) (q (ReplayFast.packedGroup 6 0x12b615981630e5612b45ea8ce113122db42ae8d890c7912b639384ad0bba16542af85f712691cae17c82230be61cac5ea8ce11312290c68c90651bb11cae395865519c91cae1e68655148e26345ed8093016217da393c727012a024c48f4727969e02444b74719993a2e8463e83cd1416120422280b10d56415c644871787260eda383c2970c3d150e1e280b30a851c1605a83c5042e1bd604985f68dab29141898a451b9a33f2356ca471b9a33fa2d7c0b3078a16ba283c3150626291a00dc3130a0d003600d800c8c9b006c326461d80361872350c9d717622f0a34ec1b30d3e1a1c0498217207e33f2347c3d10e8519d6189831113ad19a629f83aa86830be41a0466593ae40fc5184641891602cc0c0418787a2061a31ec215035219d22fbd0190cd5177605880b31785171684b80da8a87150c36645ab8a1e373a288c511095d16561e483cd199d15766c58dd9169d14de32a8d1a8a43088c1234511865a15ac10f903d03560e2c64f85110bde389a283c30f13f1136e10c90dc895f195432d8ca2895b23bc4eb89c3031628c224cc48b19f5116e53d821514c510d64e1821513ad102e23a81a487ef088c6fd43b588fe0f0c1c9863f016e157486843ad864e15ac110838b1f1637ec2f58381858a389a093c1ab065a15ac10f838b207a049c2cd851104da1b52073c56b0d6a0cb410f903d1be20e2c31482f901ce1b921a0c2231c690cfe15985f285770f6c05c41ff89260b04163866f225e131a038c49307ae11c431384ff20ba171416082c7098e14dc337401b803607fc1c0845d027201c424d863c80e301c43e641ff80e222d20d7c47102ea13fa038c1af00e207fc1d688e30c460e0400d845d02720d0419f82b3076a205c6c582bb0d310ed61c0801b08ba04e41a0833f0d1a1f4c2908834875b07fc00d807107020d0419f865522560ed435386a305664484409868d0f9e111441942bb85761a020ffc0711f8a06bc0ff86a3076a1a7438c845b075a0cf442643ad918a0e0400d845d075a107c2d0916d112d0ed61c0801b08ba04e41a0833f0c4a11fc21a41ff80e23f141c081ff113e2afc4048e190652210a0ffc1af0702253c0ff884d0d6e22a455f8553102d0aee24087d283ff0e0400d845d08fe18944a780711f8a126c24c84ad067a20f2038c1af00e20e0400d845d02720d0419f88890c4a11fc32a8681110a1a640ff8787070211c40f5886d157e1ffa0ffc3810036117419f834102721a0434c81ff0702006c22e86eb07fe20e4075914883ff21d44a7833d107106be038801b035e11ec24087b7031e1f120d7c1af00e216540ff82bb0c4601c4201818f0ef60ddc1fb887483ff01c432081af0b2a188c32e87770eaa006c2d583b503fe1edc3e78fc50f110ed61c0887909b6232c3538fc502a21a2428341ff803612bc49b840b09361aac39e905703fe0ed22d5c01b10e222dc7e287448b2b0e0400d845d02720d0419f84350d5e16540c7820d0f6e21c4196878e8b2b0e0409c801b08ba0cfc1a084350d5e136c49b87c1079212b43de44db8f8a095c458440b803611ec1a0840a835f06bc1dec2ab0bde3e2c195838b0ace158c26d83bd0171141e45e894f1089136e293861e877b1bd44c78efe835f0e0403881af0c46006c22e813910a2063c42e885708f617dc387849b0ea202cc3d941af803606bc4288865031e3f1442e841910b506be19f85ef05723e2c7c684790ab20ef425888b7071620cc31f80b7035d12c62f782b90882129c7c68f8b0ace158c0bc8bcd0171129e11b87de877b1edc3e791050ae63f82038c01b0cb201c418987d3061e0c4c3d985ef07161c12038c01b0cb201c43fa433d8b621adc2de82b102f217c430d407180e20cf400d865b0cb20ef41fbc20d065a17b41c0801b08ba05441fb894f0936107c34e85ab0e3214ac7dc83ac87ef006c42087af103620f41e184b0867b006c32d87730d5901c600d865b067a01c44618419119501c619e801b0cb20e0422e845b00e2126c24c83f7117a202c4a781f70d3a168438c83ac87ef006c20e8419111e202429585531b4220ac3c484b10e89054631381510d6e0c0c2de8439086e153c2a583f7057e0b2c2cf863b0ace05e224cc01b093222f4421841d056216f40ca888e8933006c20c841f108a224415887e680e31f9400d841d0832223c295807110b6126434c86a5126e1e2224cc01b22420e0222dc01b118a1064466433d8036196432d838108ba0cf419f849911c611c432f81eb0a7e22a440b809708b62afa24cc3770036196c3f8446585621a8222dc5dd0d3d0ef600d83bd041a0b0419687731c0e1f0c41588ad0ea6227a1dec8c511c6197c00a854f0a9600c62f885e70171006e01883810036119c451401b80620cfc1a0801b11b218941c08139077a10d435787810f910ef6018801b0efa236200dc031077a22fc00d88c70702106c46888930f9200ac423852b218201c442f43bd80620ef446a837711a1006e22d8493006218e421982c1064e0cb443f882d0036158c232401b80620ef446a88a30bb20e0401883bd11aa14fc00d81f7101911960188465117e0e0422d84930c720c9c43f811710be10cc1de88d50b42141c423856702ed1196018845b092618e416782c108660ef446a83d708e244bc2b384ba88c314cc82e445b806217b446843ed8ac6) (ReplayFast.packedGroup 6 0x6063a986e713de28dc4ee83b905c611f405a818111e91b9e1e686e7072602cc1bf46e7982e315c3aa8bc88cc7085c3ae43b9879a27bc51b89ff0cc60b8c14c847d072602d410b83350dce0ee23a9ccd5189e2ef45158c0b0102085c3a94777872602dc1bf4773842e07723aecdd708891d5610b84450ea70b8c799472b8ea61cac5034753816602d44e74751892644023a3c44b08651d1603590668b2317b430c852b0b211cf618a830f14011cbe1e6896a8daf11f41c983c3076d1186230810a8573124c15c45918bda164436b84328e5702c45ce46fb882e1b5e08d875a8ca7326c5fd894f12cd0d661ac81d88bfb0d9c2e9c87b026d0d0e2e9861884073204049896281fb18a40d585fc81cb0c14011809901fa055a04dc5ed06be14ac04d812b0c3d026e2f684930c520c1409f86ad082e447c04d83db07ba02640ab80fd00463d340448343017e194c16f82030802039236ad0730801026e18280ff01f6026a356c4391f811a8629e80b88d03022488f839500610f3e1e783cd196d19d61ed84168ce70f3c887459f87b6167a08cc11b0231026e0ab80998132026a0eac1ab043e0752332c3c9079a31e2331ccd913b9192650986551421046608c80228c03294432a8a4e8a83088c283c32320ed1256575806503ee006c111855305fa38646fd82cd0fd511e618c845b85da2ec21d4c16300350d1e1a384948733175c1c5436985f60e2a15fc5711e5d0a2615f856705110a1637d803a8037019400d90e10c02116c1b482850432141c5a7891f1386198c5ac428594163224059828486d3116c032801b21c2180439380a30d42141c332867305ca0da45128ccf12de12346e680b30d4e1a9412886890dde0f1c39b83351966335c14b8ce30b7606521b4c62521c21c9c33986ad03662a6c34c86a50daa06cc34f86bd0d0e0a5c34c90e10e4e0da41cc852b032a2e4c30f85b90b560d6c2878e3e873311b4250847921de119c09c834f075214fc27f85b906a60e641e5867487330384779839906ea1a041f18cc28753119c1d58cb918221924679436983661a7c35e868708ce4384393846d077e0f4402c854101c202a401783a920ba0b041628369041d1ab6477854312f11a8663e8a0b1912150c65143a9877e14fc1d583a906ea32e2142cc7d1676257c5058285194519261e590b488b7019400d90e10c021c9c051856108b600bc05f8eb30c92048233ac3c519711926870846d00b215fc324905c8ce72d3c4e1854316b119966728cff148e2dc404a83c51bbd182e04a85428c03059400d45e5860e381a00dc01b15d114de18385530c0207da28dc219099d006e00d816a849315ac28d9101086e0e2c2f585e50a6e05e45e6415f8aaa0afa00dc06508ea43cc0f5854f0a96182c32c815f0492086400d8ce50a0e291c2ae8cfe803708641c582fb057e006c6718cfd148a157604a84ce84932dc45b782bf0715057e2ca90f30a7e11d40f5845b005e19d42ae8e430d4219940af848104a20254672415f9c86068c5a285a121e6152c2a782bf0962159c31d847902be0944353808b012a1b5c0138c05189203ac1244665944a275c04a86650ce6444a350c67516e22c245ac89c3163a12c431f82e31e662caa305c06521e6152c2a7853f08ea07ac63e8b3b012a282c2408c891a7a02cc38186a50e1a00ec12b8dff194630dc2ac84c08a6f0afc8b245118d1206ca120c6c705c60c440d482411f4d026e04d802289b71a1c81f44ad85da0602032c06515d9116e26d86ac80cb01940b4845b00ca12b42b0865715dd12b6032845b191215846518a0b064205944af82f5176231f222dc4ad1562085c53d40658c16345430584ad0422144429b845b16da058c4c480651a32362c521872f12f5182e57584ad0a2214dc22d82110caa2bbc032c281058a0acc2b5838b00ca065a29bcae90caa144417c84ad04222bac15985f315dd14460b584ad0a222ac410c865b16d91446350813f03560c14288860b0cae3464314832d0a6d182e32d8510850f0a1c2cd860a8a231444350c6a109591ab6584821716751a8655882170cb62f5234ec2ed029507761e681dc8a6f049c16f44ad95da0566256816902b112be2788f5682b312b40ac8561095e195c6728165131a06cc34c86a50a0e1ab2257cca314160c8463e816512be0bd45d88c8882b312bc29b82e90cea0564350869d19c51a863508bb682b300bc33a872b159a0ba404981b30bee3ebc34c8689078a0f2c03786a50de228c465c833502b214ac14b810d0722065439dc1b7026d1cae01783bf0bee024c5664537895a059448544af895e257c5d08c7d1bb2024c34f8687207e3222257c165095b2ba432d84ad095e14dc3958b6d02c626246c586990d4a3454521872f0d9a0eb468c472f816633ea395c53705f20a0468a45378a6e058c39583c919fa1cac1e48655075a33fa395c72b13162dbc8a38a45016633f2395c655075a26345238b71012217dc0598cfe80cb3e2c39785eb00c914de17c828101ce14da2f7c4810e5510c610e82ad086112be64f8c9d095a31f4505851116760254257838b191217bc2678319186d14462888c9c8e5711f4518402f8bba00ba38cc1ed0c7b429489044ad8e3212b40b1863d17aa33844c48a43063a0bd45d88cfa8c7b338c1e68bd713160774522455d97ae2dbc52285e319c5))) (q (q (ReplayFast.packedGroup 6 0x12fc49047f18126024458b47ef952e195454a47ed883226123f4c545034d1f9e10a81a68fcb106460e461b8c36250a3f1c6590cb62f9a3f0c65917c91f7e32d8be28fbb10645e747db8cb630aa397c3c90e5d1f1e32d89948c3710644a041a78352069a2e1d147127508f615885c3047a459c30d86210466148c307429585860a523a9c7db0ea61f1a3edc36f06f20dec74d46d180920d5a2ecce3f22b5151e27391170aad142628480b8885b1f141b3424d8586151a120c24d098100c62a5854f02f200c43d5417587da1cdc0ba41478d12457c0a3842d048116ce3688f868933121c24c42fb87da0e2c8808437021506be1f687b30f02131c22585b3223105d61f681af02ea153c17d81788a2b14542ec47d98d5a03a482e47b387ae1eca3ebc99318510bee17d8f148fab35dc3218d7c8fa7120c88847d18ad60e2c2f58e2687fb11ac1fe47cf8a4e15442c645118a221bc21f4c3e906c509d611482748f9b05e482e47cb8bb614ba125c1ab064a088c17c81a50aa607dc21f824b0fd503ae07586a6885710ac55f4213842600823e4c46722891f1e80483751d450fa61f487c58a161f0e83982088f8304fc18280fc8f2317b414947878f22320239bc4b50ace13020cbc2210ad6065a37cccdb16a61cdc4b9417b9c3205ea286d11d16a9057e1f681eb03ee15540af84370f8106262ac821a829f3e2c0a7850d03110a963c3895a849f0be470f422f85fa440421b8368832f065c37c824e82f70c0c2de86b7054a08bc0bd4767932a19544cb40eb8d121d9c075436987da0da42a7905c8f8316b431d856701711b962b58f8b0dc9049e09380fc856f0adc1c747bfa1e611d45f084e70512068a3dec1f7034a0fb40bb84370ace199a3ddcbd917963f145eb47b9a28230ea3dbc65f002a153c2a581d0851b187c147828d0a46263a3dac5ad0c311ece238913300e11ec62388cbb1aa919162ac85650c891ebe3d78b430cb62df23d7c6590caa2d023d6cdb71a451916322840f1f851eae1ed87de8f531e8c32d89988f4f2dec32c8b3e8f4b2dec32a8b788f1b15a43c646498c92196432d8a528f47259432a89668f43178c493479f8cd62afc5be479d811609768858d3c81d70bd48b5866b01d6022c12e8e6f03b5086e240821a8d2f04e434b911c8f3723d451b818b13911e6618f8625213d1e5e8948fc522791e5604a88e688fb11f423f8a388a1b14344c742af85fa16f435b8e19048e0abc165817a8f1b14942c540239e9a008a3b9c78d1919104e3118412851312f4144473d85c61dca2f4c3130e7914de70c8536892b020c24a44a78bd2129a227c611089d0ece27683b2834f0bc40d344478612111a3c9c3110626276a2ecc3ed060617040bb84390bb2153c0bc844b1e411e4632d8cec8f1f0ba417389748f1b196c68343b987720b5a3c3cabf166d170618181770c6d16c66488655191d0ee63ab856307710e561ca8ba68863025410a903e872b19545d44385860605dc2ec421da2a22ea20dac5b10b8202e2099c395036903e649287731f25026e33b814a8107026c0418133043a0be407c85070cd904ce0b1907d095e10c4099426b8ac602e2041c787013609ac87f80830f1a00f42a99027070a16223c6c49707a616242a9803c8f17024c34e464d97ca19545f144ad894a1a7a1d2c77b178e02cc4ed404b874a012a135c09b05f21e1c041826b0be62be456c89b114fe0ed4568426b81360ab404d81630106156480e8ad91362243c5688a93016612b2125c26b05f2092c19d40ad9a12195468340ab815a02ac3264119882a04da026c1230252013408c4789a0ba176423891228f0b02d44d445ff897240ea26dcf371fde032c74b44b79fee3a8c0658f4288ef143c6a9408987b6022211ac3c9079a30020ebd073215a0a4208fc11f046902262fd85fe8107026c17c905101360be43c380830f120cec1668e191949020e3c3809b05f21e2419d82cb059a020c2938523011208f43c2854d205226440ed40898136020c295818f096d020e04d82f90f0e1e2419d82d1059e0b341658089031e187c19c85f10b0a076c0418477047a075a23bc61f092e11dc20844b7810e107c26d41d78f1616140ed81d70ada010c25b81908f17153419c840f0c311e26159809a8f0f088c04d47858062103c30d4133843a06ac17c90db02651dfe4da865513651b9e54186551501171e5da8655176516d65e8865517a5136e5638655158902260b1809a8047008c04c80888137026c55a86e7013619643bf84db03ee171c2da87810536265c68481b30d321a940408a508f030fb422580b90ace10ca26dc77f0cb6125c03e8ced132a124c88081b301262f8c34f821709b6341a3bfccd90efb196c57b46e78dce154c87981f28ef702d40588a348ee70bbc17689648dcf125c04d807d022e124c8808ab50cb6319c6158be305320b8c2c88a4e8137125c373809b0ebb125c7ec47558c9614ac36a418199061954642409b8302125c332816b0eae0b5c3aa85630bda124c05c83db01361bea3aac20d0926440405f872b0bda149c04d845107a6186430f8f4309da04d43a9c37d06e63a620c0c49703021b9e66c816a8cc730344f88b850ee625222c8c3130cc506067c8865b03010ee6207859083030b5c2b18559041a0c342f68757022e124c88081810b6202e429385c10c31) (ReplayFast.packedGroup 6 0x79c12480bf0062006c258837702be0b8c24b8563079203140b581a30bd6148c06f87070b21037e20c89f6818b02d410b8299003e19c437986870956037c045851900de0ffc87980c50afe3caa2b1c2170ac627d459485e3188d158e00f85ee83cf079c3be8ab4893717b430f41e78936020c88a82d70bda156415d861f052e43243c4856314e22ab40f38a588ac7196c171859115010aee16b85630eae124c295852705761bea24dc3bd03e6019420c849b0f561b941c591010bae110440a8817187a30c461a8b2718663e8404a83930b4242aa40ac789126e14bc353869314b22ab45558db7156d1eae40a87aa816f18fc3559057016d205e32d8aa4902b1e2449b86ab20ae20545388aad016e2aaa40ac65b003e085c54047ab954a196c54c467185c619c2332c6650cb60f0a3c4c9a30297196c4d940a78a7e1e2204bc2f108b2025c0a5869f0d7a1a8c09c80a68597083416587ab058217b416b87d90d5a16e431b40a7814e1bfa409c021034d1e064a7869d16c6025c66b40318eae083416582c10f5600c47b187808053110401440b7816e1b5a408c8f70caa23d23edc9550caa254a302c9130caa2442260c60519590cae3ed8bf684830cac1f6866f0482130421b854f09fd203e20c8ae4901b196457c43e38832316a139c29720e1069619382fd034a154c0fb84370f1209ca1e1cad307862b6a053c3e3014d202e6448419190d202618c83131875201e18385530f120bea402cc8718f630d464983931abd1bee2f686fb05ad200e3ef8ce28f8f1f1c4b1460588061ee2212c48b084908768a7821c850f181414346d988d61b62400c2fd20fd05b6201816c8933120424c4737897a1cda3d5c5e70f550a2625a82888fff03ac5c14159847605623fec3071949118621d8460850f0b4c14347fb96ba00ec5bd47f993922d7c01d8b7c8fef23bc20c88ec8f771eec61147e9992e0d1463943ff8262009a080c10107fd1f8e0598cd48fbf106466d47bb8832307a3d4c65919bd10d63448434854b0a9463c47a3879a2d5a3d0c3cd12ed1e7e3f1892a8f37184c29e46b79c8605aa157c6b70b7a18842be82ae8f2b2de432d8b3e8c7b18f4668476f96d610645b847199672106459d46678606199a37cc2f70ccf0ab483f45f798fa106463d45ef883228ba2e3cb6f08322d9a2e1c21914bd16c610c88f88a331e544dd89be8a1b10645714435886a299a23ec48108f910d6890890e877731ac88a8c5e848f44844be421b88f617ba0ddc7a90cb21e8a0d3c5b10cb619646854159892a05b40ac80eb00ca058c3758727037645740d381ed0d4e1a2410d912116c6107c5a38b6f0b7a45b210dc91f0bc625ba0d3c9c311de10d40d3853f0d6e29120ddc2ad05ee17cc2ca82110abe26b20b6c15902da03ac0dd82470436058c1dd8083090207b435386890a1a0ed432a8b5e8a1b13dc3cf87a08777178c0dd421b8106063c24986670ab2086c1dd4247810606ec19e8515048e0ed41ddc5e316b9091e04185e316f506ee04181bb048e058c1dd86550f350eee47b8a53139608543f442478106058c19e82468377020c0c7851502c61e6c4e38519146905b60b6848102b203ac04183bb0376058c89485b50caa25d40f690a50a1916d62da89768377020c24081630dd60cf40dd86f88b6b120438c8b568777020c15682f7031e124c33385f302c6156410885b5090207b405886a70d561a2482b912116ba0f241dd45b592fa079c47c4521842a1bda22bcc690caa319a1a0c2151f0d05b60ac80eb010605b2123c9c711e6062c51a416d937e058c475818b1441056600d80eb02b205b4269833d0c92020c2f187ae82db134c19e816d0cb61964678416d89a60cf40c0415981d605641a0816d0cb6125412385e316f1091e28a824686830564075816d0106178c59f42478bc61e9a0b6c7870a2a0a6a0acca0f0cb2053c28a8a50829f283c32d8a4e81d729b42fb82b10fbe0bdc0a781591c320d041118521010612540b182cb059a0c348ae823d08ae328432a89df172e24f449b811101d505660ac862f048e05b42da424782b2091c32a8b10848f056432a8159048e18bc6c586a30ede107c2e3916d0b4234a45df424782c6195449e415982b2091c22e85c3161e2f9c88e86990d4a00ec5e445c38b7a3f1419e916d0b861eec20e8bac8b87106420f8bae848f058c49d8e430b7a0cf43f1916d126a106c496415993ba16f47e289d5083e45b44e8414f8fbe17dc19385210fbe17dc19382470422058c0c785c302b21fdc232814f0ff21fec5838bc1171e024418c84ce8ff710640ac47f9883224ca3fbc4650feb10644ea45c38fbe17dc2e1815113b91f8e49d8fc51265170e17b82b102a2170a3efc5f70fbe196c32a8ba908ca134c5cf84191741134e158875709a60b5c2b181b48fbf17dc232849702d617dc1588e43174e1f8c5e8841f19422ecc326c5ed1ae517de3ef87f513b60ab431785f7049e19322fbc2ad05ee18bc58681631272024432685f3178e084405983c90bed1fd63ef89db0fea0ab417b864d0b8717cc1278bc902c6084458780b30792170a3fac1630dd624e45e78bbb08322f5c24a8515161a2f94178832117622f1a2eecb090b2a17748a347df8fbe1fd437587dd17ad1fd628a87e18fc22e9222bc45d08ae24ca1cac7e307291f7e3ef8ba48fe7)) (q (ReplayFast.packedGroup 6 0x1c0a690f30346152c291817d028a28140f781e6828b0514829417d968a16e409d84450bc61a9c6428799043630c20a6c289000e19240a682150512001c409414d80e605141448007190a178c82940af8832006a039c0730cb20a240578917166a432422e83cd012600bc05a8b36815f01cc32c8289015e25640f7895a815f06a41758073063e1964312845d03161f9c34b853f04520fdc144814d0cbe321c6198419015d05361448007034d01ce0038289043a01cc493845d16ae1e8c049802f016a2d82057c28b003501ce00389130146102c3178007051208741fb845d223a1f9c344853f0de2197c0398311057a0a5c112814c80e702440d482eb08ba447434f86c9038e05f43438007190a197464d83cd0ef200bc070867f015e107c039440b800e0a243d781bb0316069a1fbc289000e1f8400382890f4e0a6c2f183f70cb2283a1fbc00714a10cee684865919190c3e4068ab485f7088c07382cd0ff90a260b18289000e29d447d83290d321a94541899d007629da0a6c215035202447718d6102990a2617d82fd04760a2411181cf08161ff4166833b092a020c15987df061e0ca4487430f8d321a9422291388513058c1fb8797000e0c3c144851911ca1a7434c899b05da04e40d489b5134218947874289861e0fdc17d8fc5000e1114353868908260ca414444138826178c47c4413827616d448c879912990a268908288861f0fdc17d8fc505160c3c4d5841913590c3e3cb830f12da0f341398412861f11143538689061e1e021fbc1631362243c22286a70d1211747c2869c87c714bc31e833f83ba2d4a17dc0070dce001c0b1877f088a1a9c34482fb0caa24441948ad285f7111435386892252001c302878b15a90a0e88e894f16d108be88e894f16d5086e155817383a2187a06fc4730899031622280b1063a16ca053c0b301ba425c0ad402fa0321a72003c007018a18bc17e822f014e063c7e2824902be1efc89e833f0422037c28c87f70d3a1a7c0b986870b2a00bc06e41738d3e1a1c3fa851902e617ba06fc21b0662037c3938595005e157c12883191721037e06f827308321e7a139c41912da178c48e40df84e60a0c89086990d4a24dc06f4283960e430457e427383da429418740a7800e058c05388f3014e09cc14189db0ea22912141c0a70476001c062822f034a10d451a4273814e08ec00380c5045e06940b188e5146a100c89c89c70f6228a2053c00702c6031411780a707c6120400382730e5e242c3a890ff125224c4497855901660a0c12b4273814e0f8c11d8007034a0bb41fb86990d4a09cc3a890ff17762f1c2ac864084e7317412b8cfc814f0f8c00380a7127225441c582731001029e1f1823b000e069417e845d202a1a7434c86a5126e2e545978c55189a0bec0538d5487c7001c0b1823b000e0f8c0d2c08303490f8e24081ed0d561b3c3538689063a02c400383e307ee1cbc20990ff0ab20d0449144138e4e08c448f43f788ba1a741949121129e1c9c0d78b4c87c7111c29741a5834a093a117c0c5022e086c0ba84b12272001c17e8507042205d41538163049e08bc08b84b107ee23ec2ee84b117760f3458684b1228e02cc1f143f787ee1c9c2ca855e87ef07b435386890fda0c3e176838f0c7a0a264a78b4c832f088419f82c50fa1039e17c83f6818b001c062828901ce045c032821b057e0c3c0cb80a9136204ec487855d22421a6435186a502b62b642028af708262b422aecb5d16a60ca434c85418e1a1b5a297c9230bc625ca255ca3511e6276c21ac18b138d0afe17c854081cf0afc14480c5000e0c3c3a880e700ca2a8c49b84350d4d091e1238b5c888f0bb418e863d16ba2ec45a9430f857e0a24062890f14fe0bb424081ed0d4e1a241c78ad0857f26c4144c3bd000e0a2419382bf0ad608841c0833e857f001c15982bf000e093c0c78065018a0c3c52a8a6f126e1a9c344912111f50c3e0c7821b03da1a9c18e813b049e0c3c31e89110c463e9c11488fe861f297c05b8a5c857f0314003824f133a26a44cd818b11c903160b18007800e031455a41e7940e2cdc2f18c78818b001c0f380310492057c1bb801b018a07ee20c8b9e818b006c8a987190bc617da003c0c5000e006c24a8751022e1e4c0fd8b95161a276c84a8bc683f7001c00d8751017e045c06281e70476085c3bd81fb0792125c0d7816b07da2d148799123088e0afc21941fb85c628d462a82990b21001e06281e7092e0c3c39b8175000e1f740fd82fa88b30c4c26743e382ea0f8a003c1e7061e05d4062849703c2085c3bd80bf07c60f240b5873707da11d418490f30216001c15fc573057d0f8e20c8cf4861f03140f3823b07c612ac1e4830f13fa2e541898dcd0166201c3558b2f0d0e086406e809518990c3e14c830f018a0b8c0f3823b0aba158c1c585d70a5e28a44e384590432025454d825311e61bc487986930cd1158e4ed871b161915764038cd913b624e45d88bba895728d462a8bc707330e6429743e3818a085c25581e70aba27f462683e30bc611c40f58b2e8abb085c06281e7053219c400f86f10de628a43448687036610c44798cd9138d12ae51a801f18a9037e20c8b8e818b079c018801b09620ddc0af8249018a037c25589cd15fa2e2c18982190ab912ae3fa801f0432106458340df93a62e3438d8b04818b) (ReplayFast.packedGroup 6 0x20c003832b00861f1c20c804501160424865865b1a210116017838d1569010e3538689005e1e1c6ec81b319550106003802f065618a4023838b0ad644043a8832d0d6a110421b814501fe0c040ab87651eae05b416f81b10142010402280430546080487b90d71f9105b614383d8828b00bc0f94047805e011c073c3c90ee5011e017800701d60cac0b680470f8e039c04581090f0e178c2e340e7805e021e118838d167d011e017800701d60cac0ac863d0f2900f63f681dd100500be01e802f055a0abc02389b0805f021c01e82fb008e001c4dc8087007a011c00389e5005e27c417e828101d607bc4f34087808e001c4f64047807a011c15682af007a011c37586f90a1a056202fc3e3042a171a023c03d00be0bec0b18007007a0bf402f828101d600bc0238b17164a0ed458c4047888a1a9c34485e3224224fa01ec04705ee001c156907f02da00bc01e823d010e056201ec02f0079011e01780070fdd00be0b18047000e00bc28a86eb02a21ef4333815901d6171c0d29138805f011c00380e7028a26e40af802e828b039c0238007028a057c0c7837703522c720a2c0e7008e001c0a280eb0496295a0a2c047000e051424a8b1d16322c5c0c490fe828b1f940e78b2081cf011c003823500be09240758197042a02c42f19147127d011e1938145031e039c032817d008e11940c581a9883229820c5c00701d601940d287f7031626a20d2c63d04e505f60a2832701ce001c1d680eb02fa2c8c58c891513720bd418e8bb1162d05f60038145075a03ac0be819791d2062c4f3417d800e05141d680eb031e01940be863d0c3505f60a2818f00ca0c9c00384c502fa065c075417d8c7a178c49f4145800e017c17b82ad0df217cc12780eb09560844222831d0d4e1a2412384cf028a0cfc49141458122243a039c0071641017e0038a92805f0afc0d2400780e6017c0178007028a14dc0dd817d21e614fc88d81a90cb22d845ab8b6b139606043ce8080837b439459a41bb800e00bc02f8073028a05f429b90f3168a16b488d81a308ea04fc3138497034e06ec32c8219037a060420f801d012e330422c8a1e837b290422c8cf88377001c02f8073028a05f40178537034e43cc29f8b450b5a446c0d18475027e189c24b81bb155606f40c0841f003a025c55441bd990e282412e803a8377326c0e3914c834f446c045809503021ea463d409786ba025a0c0c3ff0f0602ba0bec07303e5053686586591a2505160398007061d02b612b8081187d025e1ef834680e700bc02f824b02c60bf4140800708fa01cc056890f15f22b645688625012d01ce017805f0496058c17e823b100204ac1538281000e02b40a2853f00e5051688284fb087210dc2388b5b082e143456f40ad9246001c5a983290d32271c35287fa80e7243c56c8d5515a1017e02f814c80d302cc2e2825680bf01cc0178221064a02b4003823b02c60a04159898702fa0b0c162818100ca36fc02f80a90c0a1dfc034897b028901a600382830caa08ba02fc1cb00be01a42e94181815a001c043c419010d02b6003875d02c602b40038f90815b001c056817d0376001c24a847b03020ca434f81a7094a02cc324417d805e1a3414b82f9043e125400382810a0e18043b3845704ea24dc69186a70d12376467740ad800e1d740568065005e001c0be8767102206f424086d50fb60c640fd865512ea16bc4bf41fb92ee16bc4c0417d800e00bc032912901460c9424b82ed00e60a041618dbf028a19541e186fd0d321a940de83d302fa1fe20dec32505020b0c6df82c5056608843a485bf0bce17c41338e2682fb02441108ee715b61894176803b13fe28ac114831b1aaa06f434b414580ca00bc1928281058636fc003814513962d845ab84791661051689086990d3e1a9435e814515ba36dc6288257145905165298d0b04ae0eea056c1450caa2444017822105da195437e80ad05020b1415986990d4a001c0be852b0b7e1ca413390c301521b343bf40ad85da195437e86990d4a001c0568007007618020bec6990d4a107450e803b197d05160039129028a249c4cc87a112ee414c4c0815b812a1514311847b1b6e168c05987030d4a10140ad4145805e001c0a2847b083a05f45be89cb16c22d5c6ec80b3095905f6159912101221a7c35e817d0a5645b42df87290b42099c330853f0bf22bea0beccb7198236dc6664145800e1e94890869f0d7a02b43d68cee80e7001c01e402f800e0a240398495005e1f841ca85e503f6196420c8bd2805f01cc24a8007028a19640be855303d643cc22a84711226085c20c8cdf079a024c01780b519f1051603984950512001c0be855303d643cc23881450832257463d83290d321c347bc8c86828b106464d4073800e01cc0a286591505079e14c8670828b001c1448073072a0fdc0a2911b03462e7c20f8b99038f0d740574145800e0a24039858f12562ea423f8625072a0fdc5cd8145173e025c5ce41458cbe14fc6aa8b9c80e70fdc0398007051205143d7911b038e196417189cb0b220a5c3c1876e838f001c14481450f5e01cc1fb81a9a236068c59c8719083e0d74599414580e60fdc00381450cb205f45a290f3034616e42a58523038e28e40d48a2c838f0bac2f185910532086c62841a9816a10c42a0868282fb0a240a6c0070eb9051603983f70512)))) (q (q (ReplayFast.packedGroup 6 0x1cd2011c5ed09260474200806d0045037e0958d72814f336405380c582ca3f6205bcecd149902be2958342814f00ac1d4802f092617b41af802302561932011c417223e1ab41ee802280fb365c05c402f82ca336403e802f060a00ac1d4813f01fa124c08b821f0ad614048488df0805f001c66c802b075201f408b8c61014e3d4c01780af042e01cc1748f2c80e7001c6138c631a0601cc33840af800e2f72053c007022e31842498ba317ea329c63f8a0d187202c431182ef02760c741148c8b07260f146e6837f084a1a9c35485d70c9e1b6c0f4402f800e2922015c007005e05940154099990e02cc402402f82ca001c013802f014e02645f4816317ea02dc6148657184e336405740b7800e2fd45f486e5015f2c7c4f590871616094a04cc007013243c40b188d6814f001c612802f82c6009c017803d014e195c0578041000e0c4c05b838b210e175c8318b2d0b52314a05bc00718ca1c6c5bb40af805e017c31780270dca3f62053c02700be00bc878862f1fb10286694876b0d7a36dc645402f805e025e0038af2805f001c04b802f135e001c5508007210e09d2017c02f01332d1487981a30b72152c291821a812f001c0178027012e02646908a4b000e43c41cc8c628133009c003824915e9025e0038ca7049232a2017c02f0086001c66c8309090a189401e8a4916e6086404b80df011634042a18ce6812f001c09d8d0d07aa340404086af0dfe339a021c0071a3900be0038d1f005e001c6308027135e001c1c585d720c62a82017c0071a3a0c2423a8369004f059400380270142058c0038027008600ac0038be913d62fd418b8111090e02c40b086ab0d0e025c1749087005d025e003809718262c7c2188c068087058c04c8027010e001c5fa80430cae0ef46144043800e27ac5fa8cd10d4e1b1c10b8c2719b243cc6038043163d028601587fe8133009c04380071849025e0038cd9184d021e003802a804f05940138041800e26ba013c165000e29f402080270c5e3e3c11d802700820cc404182ef005e001c1de90868107059402f407381e61bba02fc00715e101060b28040808b085459a404182c600f60038ab2804f05940038a7d02ca009a017c2170622375c6684027800e2bcc0038027005e00f466c8fa8807b11d466886a721e607ac363853f000e2b3c2ef8a64805f001c0178cd9138a289c87980950a7e444c36586e11492446c51d8a3308be0eaa017c007042e11d4668801f0d4e1aac87981eb0d8e1a1c29f802f15ea001c2588c53189610c4596402f800e339c2ef8b72804f009c0b18007005e0594653402f800e05945068c7f174618fc3558cd90d0e10c459e4027800e05940b18c8a804703940088022803b0c1404c9034800f009c01e80070dd6007401780450cb229440208a40808b0074017803d000e1bac5078a0900830cf40574007804e0074017800713e219644f0403d8082009e00e8027007a054428a86eb2271010e29f82e51b0500f6003801d004e00bc4f68377006202bc4f44027804e00740a54027800e00bc00e89e1004e05445074027803a00bc0a7803d0ea2006c003802713c100f600e802f000e27840ac814f004f11948a9401d805e009c00e83c9079a00f403982b1008616f40ca86730cb20f3a01ec02f0535007601784970086007435b8043003a1bac013802f007a1e9c041814c807b009c017829b012a00f41898219099e0cea01ec043028a43cc29f8027005e0a6c04a833b016634f43818983195900760218027005e001c02f803d0a6e011400e8659062608646068095099e306200ec043028a43cc0038027005e017c5a285ad223611d40d1813f007a14dc313849717e6107c0c08bed003a025a022c02f000e0112039c02f000e306432c8bf0807b001c013802f00be010c01e85e5092a1064610865917e500f6013800701d600bc02f8043007a19641c68663034e2c9202fcbf70cb230b2022cb250cb22c4a021c027008300bc3ae4027805e009c02081510cca010c01386e5005e0104269801b08ca05442408419008a196c1898cdd0b5e33da023c4a50d5501168678c990e3217dc0ad880a8087009c020846502a2001c075802f09a6006c021865b101d010e20c8c7b016e202a020c027005e001c020815f04920ddc01880eb0036111435586870832303c601843116350106013802f000e01040328495222a0b5c075855900862c8c32d8b12808301041e4802f000e305c32d8bf08083009c2408007008203ac87886e5008a196c5918c0b17d6305c10c80950222029a022c02f000e2fbc5898bf921c6056c5f840418806001c02080450cb6085c1c68c0b03ba022c4a3830501be1eea022c02f000e2fbc05b8bf08083001c01e865b071a2c8c04a8c0a807b00bc0038bef0bc62c4a013c02f000e01041f68027010633640f581f70aa6006c21b8471220203ac02281770ace18ec2818585042200f2022c0070fc9009e0139101086e0104022838b07da143c2e04045805e009c88084370082001c0398045012a0514184836917ee202428d8c14804f0104017800701d6111435386c7008e1bac28a815900be03fc87980270a7e022c04383cd1902444c5a94047800e03ac03985e3008b001c6044043842a0312020c02f000e0cac02082ff008615ac35a812680870104017800701d6039c0178445092a) (q (ReplayFast.packedGroup 6 0x148c0b9406382ce43cc236806302f612c40b581fb030b06ec0a7804082cf43cc882816b006241740b3858307a20aac30f85f522e5059e078806321e600c429385810a4602e40b3822502d6184c236822f0a79059e293852301e202e40318031220a13ec1108337055210ec308828d05a614f2078c5ad094e10e427f40639fc207a401885850a46149c2368e8920ba16b430b861105860b0416280b9051e0a34105813300c500c60188167028a12c40bd81850a56148c2b785770346197c7f080f10a6e1ff429c856c81e300f407880a3012a3b947738eeb073a046a0c2c167028a0614155864b03cf1dd430f418582ce05140c285b9055618820c2c50b02ce05143db8031030a16340fb85ad03ce02e4109861f0552089418381eb087e094c3ec827d04ee1832129c5d91b9d084e2fa85d90b5507de018858d02ce05140fb861909f607442b28224830b059c0a2854b01d207443da4167806201fc26c821302ce06142d6850b02f1059e109854f02ce00c403f839120d603a400785ad0e521b6489642139d12079c5a5816700621634870822483df285c4e88a15143e07bc4de4167806201fc29584d8806315c48798253028a43841e8805902ce2d2c0f384d9006208f45648ad514ea29745558213134d094e0b381e704a60f4414584d884a715e42b890f31fc205aa0b3c5711d120514155819502cd079e2dc871282cf3a241e9414782ca240a04cc90305ce0fac0388b890132051c50a89d10e0a285a0a3cabb07d62e240c482e71bb22ec434c868917561a94378821719a2079c03284d317fd026665a8a1d176232fa038c90321de059c1f58189013215845cc8b8113a201c410c90e1160101c60b38b9903ce007c378801b0d1201c44a78bac813304841df90ef02ce0fac0c4803106ee006c0a38bed1406430404c4147a1c243bc1298217028d094e4f18b1517fe10ac5fe414787d6062414c86710de21a244a786ef0d4a0c5c0b3814704ba007c05882530035097650c90eb1379094e25182ca8313094c61781690311094e620825313e5095e2dc8e8884a706240b2894b05ce0c4c5d88c42849f0d5c758835484970bf4283406da1b601b20aec2f90446141c0a2410d858a0b0c192848d06421a943b8815d0d9a0434054828f1c96430a0a7c127029e044422d811a846f0104059811081d704742fd823720ce03aa0a2c087023607a40b18127028a053c020831908b60442102c1630011040e0368204807b040c01e4095847a02540ab4109816202cc084414782720b8c0488146843f087c83642498f8a1afa09fcaf715c616945494095812a024409f41f3837207ca123c52b0c3e1ca4781404980920f020dec23d037a02444ac40498cfa01248b7423d8126025447c4235842a052a0e4c3e7039108c63288355007e04da114c311045108be22184a08457416413081cf89d2073a114c313133906b616c81ac843b1ee42608ca2840343f41ac41ff87de02020fdc221029907ce27b809112ed07a60b580870011077627184e90b19073e024835a838b0ce433a826c8343144c0d0404b838a012a0e4c373209a1ba2038c3d708da189c24783f500e21ecc229853303fe112c38084ba838f02c418e911d1b4a0d02003c007217906ee00384b28353001c6a641a7800e2f7a0d2c007084d065e00384208317001c2144189800e31120c0c007147505f60038c5882ef001c64a416d800e34320b0c0071a2d057e0038c7082b7001c60d4159800e2dd20abc00716a105460038b64829f001c548414d800e29f20a5c00714c905160038aa0827f001c4b84127800e243208dc007159d04460038ad68213001c5e24101800e2dda07bc007199103ce32b899681d7173c2cf40e789e212a205bc62b0c5a02e2039c073014323e404a890480e702440498a5c80db0b047d2400982ca020c004802b075201b41158101000e16840398b3d194e028463f4073800e0ee485c80730a9202dc32b8ceb0b5e341205bc00716ea34846748d030432182a036c00701ce04240b2800900da2cf45fa8c9518e2329c63f85a5012a1514694876d01ed01ce00380b680db001c01583a90012020c0b2810901ce04fc36a83d31c0601b431484930bda445415d86fb0c32187c079843908920a5c09a807307661d4c50d406d800e380c03640e782120594041800900560ea400380e7167a2fd464a8ca718fe169405040e7800e14ac07585ed222a0ae430f80f31be60a5c07340eb800e42e4325806d80da046c4ab86ef0d4a03ac0888ecc8237001c0e4406d800e01b432b87d68223001c07580810cae340a084c00706e204240b2802b0752020c5a287830c2e04d41e987531581042601583a90e5a020a081c0071c7103ae00380ea81ff3a347f780d31dc503f60668f2a81e7001c08140c59fe23fb41b980c481d729340568d0481cb001c57a40c5800e3fc47f68f610dd20f9c21140a784c61f0a017c0071581008e26d80cf01ae39c2004c163001100760338f56801300bc011821f00ce0c1483e80091eae007486c81d4805f02fc011c02319b20312011c0a700560ea401780230eae0d9a011c00700560ea401780230bda124c0538cd902ca046c20b859d0f820aec31c849b061a0a5c6e880e501cf26bc039c00700e60ba419a86ef0d4a020456b40e5800e2e8c63f8a0d191609bc3bb406d800e) (ReplayFast.packedGroup 6 0xe3c0ab40e58422362c072810d0d3108d60f4815d0469094e0ac8215034e200404b402b80560ea2111ce77095e398a05ac0b500350886543821921c2295a10ed0e1167d06c62b090c8813b06c40d5809c83832abc10b8a78816b087410c80b4833f067c0dd81791d1d067e74880291fe5030e0cf81a4809f013c1c180c31f5906a636187411989030e02783891f6204bc0d48f4e809f1afc0e081130a0a144c7d88f9f03d604a47d68f7501863ecc266804f026a3eaa0e0c17903323eb40e08fb083f70f94695904b0315071e1e8807e837f187c2878252830b06fc37b414f8446058c051825d0442061405f81c7075e07ec0438041063a053a0e3c0fd047a15642b985791d7a3ae41d08257078a241c4d481c714bd06160b1816903f6021c0c2425d82d2046a12bca75078a29da123c6210c3e084c2c54181830209745044181830228fc0038a3c830306040b288ed144606041238219042e27044ea82570ac22902123c1b30d3e1a1c049862f0302091c520856113aa40fc517425d82d2060212bc18121c2091e32b8a3e845f0bd417988f884371d7c3a142138b261422026c04d15f108360378ad904162b420a1c99f151623f41058a8c8283050c0a084088417024c05983c501b61a0c34286a50d12080615b8dcc800711ac00141f782f24032036c2cd058201b20d2c36d034907ce1b6834c83df0db41a5419786da065a0c5c36d031500a61ba802883d70dcc01441d1879600a20dfc3c7005106ee1bd8028835b106c01441a386fa00a20ccc379005102b601d80ac827b13dc09e404f89f2013a0c9c2db0359063e8348200804f0784013418da1de021a0c4c5690c8905fe05b8de482cf33bc32b8cec81bf342432b8d068063138c36840098012059400487910926037c25085750bda187c095817f0052134c1dc80090bda187c09886190926037c250820d059e0b341608791080618a4165815f223e0ecc11f86790eb615e40b384f10fd601cc018417f80121a3c06fc0090f2217b4356806b01be1d6a0bcc36f005100260c7816b09a6063c00441739fae419a0afc5e70ce903f607e8785133903f605880b314ed008e01184db01fa3a3207fc0cf1cd5018e07f8063226d054e0a980a2828f2d4c10c8c80827b07cc5ab41338eb2162a07bc219160503c652e8219155503be557890101de2a1a066c753072200a2050c0a106c902d65bd85db165d0286835902b06d5018e06b80d11de1015657c8ab5009b195c57b402f868a00a6014802f18da00bc014806318ee11440af84910cde31bc2ac80551206013463a82f50c82280a031c029005e018c0268c7480c700bc01480550bc2240c637866b0d321a940314099812634ba017c169005d01c618c8bb080c700a401d8a0280532b0c0148055005e01c404c402980e2018c0178bb5042e001c6668cb700520efc66080b50dea051a014c063005e00a42478cb700e22ed410b84a108de240c0d980930d3e1a1c81f8cc080e301c40318ac680e315840174063809a195c562405582ca00ba026c007158500a60148c77198e00ac4818a1f05ce0c4c65b8bb1198100a60b480f6803310e43b04015891e06fa003c063028a11b402a8007002a148c30a8fdd1d1218dc2bd81790052128200ac00700aa018c0a290e121de059409a8131014600542018193009a00640b380311ace028407787f0806300c477a83751cc500c60e4837d1cbd0066031814500aa00540c9804d0062100c87081650146001c0958131026a06243888019134900860bc8e8880330694361874100323b147648ccb1d8d00660d287250cfe0064087802120ea398a010c1a50d86412200cced303923b3a00ac063028a43bc00382b3003601540b2801500e2008200ac063028a11b400382b321c2059405180cd026a015400c8775002900662368627009a1d4c24e8363097e12f400c40cd858e078c82e404d86a643f412b400780aa018c0a290e121de00c40b280cd0a4e148c85080a3000e04f42bd83531d1205cc2d68611017204cc078804d223d001e0038063028a059487080a3019a148c293816900aa11b4018807f09420d3c00d844306a605cc0bc857d0b5a18dc16082c51c4e43240bf841b1acd05fe773836f1dc905ce2368e8920ba16b416286a0800f033400380f180aa148c1b1400780c6051402a816500e20334870816900fe03c48648006819b015430f829f00c6051430f8055172605943ba805500c6051487785f10d7e17f202ac063028a11b4870803107a214ac34785c900fe160c2a7824702ca028c0b4807f003643bc09a813102560e440c6822503c201541ad85bb0db101563a6836d1c7e41f4279850f00aa03340b984071d4e032473e41739d0a032473540cd819a05cc20380d31fd505ce0698f7e819b05cc0bf8407202203347a2417f9f36033478841738a3e0b5202ac17302f601540d1817f03323afa0d1ced3080e3bf20bdce69080e395a0b9cee1080e3b2a0b3c16706fa0dd47b641679d020dcc73f401986ca005c00c85cc81e3018c0a2846d006215ec291858120ba0b041c0402183122aa45638a890f962692003c00703de2af452d802114e5018e031854b0a9e086c078846d00c615ec29181790ec2129a078c0f10552018c2a7854b03a225847f040f182d605ec0044063855600c4031855501e207ac21d8d970172))) (q (q (ReplayFast.packedGroup 6 0x156c0bf401f808618bc04e8065035a06040b6802b01ca0ef4093817d010e24dc0ad86a7003e1a240bb8d8b02ba0542021c145077a01ac0a280430482028405a8573049607a205ac58d21e6053c0b540a18aee15bc879824b02d5027608b8144808b03dc022409782ca021c1024095812a402a047c08f1e7d02560148ea4811f00a473c408b8da20fc425a86dd002e0d9a041c2e705ca23e203ec07d0bea0474356407d822e020c0b5846d00a901d601e8df68083053c020405381220942020c15d010e014c0b180070222025c020814b024e02cc234818480a7001c029406b807a0f4a029c03d0a560acc8b6858d0a62091c2df8546807b01ac1e8814f007a092c0a2403d80d60f440ae803d02c602541df823701ba1a14349805280d70f440f4406984da01f2029c14b023604446db8096807b0f44072402f83ea172a011c023000a43d401e81b100a62ae419081651202362c017869880a743d401e802302ca23e4002822f03622d0c19080f117622cda017c6a51b9a2ab2011c005043200f40d8806a800b001410c8022800b00bc87a803d036200645578ab9156e0594190800512022a1c556845b01e100be87a803d0362296455c816512020a14556402394d2001c5334019811e039400083d101ca00041088019026a008c864808b02a9008e10880690002006403a80e50ac204d40118609038e01dc0178165013a014c0e5406981ca00041e880a1011e01a400c40a181ca00041e8852b011e187c09a8018811f03940b284af005d022e29585c9032a187c3e78531042501ae32b8a6a80cf29d456985610cae2b52016cfcb0aea0822011c0070ac2172429581950f1a061c2b281df0e5206d4207823e8033023c10880bd0116006406780e50002019c108852b030e084406784b7017a023c066866d0d7602ec6628f1f0e610066016808f1cee19b405d84f9042200640118e750332331439c86d3033602d4035873f0b2e033405e81a50316100c1f08dd5014100b610880190046000429583331569006600c8211011e02f4072800102ca14ac29282b5018e00b42b781550ac215941c28054805b02ec73a82111cf608240f282568033084405e80e50002059409880cd005a0ad42c5858d003207746ea80e90b6e0ff2016c0cd005a061c2e4856909e214c46ea836b081e45ba063c4f1123502ee73680cf1d1502d607f8e84811f0394108806f017a040405a856102ca028c04790e100a70c340388053046902d60378101042202f406580d704460554016c52b0b9200b406685310a16077405c821b1e71023e05181ab09e901a64d880e502ca0834487406795462b6403489b0805f0394080816500020f4401790c921c203f405f8071042e095c53a818311f500be072810102ca158401785e900a643d44da90e10381014e10c8053122623e4870827480a7014c0788ad521c209ba029c2e717622b742e190e104a500be072810102ca00042b083d100e22ab45558901000e071c87083c5012602d43048efa800300bc793802f0002039c1088fcd017900be00080e7042200bc09980bc805f0004073806100f200fc0179031029a035479d81eb1e8500be06780c70219000604780e502020594073800100a6019c2ba80850176031c108866d1f96082473d8e731cda079401740bb810a08443368fcb041203f472a408581a2032c0148fcb1d6d019e000806701a201b601481a31de9019e0008067017e03f408140678cda1584033821100da0412033c3bf042202a43ac806704c602ec2878085040e0c340c781b30c86055a0d9ceab03d63a820c7ce9d03d63aa20abcab915aa06cc48941039ce607ac73b408fa0620404108808f04924322047c0e5206204040b280e70002438404785710af643e40ea80fd02060532047c21121f20762000c0010362088423681570c8d00063998211011e00040ec818f09d21c8c2a68011001e0e5c24e81f500920d920eac1d50582087a082c211219208240398058820701c410b8a75012623ea036c5990356040a029c277077e039c072810102ca014c86480fd21c201b41eb827280db039408080e704ee014c86490e101fa11ac1df816504220fec1fc8105020e41bc03681d909ce153414082738a2e09ca140c165098e09ca029c66d08d60844047842d07d2082400b848f07ae1d14029912f04fb0e5c208427781520efc072810102ca02fc2b0815704e701c4139891304eb195c48842738bd206cc56a826f8cae2b4a0d9c2e703661a64352870d04de26a44da839309120eda137cbb10d9a2b72038caad1202268c55b8a9915560bd40384221a1ea0884556890115322aac33b8070844308642f485c30b6224945d88a5c82af1bac87090f50442055c10c85e90b8616c422d8a5c82af2ab44808a9908f22aaa073c0e502ca12bc072816501ce055a12ecc8d0166283a129c65715b508d64da81c18cae26ca017c1c1005e29d20abc15701ca05942788211085a03f20abc0e502ca055c27882350052068c35c8f3c846b42fc25a8366844700a40d18f3b218e3d0a0abc0e502ca08440ab8e7502f2066473990c71ced055e04584f102ae39cc0f586b90445055e80986bb0eb616120a6ceb703d63aea086cef303d63bda080c16901cb017c11a804103d2057410882b3000e058c0a283bd1c6a094c170814d024e0394080810d0d32) (ReplayFast.packedGroup 6 0x38c336826501123cf402b80c281130e1c1c487090342161a033c0671ed9013e02780758806019e0d481a4809f100c094838900ee0e1c0098035025e3dbc7b8839d00ce3d5402786c480cf04bc2018129071201dc1c38013006a3dbc7b880751ee60e747a5814100c213bc0334075809e1352033cf7109ae0d7420181f91eba09a402d81a50e3e1c7482d827b1b8207ba01ac3e7039200d40cb871f20b61a2c0f984cb09ba135c7ce8fc701ea08ec0c84053816a0252017c02f141d008e2248022809f412c0d240218a0a14b40108135025e1752010c003004217fc027812b0029013e2ea81230029008627084e30042141403f801301ba0e94131808f0c622bda021c0990e061c2c35286a3040100be640896304163232011c0b5215a070a009c023025e010c06080130afa013c310802f00c601fc09480b502be08fc12c80fb09ce168404a80150a1e07140a98455042201bc04e853f012e019c03a823d00a61a14344869301360eac4bf407592ea28ac6418b5505ce02443f183a280cf002411786330ed61a1c02980670bf204f432b81bc80cf256432b897680a701bc11e80e101b2074405486810811013e021802302520054060812f005e018c03f80130a7e025c033825f009e04fc6048c2b11422512027c09700fe027439e8023025e010c0608013005e018c094801500ce097c28780b5012a115421d857d042201bc027805301d6047c136840902a6089426480a91f0a0e8c48740538e7a26c456c8ad1121e20245d8404f827e014a021c0231e4e008c0098043025201fc04e80150a62013c2258054809f01fc011812f005e018c009804302520054033806f013a025c201855109d6097c03a80dd219203140278245028501d603f809d0026010c02a406789ce4182021c62109ce010a031c3d70205014e029819903ed00be01180b5007e13a405d8094804700bc01184e90026027402881cf1baa0d6c09b907d07e602d403f80bd0ae618ec02a402f8046004c02890fd039e14ac08c861e80470274066857d00461d542958019033d008e03f809d019a15bc26f80970026008c2a6874700a9008e06680510afa01fc051908300c63e14011819f028e0ccc0e887e91de5004e04e8097016a04d4098812b00fe046c1ae8013005e137c2be80e5002a418484d807504da008e05180d1017a008c05f806701ba08f40224075802a022409680d70b360ad417f826103a6034400c804500ce01d47f980d31d1d01d61cf81fb1d21019e77281fb1cb500be09a812b02360d7406684e9016e004c03f8131013a025c05a8067054619b403a80a3025a155c65881e301d214cc29a802f019643ec1ad907d041e08942984075816a09b417f83db01ae08cc20b8d53019608aa033c1350256046c1ae80cd09d202dc009807f013a025c05a82b501d609b405c80a3061614d40f182790029004e09a812b02360d7403f8131052e027429f8097016a002404f82ab0562057c29581c5012a005418580f9019a10f421f84551e4a13a400980e9017208e403a853505be0844112830d03c201c4039833500ce08d437881ff0d12241c55f8a5e823704d408d805121fa033208dc12b09be1d8c00a4111827e008206bc0b52219034608880d71df2034475240d781ae035473341119dda3fe40698e94808302d40fa4027804e0102086d05f0081042e10e80408213071c020410584360102081cd9d0081019e033804081ff0ff402040f7849e0102024c0490081005600a804080ff01fc02040f185260102073c51700810396092804081bb1584020409f813e010206dc1210081016602c8040819745bc02040c7a1c2010205dc75f008102d62478040814f11ac02040a18922010204ec169008102562508040810f127c020407d88da0102035c1a303d63a3a028c0510081017e28280a68083017c0f480e500810196817866a80a7403c0f5900a808b059c640402180a60252001c04500d600840b480030daa0474839811706ce180c14a90e700a9008608b800301121b540b4836100420152022c065008a123c03e84a080cb04741538323029e41cc3b44053837605e474f40038006011636a805e8007045c36a811d091e014c83381690bf6180c8398367001e000c126804500a9000e1eb81310005014e36a811d00a60a8c2e7846d22464114247907300ca105c14a83db0ba24172032c367002e11b4313810b058e09f2029c065022e1b5408e813702ca05a43a78053019a41cc24f82910c060d9c43d82551fa60b3c168841108c20152029d0730d721414148887b0bf6014c2274065823a04d40eb405386060112021c531048d009e87080071f09007e00f856100d5007e00f8165003e00f428b8027003e00f41df80090086014c5ce872b18f2256c04984670a422cdc8708c8f1bb21a6434f86a50d0e1af40f680db085e00a41d3405399a62f1c05882170b4e25f2021c00915a2010c0298080808b11b43e64043822e009c0218045173624ac5c38ba70632145422d8b7e808b02cc2458027003e0efc18e80651906438402281bd04a1019631f80538d56415c059848b077e1c5a021c117004e18bc038402782d2007e0728087040a0efc093816b02ba042400f902d0295007e084803d003e0efc0a28175022e05640d381610932085418e802700a6049a005c2ff0016076c2c282d30a46)) (q (ReplayFast.packedGroup 6 0x4c06e801f074a293c4db88f30dea28a2009c6eb013a002402a4011800200543a7800900060a740088477001e1f5457c4011800200240d7827f0865003604e83d7014e000400a8009000602d407f8049215200c409184b9096a1614833860701ba0892005c0150066000600a8003013a006400a8011002e0004839800d00fa0274063800b0012004c01a84ff20ba04342bc912305820b14131820f0449005e00080150022003400e80350012053c04b857900460efc001808700421c84116850f08220d9c00b84f1072e130c30380dd003e0e940a6820311e6169c514402181e2015200ec0150006027400c40118002005400680971b4e13c428285810af6002404e8011021a45646d384f10aea160402f8fcb003a26dc00f8da709e23f2c0228037047a02cc0428e54803b008400f851900390086022823d003b0e947594011801a027400a80971b4e3f5c0058009000621ec15a8136801b002c004801500fe003400080210b9e0442006c0010199002e0318107014e0f5c1fc8009002a000c05a800b02e619ec2c98503035e181a005c0a707ae0fe40318009002a000c05a800b0002189c0d7802308a6048c23b911e8017018c0838009014e0f5c1fc87f3002a000c05a86bf06ce008c00b8745045a3e0c36e8410801300540048fd702560fcc30f400980020054001809d00320024009800a8013027404b80070012005400184e5008d002e01f809d026e02d40af8097001200540018231003a149c006819f0aea148c35c866d04c613c443d802d00220cbc005401181fa01cc759400d8a4616040068010803b001c00480b50c3e188406680350be210348b8906f010e15e41b384f110f606d412a86ed0a76096c039801d00da397411380288027005400990fd0af615fc01a403f802a000c15982b10012025c0038046802b027401e8109007e025c09580150082002415885f5008f01c42f480470cae2a5c4da891315ba116c56a404795a6244456d89b308b62a52020c03f025600f4029843b013a01441ae8013012e042402e804700ae035c02580410a52013a020c03d013a010202bc037008a02cc24583c507260edc38787150d121abc056803b0546194a023c05d0212027402b831301ba00dc0228dcd0166122c023405d813a0424507805701ba293c32b8a5080af027404b805721aa0e945148a3511e60f142d34057807e027401e829700fe025c1d2805700aa045c00c40578626015c040848b0d561a9482b86ef066a1e3c02dc3c50e2d015e189897d05ce0cd42888cd2809700f42c685890a5209aa01fc03d013a012c295807f0026025c02a85290a5600f4029843b009e00fc2c4404f81ba15dc1128d970e8d012e000803d0026025c04e804b026e105430f8040809700f400080cd009606dc0ca404b807a027400980970083160c01fc559156a26c456c890f15a20b9c32040299d0607ac74340238046068c0148e22804735040f58d38802315dc01180690449003e2768d4906ae0044007863505ba010201cc50f0eea00e41b3800f01ed00e60458650806f037c646403580d63fd40148e9280670d4c1aa84b50149009604e801a804702e4133879a803b2a9c01b8a988003000401f8061070601e2006c43b012900060948135025e100c00e80030cda008c0008f651f2a3f440068271215a400a006c05b21f23ed40b780e300c201e401c8eef004a07c434886950c3a1b0403d8f3500ba1d640f0800d200100060118061003a01e401c8025000619b487c812f00c604a404b809d080600d40008fa31eee3b5c0b8805b01c609a408a86910d2a1874360807b1e3201743ac81e11f76003627e819c8003027404b812f0252018c00e80030cda018403c8039004600d4012800113622b8c4878aa301da00341348ecf01262b42006c16f1efa3b74087808d0122003435880328003018c33680350012090c0308079007201bc0258001151e2abc0c6804e8003018403c80250096090c0b7806f00ae03bc4d18901054200040c680ed0dbe1b8c55b86b301560ec4019405780c201e4003803900de013e000804f12262bec56a81d101260192027c66d0cae244402b8269009e3b7202bcecf009f024c569404b84862a1454c8aa7031a00de32b8aa4806b3d247ac8269153223fc4d08a9f05ce118c0a48aa30d32002435280ad1539008e030801d00f200e4001866d21f204a409a812f012e07ac01a8f27006e021c011804b1b6636d47a58f5d082209a478e404b803a04bc7938063026a0f9c57190ad0c3d00de0f581790006018c00981131ede05e41f38243006e3b7c0258fe4806f2b2c54f8909012609a476840359e4e00740f58179000619b40978063025204d48028fd51c2a385c7b48f97010e008c1f384110c3e401c1388c5a803b04a409a812f012e100c1c48077070e004c0278057006a3d9c7b5801d1e0a019c0518037019e031201bc1b91ed213441ce81cd1ea21b1401b834880cf0324761401d9ece00740338ec280af013c1c38013071204d409784031ff6015c79a801d1dde019e06a80c503fa160a02bc04f026a0e247fe838700263ffc266812f1eca04a47ca80e30806015c0d280c30d8609943a0866d0a3a13e47e8404f871204a40978403009e019c03a8f9901c602247ed826900b6030a044c403025e04a41c483870026013c03380751f32) (ReplayFast.packedGroup 5 0x12003c295803d0002000c1c885ab2041000e0028009001e14ac003809d001a025c01e800100160a5c15582b1002212e425a84ed09d20e6c2c1860f0ab2037400c807101fa000c1748229066a120c37786a50e1a36ac6ff89a680230044007800b0562002400380011c7e0d4425f850f015d0046007800b0562002401e82ab000e027404b8105008d002e00780090a56065430f838307e61cea002c009001e14ac003803d013a0004009801519060014353868906522fe423282b10015001604e800f000e00440009109077a001401d8c8e802b004c008800f000e0c4c1738ad317622b6a009c00f000e025c4884011801202740068097001e001c47a8139142214ac01e8a2b01261f2423386990d3e1dc435e801114a6189424283150026277451b839301321f4c29f81810312160a009c00f000e0274508801114a6025c47a8a2b01261f2434c870d1ef228da008c09d012e003c00388f5142228ac04987c90d3e1a1c06e89dd042e0052007c009013a025c01e801301ba036c008800f11ea27745158a11042e024c3e4869f0d0e005681f8a36801f0044004803d0026036c04b8015132a33b4007801c802b003424380110012004c01e80db01ba027404b8ba712ca320c058801503d9004600980dd013a025c00d801112c6080c5d2866b063a005a008c00d0036121c09d86230012004c05080e501ba025c0088973127226140f683d50d5e1bfc4be401185d2004400d401d8626004c06e800d01261f245d886990d4a33445e3401b8026037404b801b11e628a44ed80930f92085c34f8687207e28d200dc09d141d005635386ab0d12415c0068487013a005402d8c8e802b0e3c170809d012e01f4063905d054a14fc0214005813a32146578467018e32445a180b3078a001437b40138026027404b8a0f195a258c19080151956005c6ec8c80802f0274507800d0d321a9412e8daa802b027404b8963141e042c64682f117623202009c04d012e031c04189b1121e004656c831317622b42007c2e705d22652006c0010049002e0df8194801300048b18001005600243a5863506ca1dd4073909d09e2002c04e800d00da009c02a400d82f600bc0138167012603cc4ca400b800218d43a5801b029e040401a40098002079c000800700560acc15882ab01ce011a001caad151a2b2454e89070e7a006434d4001812e002400580011f0a0032000c0a700a20f5c00080150e66002400180b50326003c07f8049024612d4833822d06ce00e427882c704b5003e05a83d7014e064c028873309da42fc12d82c70592003a006c00b013a01441df80090146016400680110dd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26801 : (runProg 6 (evenMask 217) (s26801,get4 s26801 0) p26801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h79 h80 h84 h99 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4334 u102 102),Z7693,(R u1 Z3 1)⟩,⟨Z1191,(R Z5257 u79 79),Z1191,Z1191⟩,⟨(R Z2188 u108 108),(R (R Z5617 u102 102) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,Z6476,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z226 65),(R Z4543 u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,(R (R Z5338 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u45 Z2386 45),(R (R Z5722 u60 60) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3361,Z6758,Z3361,Z3361⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5077 u20 20) u84 84),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1532 93),Z5421,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2602 113),(R (R Z5829 u60 60) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3641,Z7040,Z3641,Z3641⟩⟩,⟨⟨(R Z906 u20 20),(R Z5171 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u99 Z1847 99),Z5511,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 Z2885 120),Z6102,(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨(R (R Z4126 u20 20) u84 84),Z7326,(R (R Z4126 u20 20) u84 84),(R (R Z4126 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4379,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1236 120),(R (R (R Z5277 u79 79) u102 102) u103 103),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5637,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6540,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4602 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5358 u20 20) u84 84),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5741,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3456,Z6846,Z3456,Z3456⟩⟩,⟨⟨(R Z564 u79 79),Z5097,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1569 29),(R Z5440 u60 60),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z5868,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3729,Z7099,Z3729,Z3729⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5196 u20 20) u79 79) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1938,Z5536,Z1938,Z1938⟩,⟨Z2946,Z6178,Z2946,Z2946⟩,⟨Z4186,Z7490,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4439 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,(R Z5297 u79 79),Z1315,Z1315⟩,⟨(R u109 Z2318 109),(R Z5663 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z6624,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4663 u60 60),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R Z5767 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z6905,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5120,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2742,Z6006,Z2742,Z2742⟩,⟨Z3799,Z7135,Z3799,Z3799⟩⟩,⟨⟨Z1108,(R Z5215 u79 79),Z1108,Z1108⟩,⟨Z2031,(R Z5559 u103 103),Z2031,Z2031⟩,⟨Z2987,Z6248,Z2987,Z2987⟩,⟨(R (R Z4223 u79 79) u103 103),Z7542,(R (R Z4223 u79 79) u103 103),(R (R Z4223 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4502 u60 60),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1358,(R (R Z5320 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u45 Z2335 45),(R Z5699 u60 60),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4730,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1500,(R (R Z5398 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z5802 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,Z6969,Z3585,Z3585⟩⟩,⟨⟨Z750,Z5143,Z750,Z750⟩,⟨(R u99 Z1811 99),(R Z5487 u103 103),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2810 u56 56),Z6055,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3866,Z7227,Z3866,Z3866⟩⟩,⟨⟨Z1148,(R Z5236 u79 79),Z1148,Z1148⟩,⟨Z2136,Z5580,Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z6420,(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨(R (R (R Z4278 u20 20) u84 84) u102 102),Z7595,(R (R (R Z4278 u20 20) u84 84) u102 102),(R (R (R Z4278 u20 20) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4343,Z7742,(R u1 Z10 1)⟩,⟨Z1197,(R Z5261 u79 79),Z1197,Z1197⟩,⟨Z2205,(R (R Z5622 u60 60) u102 102),Z2205,Z2205⟩,⟨Z3048,Z6484,Z3048,Z3048⟩⟩,⟨⟨Z244,Z4551,Z244,Z244⟩,⟨Z1406,(R (R Z5342 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2396 45),(R Z5726 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3397,Z6798,Z3397,Z3397⟩⟩,⟨⟨Z504,(R (R Z5081 u20 20) u84 84),Z504,Z504⟩,⟨(R u93 Z1536 93),Z5425,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2612 113),(R (R Z5836 u60 60) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩,⟨⟨Z928,Z5178,Z928,Z928⟩,⟨(R u99 Z1854 99),Z5522,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6121,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,⟨Z4142,Z7333,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4394,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5282 u60 60) u79 79) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z5646,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6552,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z300,(R Z4619 u102 102),Z300,Z300⟩,⟨Z1446,(R (R Z5363 u20 20) u84 84),Z1446,Z1446⟩,⟨(R u49 Z2494 49),Z5746,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3463,Z6870,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5103,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5446 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2666 120),Z5958,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3735,Z7105,Z3735,Z3735⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,Z5541,Z1947,Z1947⟩,⟨(R Z2970 u60 60),Z6192,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨(R Z4198 u79 79),Z7497,(R Z4198 u79 79),(R Z4198 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4458 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R (R Z5304 u60 60) u79 79),Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R Z5674 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z6664,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4683 u60 60),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5382 u20 20) u84 84) u102 102) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5782,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3531,Z6913,Z3531,Z3531⟩⟩,⟨⟨(R Z694 u16 16),Z5126,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨(R Z2757 u56 56),Z6014,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3816,Z7178,Z3816,Z3816⟩⟩,⟨⟨Z1119,(R Z5220 u79 79),Z1119,Z1119⟩,⟨(R u8 Z2039 8),(R Z5564 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2991,Z6274,Z2991,Z2991⟩,⟨(R Z4235 u79 79),Z7568,(R Z4235 u79 79),(R Z4235 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4515,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1368,(R (R Z5325 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u45 Z2339 45),(R Z5706 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6729,Z3325,Z3325⟩⟩,⟨⟨Z455,(R Z5060 u79 79),Z455,Z455⟩,⟨(R u29 Z1504 29),(R (R Z5403 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),(R Z5809 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5150,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5492,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u120 Z2820 120),Z6064,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3875,Z7242,Z3875,Z3875⟩⟩,⟨⟨Z1161,(R Z5240 u79 79),Z1161,Z1161⟩,⟨(R u44 Z2152 44),Z5593,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3029,Z6434,Z3029,Z3029⟩,⟨(R (R Z4294 u20 20) u84 84),Z7609,(R (R Z4294 u20 20) u84 84),(R (R Z4294 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4362,Z7806,(R u65 Z20 65)⟩,⟨Z1201,(R Z5266 u79 79),Z1201,Z1201⟩,⟨(R u99 Z2232 99),(R Z5626 u103 103),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3080,Z6502,Z3080,Z3080⟩⟩,⟨⟨(R u8 Z261 8),Z4567,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1410,(R (R Z5347 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2411 109),(R Z5731 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3424,Z6821,Z3424,Z3424⟩⟩,⟨⟨Z531,(R (R Z5086 u20 20) u84 84),Z531,Z531⟩,⟨(R u29 Z1555 29),Z5430,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),(R Z5850 u60 60),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,Z7062,Z3684,Z3684⟩⟩,⟨⟨(R Z933 u84 84),Z5185,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1870 u108 108),Z5526,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2895 49),Z6138,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4154 u102 102),Z7339,(R Z4154 u102 102),(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4414,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),(R Z5654 u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3169 64),Z6564,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4627 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u76 Z1455 76),(R (R Z5367 u20 20) u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2502 49),(R Z5754 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,Z6888,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5107 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R u113 Z2708 113),Z5978,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,Z7112,Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z5205 u20 20) u60 60) u79 79) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1980,Z5546,Z1980,Z1980⟩,⟨Z2976,Z6204,Z2976,Z2976⟩,⟨(R Z4206 u79 79),Z7506,(R Z4206 u79 79),(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4471,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,(R (R Z5311 u60 60) u79 79),Z1348,Z1348⟩,⟨(R u109 Z2326 109),(R Z5679 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3262 u128 128),Z6680,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4699 u60 60),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5387 u20 20) u60 60) u84 84) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R (R Z5791 u102 102) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3542,Z6924,Z3542,Z3542⟩⟩,⟨⟨(R u80 Z709 80),(R Z5135 u60 60),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1753,(R Z5476 u102 102),Z1753,Z1753⟩,⟨(R u120 Z2773 120),Z6030,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3830,Z7204,Z3830,Z3830⟩⟩,⟨⟨Z1137,(R Z5225 u79 79),Z1137,Z1137⟩,⟨(R u120 Z2073 120),Z5570,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2996,Z6370,Z2996,Z2996⟩,⟨(R Z4250 u79 79),Z7578,(R Z4250 u79 79),(R Z4250 u79 79)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4523 u103 103),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1380,(R (R Z5329 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2361 109),Z5712,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z6737,Z3335,Z3335⟩⟩,⟨⟨(R Z481 u12 12),(R Z5068 u79 79),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1508 29),(R (R (R Z5409 u20 20) u60 60) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R Z5816 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,Z6984,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z5498,Z1830,Z1830⟩,⟨(R u120 Z2869 120),Z6080,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3880,Z7278,Z3880,Z3880⟩⟩,⟨⟨Z1175,(R Z5246 u79 79),Z1175,Z1175⟩,⟨Z2171,(R Z5600 u103 103),Z2171,Z2171⟩,⟨Z3033,Z6450,Z3033,Z3033⟩,⟨(R (R Z4307 u20 20) u84 84),Z7637,(R (R Z4307 u20 20) u84 84),(R (R Z4307 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1215 8),(R Z5270 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2243 44),(R Z5631 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6514,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z281,(R (R Z4590 u102 102) u103 103),Z281,Z281⟩,⟨Z1414,(R (R Z5352 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5736,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3451,Z6840,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z542 76),(R Z5093 u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5856,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3710,Z7085,Z3710,Z3710⟩⟩,⟨⟨(R Z959 u20 20),Z5192,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1930,Z5532,Z1930,Z1930⟩,⟨(R u113 Z2933 113),Z6152,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4162,Z7356,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R (R Z5291 u79 79) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3206 u128 128),Z6614,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4646 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R Z5762 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z6893,Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5112 u60 60),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1646 80),Z5457,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2720 113),Z5990,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3793,Z7122,Z3793,Z3793⟩⟩,⟨⟨Z1095,(R Z5209 u79 79),Z1095,Z1095⟩,⟨Z2001,(R Z5554 u102 102),Z2001,Z2001⟩,⟨Z2983,Z6216,Z2983,Z2983⟩,⟨(R Z4215 u79 79),Z7523,(R Z4215 u79 79),(R Z4215 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,(R (R Z5316 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u45 Z2331 45),Z5688,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),Z6718,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4707,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R Z5797 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,Z6951,Z3566,Z3566⟩⟩,⟨⟨(R Z745 u16 16),(R Z5139 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1762 u97 97),(R Z5482 u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2787,Z6046,Z2787,Z2787⟩,⟨Z3854,Z7217,Z3854,Z3854⟩⟩,⟨⟨Z1144,(R Z5230 u79 79),Z1144,Z1144⟩,⟨(R u109 Z2115 109),Z5575,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3012,Z6402,Z3012,Z3012⟩,⟨(R (R Z4262 u20 20) u84 84),Z7589,(R (R Z4262 u20 20) u84 84),(R (R Z4262 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4531,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1390,(R (R Z5333 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2382,(R (R Z5717 u102 102) u103 103),Z2382,Z2382⟩,⟨Z3352,Z6743,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5073 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1528 93),(R (R (R Z5416 u20 20) u60 60) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2579 49),(R Z5822 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7013,Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5166 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1835 44),(R Z5506 u60 60),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2876 120),Z6088,(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3892,Z7312,Z3892,Z3892⟩⟩,⟨⟨Z1181,(R Z5252 u79 79),Z1181,Z1181⟩,⟨(R Z2183 u108 108),Z5606,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,Z6464,Z3038,Z3038⟩,⟨Z4318,Z7664,Z4318,Z4318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4338 u103 103),Z7695,(R u1 Z5 1)⟩,⟨Z1193,(R Z5258 u79 79),Z1193,Z1193⟩,⟨Z2189,(R Z5618 u102 102),Z2189,Z2189⟩,⟨Z3045,Z6478,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z227 65),Z4546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,(R (R Z5339 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2393 45),(R Z5723 u102 102),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3392,Z6769,Z3392,Z3392⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5078 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1533 93),(R Z5422 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),(R Z5830 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,Z7041,Z3671,Z3671⟩⟩,⟨⟨(R Z907 u20 20),Z5173,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u99 Z1848 99),Z5516,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6114,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z4130,Z7327,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4383,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u120 Z1242 120),(R (R Z5278 u79 79) u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5641,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6546,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4603 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u76 Z1442 76),(R (R (R Z5360 u20 20) u60 60) u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2490 49),Z5742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5099 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1580 93),Z5441,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u120 Z2659 120),(R Z5872 u60 60),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3730,Z7101,Z3730,Z3730⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5197 u20 20) u79 79) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1940,Z5537,Z1940,Z1940⟩,⟨Z2953,Z6184,Z2953,Z2953⟩,⟨Z4187,Z7491,Z4187,Z4187⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R Z5298 u79 79),Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R Z5664 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z6654,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4667,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R (R (R Z5379 u20 20) u60 60) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z5768,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z6906,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5121,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨Z2752,Z6008,Z2752,Z2752⟩,⟨Z3800,Z7146,Z3800,Z3800⟩⟩,⟨⟨Z1111,(R Z5216 u79 79),Z1111,Z1111⟩,⟨Z2032,(R Z5560 u103 103),Z2032,Z2032⟩,⟨Z2988,Z6256,Z2988,Z2988⟩,⟨(R Z4227 u79 79),Z7543,(R Z4227 u79 79),(R Z4227 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1359,(R (R Z5321 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u45 Z2336 45),Z5700,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z408 1),Z4731,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R (R (R Z5400 u20 20) u60 60) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3586,Z6971,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5145 u60 60),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5488,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u120 Z2815 120),Z6056,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3868,Z7235,Z3868,Z3868⟩⟩,⟨⟨Z1154,(R Z5237 u79 79),Z1154,Z1154⟩,⟨(R u44 Z2138 44),(R Z5584 u60 60),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3024 u60 60),Z6428,(R Z3024 u60 60),(R Z3024 u60 60)⟩,⟨(R (R Z4286 u20 20) u84 84),Z7606,(R (R Z4286 u20 20) u84 84),(R (R Z4286 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4347,Z7745,(R u1 Z11 1)⟩,⟨Z1198,(R Z5262 u79 79),Z1198,Z1198⟩,⟨(R Z2215 u35 35),(R Z5623 u102 102),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3049,Z6486,Z3049,Z3049⟩⟩,⟨⟨Z247,(R Z4555 u102 102),Z247,Z247⟩,⟨Z1407,(R (R (R Z5343 u20 20) u84 84) u102 102),Z1407,Z1407⟩,⟨(R u45 Z2397 45),(R Z5727 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩,⟨⟨Z510,(R (R Z5082 u20 20) u84 84),Z510,Z510⟩,⟨Z1552,Z5426,Z1552,Z1552⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z5837 u103 103),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3679,Z7056,Z3679,Z3679⟩⟩,⟨⟨(R Z930 u84 84),(R Z5180 u60 60),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,(R Z5523 u102 102),Z1856,Z1856⟩,⟨(R (R u120 Z2891 120) u128 128),Z6122,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,⟨Z4146,Z7335,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4395,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1266 29),(R (R Z5283 u79 79) u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2299 45),(R Z5650 u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6554,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4622 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u76 Z1449 76),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2496 49),(R Z5750 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,Z6872,Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5104,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1592 93),Z5448,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2671 120),Z5962,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3738,Z7107,Z3738,Z3738⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5201 u20 20) u79 79) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R Z5543 u103 103),Z1948,Z1948⟩,⟨(R Z2972 u60 60),Z6194,(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨(R Z4199 u79 79),Z7501,(R Z4199 u79 79),(R Z4199 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z5305 u79 79),Z1335,Z1335⟩,⟨(R u109 Z2323 109),(R Z5675 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),Z6674,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),Z4687,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1489 93),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R Z5786 u60 60),Z2522,Z2522⟩,⟨Z3533,Z6919,Z3533,Z3533⟩⟩,⟨⟨(R Z695 u16 16),Z5128,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,(R (R Z5473 u102 102) u103 103),Z1735,Z1735⟩,⟨(R u120 Z2762 120),Z6016,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3818,Z7182,Z3818,Z3818⟩⟩,⟨⟨Z1127,(R Z5221 u79 79),Z1127,Z1127⟩,⟨(R u8 Z2043 8),Z5566,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2993,Z6280,Z2993,Z2993⟩,⟨(R (R Z4242 u60 60) u79 79),Z7570,(R (R Z4242 u60 60) u79 79),(R (R Z4242 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4518 u102 102),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1369,(R (R Z5326 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z5707,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z6732,Z3326,Z3326⟩⟩,⟨⟨Z459,(R (R Z5064 u79 79) u102 102),Z459,Z459⟩,⟨(R u29 Z1505 29),(R (R (R Z5405 u20 20) u60 60) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R Z5810 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,Z6977,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z5157 u102 102) u103 103),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5493,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u120 Z2822 120),Z6070,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3877,Z7243,Z3877,Z3877⟩⟩,⟨⟨Z1167,(R Z5242 u79 79),Z1167,Z1167⟩,⟨Z2156,Z5596,Z2156,Z2156⟩,⟨Z3030,Z6436,Z3030,Z3030⟩,⟨(R (R Z4295 u20 20) u84 84),Z7610,(R (R Z4295 u20 20) u84 84),(R (R Z4295 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4363,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1203,(R Z5267 u79 79),Z1203,Z1203⟩,⟨(R u99 Z2233 99),(R Z5627 u103 103),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3082,Z6504,Z3082,Z3082⟩⟩,⟨⟨(R u8 Z262 8),Z4571,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1411,(R (R (R Z5349 u20 20) u60 60) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2420 109),Z5732,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,Z6823,Z3427,Z3427⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z5087 u20 20) u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5851 u60 60),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3686,Z7064,Z3686,Z3686⟩⟩,⟨⟨Z936,Z5186,Z936,Z936⟩,⟨(R u45 Z1873 45),Z5527,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),Z6146,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4155 u102 102),Z7340,(R Z4155 u102 102),(R Z4155 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R Z5655 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z6608,Z3183,Z3183⟩⟩,⟨⟨(R u8 Z309 8),(R Z4631 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u76 Z1458 76),(R (R Z5368 u20 20) u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u49 Z2505 49),(R Z5755 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z605 76),Z5108,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u64 Z1624 64),Z5454,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2713 113),Z5980,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,Z7113,Z3765,Z3765⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5206 u20 20) u79 79) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,Z5549,Z1987,Z1987⟩,⟨Z2978,Z6210,Z2978,Z2978⟩,⟨(R Z4207 u79 79),Z7507,(R Z4207 u79 79),(R Z4207 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4478 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,(R Z5312 u79 79),Z1349,Z1349⟩,⟨(R u109 Z2328 109),(R Z5682 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6692,Z3263,Z3263⟩⟩,⟨⟨(R u8 Z366 8),Z4702,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1493 93),(R (R (R Z5388 u20 20) u84 84) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z5793 u60 60) u102 102) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3543,Z6926,Z3543,Z3543⟩⟩,⟨⟨(R u80 Z712 80),Z5136,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z5478 u60 60) u102 102),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u120 Z2775 120),Z6031,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3843,Z7207,Z3843,Z3843⟩⟩,⟨⟨Z1140,(R (R Z5227 u79 79) u103 103),Z1140,Z1140⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5571,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2997,Z6372,Z2997,Z2997⟩,⟨(R Z4251 u79 79),Z7580,(R Z4251 u79 79),(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4526,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1382,(R (R Z5330 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u109 Z2362 109),(R Z5714 u60 60),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z6738,Z3337,Z3337⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5070 u60 60) u79 79),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5410 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,(R Z5817 u103 103),Z2575,Z2575⟩,⟨Z3617,Z6993,Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5162 u60 60) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1832 44),(R Z5500 u60 60),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2870 120),Z6082,(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3881,Z7280,Z3881,Z3881⟩⟩,⟨⟨Z1177,(R Z5248 u79 79),Z1177,Z1177⟩,⟨Z2179,Z5601,Z2179,Z2179⟩,⟨Z3034,Z6454,Z3034,Z3034⟩,⟨(R (R Z4310 u20 20) u84 84),Z7644,(R (R Z4310 u20 20) u84 84),(R (R Z4310 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4371,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5272 u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u44 Z2244 44),Z5633,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6520,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4591 u102 102) u103 103),Z290,Z290⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5353 u20 20) u84 84),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5737,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3452,Z6842,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z547 76),(R Z5094 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),Z5436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5861 u60 60),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3719,Z7087,Z3719,Z3719⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5193 u20 20) u79 79) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1931,(R Z5533 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2934 113),Z6154,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4166,Z7371,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4434 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z5293 u79 79),Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R Z5660 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u128 128),Z6616,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4647 u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2510 113),(R Z5763 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5113,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1654 u128 128),Z5458,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2726 113),Z5992,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3794,Z7129,Z3794,Z3794⟩⟩,⟨⟨Z1096,(R Z5211 u79 79),Z1096,Z1096⟩,⟨(R Z2002 u35 35),(R (R Z5556 u60 60) u102 102),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2984,Z6220,Z2984,Z2984⟩,⟨(R (R Z4218 u79 79) u102 102),Z7527,(R (R Z4218 u79 79) u102 102),(R (R Z4218 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4487,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,(R (R Z5317 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u45 Z2332 45),(R Z5690 u60 60),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),Z6719,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4722 u60 60),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z5799 u60 60) u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,Z6959,Z3575,Z3575⟩⟩,⟨⟨(R Z746 u16 16),(R Z5140 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5483 u103 103),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2803,Z6050,Z2803,Z2803⟩,⟨Z3855,Z7219,Z3855,Z3855⟩⟩,⟨⟨Z1145,(R (R Z5232 u60 60) u79 79),Z1145,Z1145⟩,⟨(R u109 Z2121 109),Z5576,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z6404,Z3018,Z3018⟩,⟨(R (R Z4266 u20 20) u84 84),Z7591,(R (R Z4266 u20 20) u84 84),(R (R Z4266 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4533,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,(R (R Z5334 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u45 Z2383 45),(R Z5718 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,Z6744,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5074 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1529 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2586 49),(R Z5823 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,Z7014,Z3635,Z3635⟩⟩,⟨⟨Z883,(R Z5167 u103 103),Z883,Z883⟩,⟨(R u44 Z1836 44),(R Z5507 u60 60),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2878 120),Z6092,(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨(R (R Z3911 u20 20) u84 84),Z7320,(R (R Z3911 u20 20) u84 84),(R (R Z3911 u20 20) u84 84)⟩⟩,⟨⟨Z1182,(R Z5253 u79 79),Z1182,Z1182⟩,⟨(R Z2184 u108 108),Z5607,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,Z6470,Z3041,Z3041⟩,⟨Z4322,Z7689,Z4322,Z4322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4339 u103 103),Z7706,(R u1 Z6 1)⟩,⟨Z1195,(R (R Z5259 u79 79) u102 102),Z1195,Z1195⟩,⟨(R u44 Z2193 44),(R Z5619 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3046,Z6480,Z3046,Z3046⟩⟩,⟨⟨(R u65 Z232 65),Z4547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R (R Z5340 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u45 Z2394 45),(R Z5724 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3393,Z6771,Z3393,Z3393⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5079 u20 20) u84 84) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1534 93),(R Z5423 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5831 u103 103),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3672,Z7042,Z3672,Z3672⟩⟩,⟨⟨Z908,(R Z5175 u60 60),Z908,Z908⟩,⟨(R u99 Z1850 99),Z5520,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6118,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,⟨Z4134,Z7328,Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z35,(R Z4390 u103 103),Z35,Z35⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5279 u79 79) u102 102),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z5644 u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6548,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4611 u60 60) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1443,(R (R Z5361 u20 20) u84 84),Z1443,Z1443⟩,⟨(R u49 Z2492 49),(R Z5744 u60 60),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,Z6860,Z3460,Z3460⟩⟩,⟨⟨(R u76 Z593 76),Z5100,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1581 93),Z5442,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 Z2660 120),Z5954,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3732,Z7102,Z3732,Z3732⟩⟩,⟨⟨Z988,(R (R (R Z5198 u20 20) u79 79) u84 84),Z988,Z988⟩,⟨Z1943,(R Z5539 u60 60),Z1943,Z1943⟩,⟨Z2965,Z6186,Z2965,Z2965⟩,⟨(R (R (R Z4190 u20 20) u79 79) u84 84),Z7493,(R (R (R Z4190 u20 20) u79 79) u84 84),(R (R (R Z4190 u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4447,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z5300 u60 60) u79 79),Z1322,Z1322⟩,⟨(R u109 Z2320 109),Z5667,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6656,Z3237,Z3237⟩⟩,⟨⟨(R u8 Z354 8),Z4671,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1486 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z5771 u60 60),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z6907,Z3527,Z3527⟩⟩,⟨⟨Z671,(R Z5124 u60 60),Z671,Z671⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨Z2754,Z6010,Z2754,Z2754⟩,⟨Z3811,Z7161,Z3811,Z3811⟩⟩,⟨⟨Z1114,(R Z5217 u79 79),Z1114,Z1114⟩,⟨(R u8 Z2034 8),(R Z5561 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2989,Z6264,Z2989,Z2989⟩,⟨(R Z4231 u79 79),Z7544,(R Z4231 u79 79),(R Z4231 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4507,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R (R Z5322 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z5701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z6726,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5057 u20 20) u79 79) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R (R Z5401 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),(R Z5806 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,Z6972,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5146,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5489,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u120 Z2817 120),Z6060,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3873,Z7238,Z3873,Z3873⟩⟩,⟨⟨Z1155,(R (R Z5238 u79 79) u102 102),Z1155,Z1155⟩,⟨(R u44 Z2150 44),(R Z5585 u60 60),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3026,Z6430,Z3026,Z3026⟩,⟨(R (R Z4291 u20 20) u84 84),Z7607,(R (R Z4291 u20 20) u84 84),(R (R Z4291 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4351,Z7756,(R u1 Z18 1)⟩,⟨Z1199,(R Z5263 u79 79),Z1199,Z1199⟩,⟨(R u99 Z2229 99),(R Z5624 u102 102),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3050,Z6488,Z3050,Z3050⟩⟩,⟨⟨(R u8 Z249 8),(R Z4559 u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1408,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2398 45),(R (R Z5729 u60 60) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3417,Z6818,Z3417,Z3417⟩⟩,⟨⟨Z512,(R (R Z5083 u20 20) u84 84),Z512,Z512⟩,⟨Z1553,(R Z5428 u60 60),Z1553,Z1553⟩,⟨(R u113 Z2614 113),(R Z5844 u60 60),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,Z7058,Z3680,Z3680⟩⟩,⟨⟨(R Z931 u84 84),Z5182,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1857,(R Z5524 u103 103),Z1857,Z1857⟩,⟨(R (R u120 Z2892 120) u128 128),Z6130,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,⟨Z4147,Z7337,Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1267 29),(R (R Z5284 u79 79) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2300 45),(R Z5651 u60 60),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6556,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4623 u103 103),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u76 Z1451 76),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2497 49),(R Z5751 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,Z6884,Z3465,Z3465⟩⟩,⟨⟨(R u76 Z599 76),Z5105,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1594 93),Z5449,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2678 u84 84),Z5964,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3741,Z7108,Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5544,Z1949,Z1949⟩,⟨Z2973,Z6196,Z2973,Z2973⟩,⟨(R Z4202 u79 79),Z7502,(R Z4202 u79 79),(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨Z87,Z4467,Z87,Z87⟩,⟨Z1342,(R Z5306 u79 79),Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R (R Z5677 u60 60) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),Z6676,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u8 Z360 8),Z4691,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1490 93),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z5788,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z6920,Z3536,Z3536⟩⟩,⟨⟨Z696,(R Z5129 u102 102),Z696,Z696⟩,⟨Z1736,(R Z5474 u102 102),Z1736,Z1736⟩,⟨(R u120 Z2764 120),Z6018,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3820,Z7202,Z3820,Z3820⟩⟩,⟨⟨Z1133,(R Z5223 u79 79),Z1133,Z1133⟩,⟨(R u8 Z2045 8),Z5567,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2994,Z6354,Z2994,Z2994⟩,⟨(R (R Z4243 u60 60) u79 79),Z7572,(R (R Z4243 u60 60) u79 79),(R (R Z4243 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4519 u102 102),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1370,(R (R Z5327 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u109 Z2358 109),(R Z5708 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,Z6735,Z3328,Z3328⟩⟩,⟨⟨Z466,(R Z5066 u79 79),Z466,Z466⟩,⟨(R u29 Z1506 29),(R (R Z5406 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),(R (R Z5814 u60 60) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z6979,Z3613,Z3613⟩⟩,⟨⟨Z830,(R Z5158 u102 102),Z830,Z830⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R Z2839 u103 103),Z6072,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3878,Z7251,Z3878,Z3878⟩⟩,⟨⟨Z1169,(R (R Z5244 u60 60) u79 79),Z1169,Z1169⟩,⟨Z2161,Z5598,Z2161,Z2161⟩,⟨Z3031,Z6440,Z3031,Z3031⟩,⟨(R (R (R Z4302 u20 20) u60 60) u84 84),Z7633,(R (R (R Z4302 u20 20) u60 60) u84 84),(R (R (R Z4302 u20 20) u60 60) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1204 8),(R (R Z5268 u79 79) u102 102),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u99 Z2235 99),(R (R Z5629 u60 60) u103 103),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3087,Z6510,Z3087,Z3087⟩⟩,⟨⟨(R u8 Z263 8),(R Z4579 u60 60),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1412,(R (R Z5350 u20 20) u84 84),Z1412,Z1412⟩,⟨(R (R Z2433 u79 79) u103 103),Z5733,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3428,Z6826,Z3428,Z3428⟩⟩,⟨⟨(R Z536 u12 12),Z5089,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,(R Z5854 u60 60),Z2628,Z2628⟩,⟨Z3688,Z7065,Z3688,Z3688⟩⟩,⟨⟨Z953,(R Z5190 u60 60),Z953,Z953⟩,⟨(R u109 Z1917 109),(R Z5529 u60 60),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),Z6148,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4158 u103 103),Z7343,(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4419,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5289 u60 60) u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),Z5656,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3202,Z6610,Z3202,Z3202⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4639 u60 60) u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1461 u84 84),(R (R (R Z5370 u20 20) u60 60) u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u113 Z2506 113),(R Z5759 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z6890,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5109,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1627 u16 16),(R Z5455 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2714 113),Z5982,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3767,Z7118,Z3767,Z3767⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z5207 u20 20) u79 79) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1998 u35 35),Z5550,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2979,Z6212,Z2979,Z2979⟩,⟨(R Z4210 u79 79),Z7512,(R Z4210 u79 79),(R Z4210 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4482 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1352,(R (R Z5313 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2329,(R (R Z5684 u60 60) u103 103),Z2329,Z2329⟩,⟨(R u64 Z3267 64),Z6713,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u8 Z369 8),Z4703,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1494 93),(R (R (R Z5389 u20 20) u84 84) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),(R (R Z5794 u102 102) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3547,Z6947,Z3547,Z3547⟩⟩,⟨⟨Z715,Z5137,Z715,Z715⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5479 u102 102),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2778,Z6034,Z2778,Z2778⟩,⟨Z3848,Z7209,Z3848,Z3848⟩⟩,⟨⟨Z1142,(R Z5228 u79 79),Z1142,Z1142⟩,⟨(R u45 Z2084 45),Z5572,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2998,Z6382,Z2998,Z2998⟩,⟨(R (R Z4254 u20 20) u84 84),Z7582,(R (R Z4254 u20 20) u84 84),(R (R Z4254 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4527,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1383,(R (R (R Z5331 u20 20) u84 84) u102 102),Z1383,Z1383⟩,⟨(R u109 Z2365 109),Z5715,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,Z6740,Z3339,Z3339⟩⟩,⟨⟨(R Z483 u12 12),(R Z5071 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),(R (R Z5411 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2576 49),(R (R Z5820 u60 60) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5163 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1833 44),Z5501,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2872 120),Z6084,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3884,Z7308,Z3884,Z3884⟩⟩,⟨⟨Z1179,(R (R Z5250 u79 79) u103 103),Z1179,Z1179⟩,⟨Z2180,Z5603,Z2180,Z2180⟩,⟨Z3035,Z6456,Z3035,Z3035⟩,⟨(R (R Z4311 u20 20) u84 84),Z7646,(R (R Z4311 u20 20) u84 84),(R (R Z4311 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4374,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1229,(R Z5275 u79 79),Z1229,Z1229⟩,⟨(R u44 Z2247 44),(R Z5635 u60 60),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3102 u108 108),Z6524,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4594 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5355 u20 20) u84 84) u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u80 Z2470 80),Z5738,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3454,Z6844,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z548 76),Z5095,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5866 u60 60),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3725,Z7095,Z3725,Z3725⟩⟩,⟨⟨Z962,(R (R (R Z5194 u20 20) u79 79) u84 84),Z962,Z962⟩,⟨Z1936,(R Z5534 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2939 113),Z6156,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4171,Z7383,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4435 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,(R (R Z5295 u60 60) u79 79),Z1309,Z1309⟩,⟨(R u109 Z2316 109),Z5661,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3208 u128 128),Z6620,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4651,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),(R (R Z5765 u60 60) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5114,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,Z5998,Z2731,Z2731⟩,⟨Z3795,Z7131,Z3795,Z3795⟩⟩,⟨⟨Z1099,(R Z5212 u79 79),Z1099,Z1099⟩,⟨(R Z2003 u35 35),(R Z5557 u102 102),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2985,Z6224,Z2985,Z2985⟩,⟨(R (R Z4219 u79 79) u102 102),Z7540,(R (R Z4219 u79 79) u102 102),(R (R Z4219 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R (R (R Z5318 u20 20) u84 84) u102 102),Z1356,Z1356⟩,⟨(R u45 Z2333 45),(R Z5695 u60 60),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6720,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4723 u60 60),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),(R Z5800 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3581,Z6961,Z3581,Z3581⟩⟩,⟨⟨(R Z747 u16 16),Z5141,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u99 Z1799 99),(R (R Z5485 u60 60) u103 103),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2807,Z6052,Z2807,Z2807⟩,⟨Z3857,Z7221,Z3857,Z3857⟩⟩,⟨⟨Z1146,(R Z5233 u79 79),Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R Z5578 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3020 u60 60),Z6412,(R Z3020 u60 60),(R Z3020 u60 60)⟩,⟨(R (R Z4270 u20 20) u84 84),Z7592,(R (R Z4270 u20 20) u84 84),(R (R Z4270 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z218,Z4534,Z218,Z218⟩,⟨Z1392,(R (R Z5335 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u45 Z2384 45),(R Z5719 u102 102),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3357,Z6746,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5075 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1530 93),Z5419,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),(R (R Z5825 u60 60) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3637,Z7025,Z3637,Z3637⟩⟩,⟨⟨Z900,(R (R Z5169 u60 60) u103 103),Z900,Z900⟩,⟨(R u44 Z1838 44),Z5508,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2879 120),Z6094,(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨(R Z4122 u79 79),Z7322,(R Z4122 u79 79),(R Z4122 u79 79)⟩⟩,⟨⟨Z1184,(R (R Z5255 u60 60) u79 79),Z1184,Z1184⟩,⟨(R Z2185 u108 108),(R Z5608 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3042,Z6472,Z3042,Z3042⟩,⟨Z4326,Z7691,Z4326,Z4326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4342,Z7721,(R u1 Z9 1)⟩,⟨Z1196,(R (R Z5260 u79 79) u103 103),Z1196,Z1196⟩,⟨(R u44 Z2199 44),(R Z5620 u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3047,Z6482,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z233 65),Z4550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,(R (R Z5341 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u45 Z2395 45),(R Z5725 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z6773,Z3395,Z3395⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5080 u20 20) u84 84) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2605 113),(R (R Z5835 u60 60) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,Z7054,Z3675,Z3675⟩⟩,⟨⟨Z927,Z5176,Z927,Z927⟩,⟨(R u99 Z1851 99),Z5521,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u120 Z2889 120),Z6120,(R u120 Z2889 120),(R u120 Z2889 120)⟩,⟨Z4138,Z7330,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4391 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R (R Z5280 u79 79) u102 102),Z1254,Z1254⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5645,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6550,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4615 u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u76 Z1445 76),(R (R Z5362 u20 20) u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2493 49),Z5745,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,Z6861,Z3462,Z3462⟩⟩,⟨⟨(R u76 Z594 76),Z5101,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1583 93),Z5443,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 Z2665 120),Z5956,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3733,Z7103,Z3733,Z3733⟩⟩,⟨⟨Z1042,(R (R (R (R Z5199 u20 20) u79 79) u84 84) u102 102),Z1042,Z1042⟩,⟨Z1946,Z5540,Z1946,Z1946⟩,⟨(R Z2969 u60 60),Z6188,(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨(R Z4194 u79 79),Z7495,(R Z4194 u79 79),(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R Z5302 u79 79),Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R Z5672 u102 102) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3255,Z6660,Z3255,Z3255⟩⟩,⟨⟨(R u8 Z356 8),Z4675,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1487 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),Z5778,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z6911,Z3528,Z3528⟩⟩,⟨⟨(R Z692 u16 16),Z5125,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1733,Z5467,Z1733,Z1733⟩,⟨(R Z2755 u56 56),Z6012,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3813,Z7176,Z3813,Z3813⟩⟩,⟨⟨Z1116,(R (R Z5219 u60 60) u79 79),Z1116,Z1116⟩,⟨(R u8 Z2037 8),(R (R Z5563 u60 60) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2990,Z6272,Z2990,Z2990⟩,⟨(R Z4234 u79 79),Z7552,(R Z4234 u79 79),(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4510,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1362,(R (R (R Z5324 u20 20) u60 60) u84 84),Z1362,Z1362⟩,⟨(R u45 Z2338 45),(R Z5705 u60 60),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3324,Z6728,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),(R Z5058 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),(R (R Z5402 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),(R (R Z5808 u60 60) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,Z6974,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z819 80),Z5147,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5491 u60 60),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u120 Z2818 120),Z6062,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3874,Z7240,Z3874,Z3874⟩⟩,⟨⟨Z1158,(R (R Z5239 u79 79) u103 103),Z1158,Z1158⟩,⟨(R u44 Z2151 44),Z5586,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3028,Z6432,Z3028,Z3028⟩,⟨(R (R Z4293 u20 20) u84 84),Z7608,(R (R Z4293 u20 20) u84 84),(R (R Z4293 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4358 u60 60),Z7805,(R u65 Z19 65)⟩,⟨Z1200,(R (R Z5265 u60 60) u79 79),Z1200,Z1200⟩,⟨(R u99 Z2230 99),(R Z5625 u103 103),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3051,Z6496,Z3051,Z3051⟩⟩,⟨⟨Z255,Z4563,Z255,Z255⟩,⟨Z1409,(R (R Z5345 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R Z5730 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,Z6819,Z3422,Z3422⟩⟩,⟨⟨Z529,(R (R (R Z5085 u20 20) u60 60) u84 84),Z529,Z529⟩,⟨(R u29 Z1554 29),Z5429,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5846,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3682,Z7060,Z3682,Z3682⟩⟩,⟨⟨(R Z932 u84 84),(R Z5184 u60 60),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1860,Z5525,Z1860,Z1860⟩,⟨Z2893,Z6132,Z2893,Z2893⟩,⟨Z4151,Z7338,Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4410 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z5653,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z6560,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z306 8),(R Z4626 u103 103),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1452,(R (R Z5366 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2500 49),Z5752,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,Z6887,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5106 u102 102),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1604 u79 79),(R Z5451 u60 60),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2682 49),Z5974,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3756,Z7110,Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5203 u20 20) u79 79) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z5545,Z1950,Z1950⟩,⟨Z2975,Z6202,Z2975,Z2975⟩,⟨(R Z4203 u79 79),Z7504,(R Z4203 u79 79),(R Z4203 u79 79)⟩⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨Z1347,(R (R Z5310 u60 60) u79 79),Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R Z5678 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),Z6678,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4698 u60 60),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1491 93),(R (R (R Z5385 u20 20) u84 84) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R (R Z5790 u102 102) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z6922,Z3540,Z3540⟩⟩,⟨⟨(R u80 Z708 80),Z5133,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1737,(R Z5475 u102 102),Z1737,Z1737⟩,⟨(R u120 Z2771 120),Z6020,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3823,Z7203,Z3823,Z3823⟩⟩,⟨⟨Z1134,(R Z5224 u79 79),Z1134,Z1134⟩,⟨(R u8 Z2048 8),(R Z5569 u60 60),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2995,Z6362,Z2995,Z2995⟩,⟨(R Z4247 u79 79),Z7574,(R Z4247 u79 79),(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨Z141,(R Z4522 u103 103),Z141,Z141⟩,⟨Z1374,(R (R Z5328 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u109 Z2359 109),(R Z5709 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z6736,Z3333,Z3333⟩⟩,⟨⟨Z478,(R Z5067 u79 79),Z478,Z478⟩,⟨(R u29 Z1507 29),(R (R Z5407 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),(R (R Z5815 u60 60) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z6982,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1829 44),(R Z5496 u60 60),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2867 120),Z6078,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3879,Z7266,Z3879,Z3879⟩⟩,⟨⟨Z1172,(R Z5245 u79 79),Z1172,Z1172⟩,⟨Z2170,(R Z5599 u102 102),Z2170,Z2170⟩,⟨Z3032,Z6444,Z3032,Z3032⟩,⟨(R (R Z4306 u20 20) u84 84),Z7635,(R (R Z4306 u20 20) u84 84),(R (R Z4306 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4367,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1209 8),(R (R Z5269 u79 79) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2238 u108 108),(R Z5630 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6512,Z3093,Z3093⟩⟩,⟨⟨Z267,Z4587,Z267,Z267⟩,⟨Z1413,(R (R Z5351 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2435,(R Z5735 u60 60),Z2435,Z2435⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩,⟨⟨(R Z537 u12 12),Z5091,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1564 29),(R Z5434 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5855,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3707,Z7066,Z3707,Z3707⟩⟩,⟨⟨(R Z958 u20 20),(R Z5191 u60 60),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z5531,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R u113 Z2928 113),Z6150,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z4159 u103 103),Z7347,(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),Z5657,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3205 u128 128),Z6612,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z320,(R Z4643 u103 103),Z320,Z320⟩,⟨(R u29 Z1468 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R Z5760 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z6891,Z3495,Z3495⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5110,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u80 Z1640 80),(R Z5456 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2719 113),Z5984,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3773,Z7120,Z3773,Z3773⟩⟩,⟨⟨Z1091,(R Z5208 u79 79),Z1091,Z1091⟩,⟨(R Z1999 u35 35),(R Z5553 u102 102),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2982,Z6214,Z2982,Z2982⟩,⟨(R Z4211 u79 79),Z7514,(R Z4211 u79 79),(R Z4211 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4483 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R (R Z5314 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u45 Z2330 45),(R Z5685 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3268 64),Z6715,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4706,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1495 93),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R Z5796 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z6949,Z3564,Z3564⟩⟩,⟨⟨Z722,Z5138,Z722,Z722⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5480 u102 102),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2785 u102 102),Z6036,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3850,Z7215,Z3850,Z3850⟩⟩,⟨⟨Z1143,(R Z5229 u79 79),Z1143,Z1143⟩,⟨(R u109 Z2110 109),(R Z5574 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6386,Z2999,Z2999⟩,⟨(R (R Z4258 u20 20) u84 84),Z7584,(R (R Z4258 u20 20) u84 84),(R (R Z4258 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4530,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1389,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1389,Z1389⟩,⟨(R Z2381 u102 102),Z5716,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩,⟨⟨(R Z485 u12 12),(R Z5072 u79 79),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1527 93),(R (R (R Z5415 u20 20) u60 60) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),(R Z5821 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7010,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨(R u120 Z2873 120),Z6086,(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3887,Z7310,Z3887,Z3887⟩⟩,⟨⟨Z1180,(R Z5251 u79 79),Z1180,Z1180⟩,⟨Z2182,(R Z5605 u60 60),Z2182,Z2182⟩,⟨Z3037,Z6462,Z3037,Z3037⟩,⟨Z4314,Z7661,Z4314,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1231 120),(R Z5276 u79 79),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2253 44),Z5636,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6538,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4595 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5356 u20 20) u84 84),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u80 Z2476 80),(R Z5740 u60 60),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3455,Z6845,Z3455,Z3455⟩⟩,⟨⟨Z554,Z5096,Z554,Z554⟩,⟨(R u29 Z1568 29),Z5438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5867 u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3726,Z7097,Z3726,Z3726⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5195 u20 20) u79 79) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨Z2942,Z6160,Z2942,Z2942⟩,⟨Z4183,Z7489,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4438 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1310,(R Z5296 u79 79),Z1310,Z1310⟩,⟨(R u109 Z2317 109),Z5662,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z6622,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4655,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1483 29),(R (R Z5375 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),(R Z5766 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z6903,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5118 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5461 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,Z6000,Z2734,Z2734⟩,⟨Z3797,Z7132,Z3797,Z3797⟩⟩,⟨⟨Z1107,(R (R Z5213 u79 79) u102 102),Z1107,Z1107⟩,⟨Z2030,(R Z5558 u102 102),Z2030,Z2030⟩,⟨Z2986,Z6246,Z2986,Z2986⟩,⟨(R (R Z4222 u79 79) u103 103),Z7541,(R (R Z4222 u79 79) u103 103),(R (R Z4222 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2334 45),Z5696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z6721,Z3317,Z3317⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4726 u60 60),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),(R Z5801 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3582,Z6963,Z3582,Z3582⟩⟩,⟨⟨(R Z748 u16 16),Z5142,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u99 Z1800 99),(R Z5486 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2809 u56 56),Z6054,(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3861,Z7223,Z3861,Z3861⟩⟩,⟨⟨Z1147,(R Z5234 u79 79),Z1147,Z1147⟩,⟨(R Z2133 u97 97),Z5579,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3022 u60 60),Z6418,(R Z3022 u60 60),(R Z3022 u60 60)⟩,⟨(R (R Z4274 u20 20) u84 84),Z7593,(R (R Z4274 u20 20) u84 84),(R (R Z4274 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4535,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,(R (R (R Z5337 u20 20) u60 60) u84 84),Z1393,Z1393⟩,⟨(R u45 Z2385 45),(R Z5720 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z6754,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5076 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z5827 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,Z7037,Z3639,Z3639⟩⟩,⟨⟨(R Z904 u20 20),(R Z5170 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u99 Z1845 99),Z5510,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u120 Z2882 120),Z6096,(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨(R Z4123 u79 79),Z7324,(R Z4123 u79 79),(R Z4123 u79 79)⟩⟩,⟨⟨Z1186,(R Z5256 u79 79),Z1186,Z1186⟩,⟨(R Z2186 u108 108),(R Z5609 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3043,Z6474,Z3043,Z3043⟩,⟨Z4327,Z7692,Z4327,Z4327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26801 ok26801)
