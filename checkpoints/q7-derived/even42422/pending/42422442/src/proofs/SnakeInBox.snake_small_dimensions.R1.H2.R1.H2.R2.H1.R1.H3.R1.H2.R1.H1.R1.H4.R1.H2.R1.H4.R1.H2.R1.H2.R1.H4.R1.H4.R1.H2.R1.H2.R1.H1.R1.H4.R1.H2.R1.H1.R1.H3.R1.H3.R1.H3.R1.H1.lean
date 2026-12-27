import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8781532975879558823974) (lf 57349)) (node (lf 819750800901554310) (lf 1144026466477916236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 9371756731943835041836) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 11007123492) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 3285391) (lf 1153035866970128452) (lf 9740205143286557491204)) (node (lf 7010555477762724118670) (lf 9297942723055982067736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 9371954891426951331886) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 13154607172) (lf 8523735143) (lf 8523735143))) (node (node (lf 10109185075051545919507) (lf 783715955829489692) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135802505339063) (lf 7084333436405832597532) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 9372081002112122585152) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 8707610875103090622472) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759285257) (lf 1144008871808360492) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 112161863598126) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 17249067201) (lf 1153051256509267982) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597579) (lf 3547567) (lf 107763951239216) (lf 1597579)) (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8265042159511796252716) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3441021) (lf 134153707094086) (lf 13624270987)) (node (lf 105564995961004) (lf 7379562404179991855128) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 8265042163909842763828) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 16845946950) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 1008892084880957468) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 9371756723147742019612) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 9298113888429124780108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 17180983304) (lf 17248985321) (lf 17248985321))) (node (node (lf 1946329101) (lf 954862082686738484) (lf 1946329101) (lf 1946329101)) (node (lf 532543) (lf 109963377180726) (lf 532543) (lf 532543)) (node (lf 16980353181) (lf 1130511268139532302) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 127553281785876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 134152230699056) (lf 11074084997)) (node (lf 130304812916909) (lf 8264843990133075312664) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 9372080991117006307372) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1130511270421233712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988677) (lf 10939990040) (lf 8781695128555888640080) (lf 11610988677)) (node (lf 31339638464533) (lf 9371900836136794882072) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 9298023804341949300790) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 1130534362313244752) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 8265042150715703230492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122609976533143) (lf 698134917183275016) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 8707754992490189996044) (lf 2089211) (lf 2089211))) (node (node (lf 794689) (lf 1144014369366499382) (lf 794689) (lf 794689)) (node (lf 4362575929) (lf 123158724870216) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 1130504671472320532) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 107762206408726) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8781587028970692018232) (lf 4765048839)) (node (lf 34637770711055) (lf 6641602569237720039448) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 9298023799943902789678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 882806692436803640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11879440525) (lf 954846689523949592) (lf 1153052362060709992) (lf 11879440525)) (node (lf 9002857885867424759972) (lf 123155772080156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 9298059838636526469184) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 1071984265065775208) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 9372080982320913285148) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 698139315498287116) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 96766553096206) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 1135012667535679552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130512368188047382) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 108862657576996) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8707800042780114944038) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 8264961094718503436332) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 3482023) (lf 134153572876356) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 7379508360984463310872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 1130531062973005892) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 9298077857433082495048) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 8781478916191355863048) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 918829992434565166) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 138550143057966) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 1098963530625744908) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 1153003977911222292) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3342661) (lf 108863462883376) (lf 1089541)) (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 7896125292435443646508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3359103) (lf 1153049061244076102) (lf 42333143932939)) (node (lf 7717953587) (lf 8265006119719660945432) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315529777) (lf 1130533262130511942) (lf 7315529777) (lf 7315529777))) (node (node (lf 86321931657349) (lf 1144003926019784732) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405158271937331224) (lf 8264961085922410414108) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002017000365523092) (lf 9298167931624653324364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134952) (lf 1153051256106614792) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 846763051944411276) (lf 1008905279020490804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 139653010940118) (lf 1130517865209397262) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 8781695110963702595632) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 95667712540696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 9371756733043346669614) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 1130517867491098672) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758734477) (lf 810737553325326360) (lf 129757942218856) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 9298167903037351002136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050555918) (lf 7822338321638029361206) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2007157) (lf 15838961772) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 13691543628) (lf 3691192343) (lf 3691192343)) (node (lf 417835) (lf 7896125283639350624284) (lf 417835) (lf 417835)) (node (lf 1108007568553951382) (lf 891797947497889800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675347548) (lf 127552744914956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092313) (lf 918839888039215168) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744817) (lf 123158993305676) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 10403086356) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 114359276273686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 130854232637496) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 7822194189957278826520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 8265042160611307880494) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 16845832248) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14027202703) (lf 1008889885857701912) (lf 14027202703) (lf 14027202703)) (node (lf 9002857885867424645268) (lf 6641602571436743295004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 8265060184905422045248) (lf 123159329734856) (lf 123159329734856)) (node (lf 134705544077493) (lf 1130534364192292972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026202252887867526) (lf 864785697394393132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 105564659515436) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 747682759690207244) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529086) (lf 8781532962685419290638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810742502000967812) (lf 1144021520621748288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1044920335768289302) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 129753378816036) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 130853024677926) (lf 1335429)) (node (lf 7181033515) (lf 1144030862041055299) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 7822284272944942678060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1130538757407031332) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 3252619) (lf 1153051260133146692) (lf 110511187370117)) (node (lf 3288719405) (lf 8264952076524132401176) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 918823944650850332) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 6715425576528734748700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 9371900862525073948744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310192311) (lf 108860778528776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101165338640532) (lf 819754099167117364) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091061) (lf 109963242962996) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 698140415144149006) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 7674674278363839266836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1153030368069730352) (lf 1409392645)) (node (lf 97318390292645) (lf 6420169582758764707864) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 1153052359779008582) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260282928) (lf 1130538759688732742) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 7527136358968959959068) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 9298167936022699835476) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999036600) (lf 7305649320498383061004) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 8117414155484147122316) (lf 1144013269854871604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 1130531059349127182) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244301) (lf 8781442895090918227990) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1153051258790969392) (lf 1105927)) (node (lf 8707709974640019669132) (lf 109961363914776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 7896026214343152943150) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1130531061630828592) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 864774695835664408) (lf 134156257230956) (lf 112711552966797)) (node (lf 134702322573477) (lf 95667980976156) (lf 134702322573477) (lf 134702322573477)) (node (lf 663629) (lf 9371864823832450269238) (lf 663629) (lf 663629)) (node (lf 13724904574675183108148) (lf 16375832692) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 10402988040) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 8781713105571002810380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 869299194305118384) (lf 123159530176596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351)) (node (lf 3211553) (lf 130851950936086) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1153051259327840312) (lf 11208417415)) (node (lf 105015240155303) (lf 9371720692151699734552) (lf 105015240155303) (lf 105015240155303)) (node (lf 876619) (lf 7896125293534955274286) (lf 876619) (lf 876619)) (node (lf 1135037413930598604) (lf 1130538758749208632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14027202697) (lf 1135014318682636312) (lf 14027202697) (lf 14027202697)) (node (lf 65424767508519) (lf 7527046286976412385308) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933395) (lf 8265096213702441074752) (lf 5704933395) (lf 5704933395)) (node (lf 69826975031351) (lf 81372987424776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910037) (lf 918828887084392492) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 8781587005880947834894) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 954875276826345539) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 6715425585324827770924) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 747687708499165220) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 8781713118765142343716) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8707691961886615994416) (lf 1335431)) (node (lf 11745452171) (lf 1135024762163740739) (lf 11745452171) (lf 11745452171)) (node (lf 6912811079) (lf 9371810775139363586092) (lf 6912811079) (lf 6912811079)) (node (lf 7449927751) (lf 882796796832153638) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3219847) (lf 8781587036667273412678) (lf 9597722763)) (node (lf 106114751783085) (lf 7527091320773662916632) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323595) (lf 9371810779537410097204) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 936857584546742342) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801187861) (lf 954848888547205148) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7822230220953321111580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 9371954905720602493000) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 129751499767816) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286299) (lf 900818892459933748) (lf 1286299) (lf 1286299)) (node (lf 9298023808193998979228) (lf 123157382692916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353237) (lf 792718756098211854) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 8781532965983954173972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 8781587024572645507120) (lf 4630683653)) (node (lf 130303739125901) (lf 7379400274593406222360) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 9298122878036193493036) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 139651063988259) (lf 134154378182736) (lf 95118293049483)) (node (lf 1482805) (lf 9371864807339775852568) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 7379562420672666271798) (lf 5436399631) (lf 5436399631)) (node (lf 7986896979) (lf 1044949473161969744) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 9298023790048298139676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1540295949585891350) (lf 9372081019704308629600) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507))) (node (node (lf 532509) (lf 954863182198366262) (lf 532509) (lf 532509)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1130538755930636302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277079) (lf 101165136543766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 108863999754296) (lf 4764803079)) (node (lf 26941189316623) (lf 123155503644696) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 7527136368864564609070) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 1130534360165761072) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745222795) (lf 918823944382414872) (lf 17181818990) (lf 11745222795)) (node (lf 134702591025301) (lf 109961632350236) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 2097307) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 17046986878) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 9298122869240100470812) (lf 1564851) (lf 1564851)) (node (lf 1558312547454173258) (lf 1130531058946473992) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445872513900345131196) (lf 6493992582353198022670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 138553498501216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 1130493676490096662) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1153030369411907652) (lf 1122313)) (node (lf 131404458762415) (lf 7527055291976643887128) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 8265096203806836424750) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 891820486613844036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114361021612172) (lf 13087506460) (lf 114361021612172) (lf 114361021612172)) (node (lf 93696104730988573316399126) (lf 9297933718055750565916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309215443) (lf 9298122889031309770816) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 82472499068936) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410071) (lf 1008900880973979692) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525)) (node (lf 17249067261) (lf 135249460641806) (lf 17249067261) (lf 17249067261))) (node (node (lf 10847144907794593103878) (lf 1008918473160097859) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130504672546062372) (lf 15906709733) (lf 15906709733)) (node (lf 3522863) (lf 7674638259462424887334) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 108862791794726) (lf 548869)) (node (lf 1035927981531652258) (lf 1144026463994478659) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907571875973) (lf 7084369473998944649260) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 16845668388) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989885655097350) (lf 3375473) (lf 127556503011396) (lf 1188989885655097350)) (node (lf 8781505959783715651750) (lf 9371729699350954491928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710733) (lf 9372080992216517935150) (lf 59928551710733) (lf 59928551710733)) (node (lf 1040495) (lf 13154345028) (lf 1040495) (lf 1040495))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7379481341585722294300) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 7822338331533634011208) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 96766150443016) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410057) (lf 1144021519279570988) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 116559910174766) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 141304358772929) (lf 6789077440436839301140) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8707746005082144538672) (lf 1335443)) (node (lf 24741897609229) (lf 1135030259721961539) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 9298059827641410191404) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 11141341222) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3473789) (lf 135253218738246) (lf 13624500363)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 9371846808334429126708) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 1044943975603830854) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 7084369465202851627036) (lf 35737953558553) (lf 35737953558553)) (node (lf 990909030104334484) (lf 9371900864724097204300) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 8707908112678497615880) (lf 17248985273) (lf 17248985273))) (node (node (lf 10478164998020038557708) (lf 963869287243235380) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523358271) (lf 112162400469046) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 129752305074196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 135251742343216) (lf 13221568645)) (node (lf 130304007577741) (lf 9297861658262689251352) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 7084360467899201519662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 891809493645049904) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 13087473688) (lf 8781713142954398154832) (lf 13758472325)) (node (lf 64325255864357) (lf 8265105198911463276568) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262754050588742) (lf 7527172402059630149686) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880243) (lf 1098992668690514000) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499763) (lf 9298059818845317169180) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 1130500272620437512) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 114358605185036) (lf 2056435) (lf 2056435))) (node (node (lf 4362313753) (lf 900825489529700416) (lf 4362313753) (lf 4362313753)) (node (lf 4362543153) (lf 138551887888456) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 882790749048438804) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 8707745990788493377558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1153035866164822072) (lf 9597689991)) (node (lf 61026049777679) (lf 6715389545532692463640) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9371810776238875213870) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 891813891691561016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026924173) (lf 963853888912908312) (lf 1153052362329145452) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 138548935098396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 9371846814931498893376) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 1130534363923857512) (lf 16443547829) (lf 16443547829))) (node (node (lf 819738705199775878) (lf 810742495423397932) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466523) (lf 95669054717996) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 698140415009931276) (lf 1810587) (lf 1810587)) (node (lf 1720444884832141422) (lf 8707655914397899292686) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10773348927598900822020) (lf 1135014321366990912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 936833944711200790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 8707755005684329529380) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 8781587019075087368230) (lf 1106053)) (node (lf 1400875) (lf 1008922871206674499) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 9297978762848117375020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3195253) (lf 17181474884) (lf 110511187370119)) (node (lf 8781505959233624260750) (lf 7527082313574408159256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9371765743541136310324) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 1062957274601717828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 8264925057125391384604) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879364) (lf 9371864833728054919240) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310421719) (lf 1153022668803866632) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094446217) (lf 1008901984982138926) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 139649654702126) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 1107970729880502284) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 6493992585651732906004) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8560181059691454447664) (lf 872488965)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 8265060173910305767468) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3383707) (lf 8781713137456840015942) (lf 42333143932933)) (node (lf 12282405043) (lf 9298023787849274884120) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 1071965573368102982) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516339658901) (lf 1144000075715338268) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937314840) (lf 9297978754052024352796) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1098999269653250196) (lf 9371954907919625748556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153056760913526968) (lf 1153052355618258952) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990878240020267148) (lf 1135006073083625524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 138550679928886) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 10403037198) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6789194535126662774806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 1153049059767681072) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7084369475098456277038) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 11812429872) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 819744752580083736) (lf 130857453863016) (lf 95118293049477)) (node (lf 93091568025196665124454420) (lf 9371954879332323426328) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 7896125297933001785398) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 16846258284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838675991) (lf 13691805772) (lf 5838675991) (lf 5838675991)) (node (lf 1007659) (lf 8265060165114212745244) (lf 1007659) (lf 1007659)) (node (lf 1108003719927611542) (lf 1130512367248523272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089473536032792) (lf 918839882200670272) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197728441) (lf 138552156323916) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 16845537300) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 8707800033984021921814) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 135252279214136) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 7895981166252251250712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 630859) (lf 9298059828740921819182) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 1130533261190987832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879424137) (lf 1008913529116033048) (lf 11879424137) (lf 11879424137)) (node (lf 1499191) (lf 6715389547731715719196) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9298077853035035983936) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870386017198214) (lf 864785690951942188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056347) (lf 109962706092076) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 792718755963994124) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 108861181181966) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1026919682631049378) (lf 918844288233209928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1071941933532561430) (lf 7047258181) (lf 7047258181)) (node (lf 3440941) (lf 17181212708) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 17181229094) (lf 1597573)) (node (lf 11745468587) (lf 1144030866671910996) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 7896071249239915102252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 140748495478820) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490135177) (lf 3277175) (lf 1153052359644790852) (lf 13490135177)) (node (lf 4362477615) (lf 9297969744653746339864) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 7896071253637961613364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 1098986071620747332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 918820090991370268) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 9298122893429356281928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372058511608756486326) (lf 1153030365385375752) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 828746454143238280) (lf 864790095440904244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 112162266251316) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 101165002326036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 114361021104176) (lf 2483134469)) (node (lf 97318390292621) (lf 6641530511643681980440) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 9298113870836938735660) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3506559) (lf 127557308317776) (lf 10537246859)) (node (lf 16308953267) (lf 7822338305145354944536) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 140754334302278) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117110136316053) (lf 11678277678) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719513) (lf 7822284264148849655836) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864818872) (lf 90169349013516) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 188431) (lf 864791194952532022) (lf 188431) (lf 188431)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1062934733740933134) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260685) (lf 9076590800270807924758) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1153052358302613552) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 112160387203096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1062946279485440048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 878307490654584856) (lf 135255768875116) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 8265105215404137693238) (lf 6510223433) (lf 6510223433)) (node (lf 16980549875) (lf 16846323828) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546404981246148614) (lf 15033983072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 9298113862040845713436) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 9127813128) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 1153051256375050252) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 963875884313002048) (lf 417827) (lf 417827)) (node (lf 9445602264933595545776) (lf 123159664394326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1107970730417373204) (lf 1990887) (lf 1990887)) (node (lf 3244321) (lf 17181098006) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 1153052358839484472) (lf 13355901063)) (node (lf 97318524477583) (lf 6641611576436974796824) (lf 97318524477583) (lf 97318524477583)) (node (lf 614411) (lf 8265060175009817395246) (lf 614411) (lf 614411)) (node (lf 1135037413930598572) (lf 140749837656120) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96766553849992) (lf 1144003925751349272) (lf 96766553849992) (lf 96766553849992)) (node (lf 65424767508503) (lf 7822194192156302082076) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 9298113881832055013440) (lf 14430150867) (lf 14430150867)) (node (lf 65427854778423) (lf 8707529810309797806088) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 891797947766325260) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 127552879132686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30239724199943) (lf 963882476215304259) (lf 30239724199943) (lf 30239724199943)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 792723704772952100) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 9003074047650059616292) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 9076626843361478115376) (lf 1597575)) (node (lf 15772016811) (lf 1135024766928781398) (lf 15772016811) (lf 15772016811)) (node (lf 6912925767) (lf 7527172396562072010796) (lf 6912925767) (lf 6912925767)) (node (lf 7449927719) (lf 891803996086911014) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3375485) (lf 127556637229126) (lf 11476770955)) (node (lf 11879702701) (lf 8264961083723387158552) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 7527172400960118521908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 1130517868967493702) (lf 7449976913) (lf 7449976913))) (node (node (lf 83417800140907063963435012) (lf 963859940924637212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 7896017197248293535772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 9372081006510169096264) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001705) (lf 130851011411976) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 918833290969448500) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1130500273023090702) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 127555160834096) (lf 4630814725)) (node (lf 103915728511141) (lf 7526974227183351070744) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 9371909854331165917228) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 140748629696550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 135253889826896) (lf 112710479093899)) (node (lf 31339638579237) (lf 7896161310237346398232) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747471) (lf 7527136373262611120182) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 1130531063778312272) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 12215148598) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 9371810766343270563868) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 90170356359204) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007731) (lf 107761535320076) (lf 1007731) (lf 1007731))) (node (node (lf 794653) (lf 1008906383028650038) (lf 794653) (lf 794653)) (node (lf 17114325167) (lf 112163608428616) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668560) (lf 738675560972320788) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375389) (lf 8560117995003019984918) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 1153030368606601272) (lf 2617368583)) (node (lf 61026184060967) (lf 138548666662936) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 7822284274044454305838) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501005) (lf 1130537658700693552) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222791) (lf 918817891968114712) (lf 17181868148) (lf 11745222791)) (node (lf 103915996881045) (lf 112160655638556) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 7822320312737077985344) (lf 5436448841) (lf 5436448841)) (node (lf 16980549861) (lf 2097275) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879239) (lf 17047249022) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 9371909845535072895004) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 8781388847497343172622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 1008911876090257472) (lf 1466531) (lf 1466531)) (node (lf 1153027620096901296) (lf 139653010145376) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 96768029491236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188963496369373188) (lf 3211625) (lf 114362363281476) (lf 1188963496369373188)) (node (lf 131403384971431) (lf 7822203197156533583896) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 9298122879135705120814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413527748780) (lf 1130512371275055172) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114361021612168) (lf 774708756574732316) (lf 114361021612168) (lf 114361021612168)) (node (lf 101717107957927) (lf 9371720694350722990108) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 9371909865326282195008) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 8707538817509052563464) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 1008913530458210348) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 100067235512366) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 16845471756) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002337) (lf 17181032462) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10847144912192639614982) (lf 1135019267223158860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 7896017206044386557996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 8707655927592038826022) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 8781541983078813581350) (lf 90119)) (node (lf 1035923583015338118) (lf 1144026468625399884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 7379517379178834346028) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1044925283906158628) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989885655097348) (lf 3408241) (lf 129755526299716) (lf 1188989885655097348)) (node (lf 8781442908838841073806) (lf 6715425574329711493144) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 7527091336166825705524) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 16845930564) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7527055294175667142684) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 7896125307828606435400) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8707655911099364409352) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 810743601377476654) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 117659421818926) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1071941932861472780) (lf 8389369941) (lf 8389369941)) (node (lf 17249050849) (lf 82473304375316) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8781532981377116962864) (lf 1597587)) (node (lf 26941055082509) (lf 1144037461594194016) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 9371846803936382615596) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 16845684774) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 17181491270) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 1130531063107223622) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670547) (lf 1134992876326379548) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 7379517370382741323804) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269653364884) (lf 9298122895628379537484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 1153049057083326472) (lf 16443580601) (lf 16443580601))) (node (node (lf 103914386137229) (lf 963869282075697204) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130512367651176462) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 130851816718356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 17181311024) (lf 10000375941)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 7379508373079091216430) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 1130512369932877872) (lf 7315742795) (lf 7315742795))) (node (node (lf 11611119757) (lf 774708756306296856) (lf 1153051260938453072) (lf 11611119757)) (node (lf 64325255864341) (lf 9298122867041077215256) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504246260973486094) (lf 8265042165009354391606) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16309182643) (lf 15570526312) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309060) (lf 13423108168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 9371846795140289593372) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 882790748243132424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8707800028486463782924) (lf 2056427) (lf 2056427))) (node (node (lf 6509797401) (lf 900825483422752832) (lf 6509797401) (lf 6509797401)) (node (lf 11806208975238779568176) (lf 139651399532616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 891797948303196180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 108861718052886) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 127555697705016) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 7084324427007554584600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249747592) (lf 7527172397661583638574) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 1130512370469748792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879440521) (lf 963877532842246168) (lf 1153055660864077932) (lf 11879440521)) (node (lf 9002839869819446395028) (lf 139648446742556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 7822338327135587500096) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 1108013062084804712) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 819749694678155308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056371) (lf 98967589650476) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 738675560435449868) (lf 1827027) (lf 1827027)) (node (lf 1720444884832141374) (lf 8781442890692871716878) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 10403102742) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 127554489745446) (lf 1138821)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7379562415175108132908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130534359360454692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778629) (lf 3309941) (lf 1153049061109858372) (lf 10268778629)) (node (lf 1450033) (lf 7822230218754297856024) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 7379562419573154644020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 9297942725255005323292) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544200348022960848916) (lf 7896161336625625464904) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805995245751) (lf 107761266884616) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828746454143238280) (lf 1135002774548742190) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 140747891376140) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 96766955749396) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 8707755012281399296048) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 85772107743256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3408255) (lf 1153051260267364422) (lf 42334217805837)) (node (lf 12148170899) (lf 9371810764144247308312) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9371864822732938641460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479568) (lf 1130534361642156102) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108525703317) (lf 1144021518205829148) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719541) (lf 9371765730346996776988) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 8707502790911056789516) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990895282651873428) (lf 1135006070465912884) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 16845488142) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326217) (lf 96767089967126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 8781713125362212110384) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 100065759117336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 7379517380278345973806) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 16845766704) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 819738699561877528) (lf 17181769832) (lf 112710479093893)) (node (lf 101716973740197) (lf 9372080980121890029592) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 8265060179407863906358) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 15973179502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 15033172003) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025017898) (lf 9298077833243826683932) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553853078) (lf 936833943771676680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675216444) (lf 17181016076) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 139651667968076) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 127553416003606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 17181376568) (lf 11208351879)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 7181279307) (lf 9371846805035894243374) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 1130534360702631992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026907785) (lf 1134996726496591896) (lf 14026907785) (lf 14026907785)) (node (lf 31339772796967) (lf 7084324429206577840156) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 9371864829330008408128) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1108016360619688046) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 112161729380396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1130500272888872972) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 114358739402766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026915284114751620) (lf 1135017065582231619) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 8707908128071660404772) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 8707908129171172032550) (lf 1138823)) (node (lf 11611234443) (lf 1008923970718318659) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 792724804284579878) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 3449251) (lf 114362497499206) (lf 900803497552822404)) (node (lf 4362477613) (lf 9371756720948718764056) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017663150) (lf 1130537660042870852) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190542357) (lf 918841536836894748) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509764628) (lf 9371909869724328706120) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249001717) (lf 114358336749576) (lf 17249001717) (lf 17249001717))) (node (node (lf 101165338640520) (lf 864790088998453300) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091053) (lf 116560312827956) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 1153022669609173012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 130304007577771) (lf 6715317487938654404632) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3539327) (lf 129756331606096) (lf 11610988683)) (node (lf 16308920467) (lf 7896125281440327368728) (lf 16308920467) (lf 16308920467)) (node (lf 5436432399) (lf 9298167918430513791028) (lf 5436432399) (lf 5436432399)) (node (lf 1990771) (lf 13959913552) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 13087653934) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 7896071240443822080028) (lf 12953526455) (lf 12953526455)) (node (lf 1540295949585891398) (lf 9372081013107238862932) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2056315) (lf 7305703363693911605260) (lf 2056315) (lf 2056315))) (node (node (lf 157234323701774) (lf 864791188510081078) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114341567) (lf 123158187999296) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1071941932995690510) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391763) (lf 1153018271696814102) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 107764488110136) (lf 1543577607)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9297978763947629002798) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1130533260654116912) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 900809545872900120) (lf 17181802604) (lf 1171471)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 663625) (lf 9298122883533751631926) (lf 663625) (lf 663625)) (node (lf 16443662549) (lf 16510050422) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548443) (lf 9371900838335818137628) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 16845438984) (lf 680011) (lf 680011)) (node (lf 141304224653533) (lf 82472901722126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351843) (lf 963875879145463872) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 138552827412566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130538756333289492) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707908120375079010326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 108864805060676) (lf 13356032135)) (node (lf 131403519221927) (lf 6715398552731947221016) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 9298077843139431333934) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 140754334187576) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358739894408) (lf 1143997876692082712) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424633159703) (lf 7895981168451274506268) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 9371900858127027437632) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390102) (lf 1153002877594271752) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31337759301653) (lf 963864884029186092) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 138550008840236) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1130512367516958732) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 129751902421006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 56628540203047) (lf 963882483530252364) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 1130500274499485732) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 1153051257985663012) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1153022671488221232) (lf 1204363)) (node (lf 15771984011) (lf 1144031961552699459) (lf 15771984011) (lf 15771984011)) (node (lf 5839052807) (lf 7822320301741961707564) (lf 5839052807) (lf 5839052807)) (node (lf 7986798663) (lf 1130512369261789222) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3391869) (lf 129755660517446) (lf 13624254603)) (node (lf 12953460911) (lf 9297978751853001097240) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 7822320306140008218676) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976881) (lf 13288824902) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657363) (lf 963856087936163868) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 7896161338824648720460) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001657) (lf 134149546344456) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269899) (lf 918833285130903604) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 139650057355316) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 8707754996888236507156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 129754184122416) (lf 9463472261)) (node (lf 97318390243469) (lf 7822122132363240767512) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 9298167914032467279916) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1130504673351368752) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 702645109250031640) (lf 17181573200) (lf 112711552835723)) (node (lf 64325255864371) (lf 8265096191712208519192) (lf 64325255864371) (lf 64325255864371)) (node (lf 5033746447) (lf 7822284278442500816950) (lf 5033746447) (lf 5033746447)) (node (lf 16443662547) (lf 1130533262801600592) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822122132367603810436) (lf 12214362166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 7527172387765978988572) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 107762542403652) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 8781532961585907662860) (lf 1007723) (lf 1007723))) (node (node (lf 532505) (lf 1135007172595253302) (lf 532505) (lf 532505)) (node (lf 1144019871287656622) (lf 116561655005256) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589652176) (lf 1130493676355878932) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391773) (lf 8781478923887937257494) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 114361557975096) (lf 4764852231)) (node (lf 61026184060943) (lf 139648178307096) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 7896071250339426730030) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389500973) (lf 1107982275759226928) (lf 8389500973) (lf 8389500973))) (node (node (lf 95667109314694) (lf 918841536568459288) (lf 8781713156148537688168) (lf 95667109314694)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 7896107289032050409536) (lf 6510223437) (lf 6510223437)) (node (lf 16980549845) (lf 2097403) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 9298167905236374257692) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130534357481406472) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 7674593210272011567118) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 792718756635082774) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 107763145932836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 8707800059272789360708) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9371909855430677545006) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 936856485035114564) (lf 1957999) (lf 1957999))) (node (node (lf 114361021595784) (lf 774704902311346204) (lf 114361021595784) (lf 114361021595784)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 9298167925027583557696) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 8781325793804024987656) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 1135001675037114412) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 105564793733166) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1044920335097200652) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 1153049057485979662) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 8264952087519248678956) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 891802896575283236) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 9076590809066900946982) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548883) (lf 3359031) (lf 114360350015526) (lf 548883)) (node (lf 1035927981061849222) (lf 963886874261880899) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 7527091331768779194412) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1062939682415673380) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778631) (lf 3457393) (lf 130855037943876) (lf 10268778631)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 7896026217641687826484) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 1044942876092203076) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 819740898585133084) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7822203199355556839452) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 8265060189303468556360) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 101164197019656) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 864786790463569966) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1130534357749841932) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 8707538824106122330132) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 1144037459110920259) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7822338316140471222316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3539325) (lf 8781695123058330501190) (lf 1155085)) (node (lf 3557187603) (lf 7896071238244798824472) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 7896125296833490157620) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 1062958374113345606) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136283283) (lf 1135014318951071772) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445291032) (lf 7527091322972686172188) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1098995421161226388) (lf 9371909871923351961676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 8781713103371979554824) (lf 17248886969) (lf 17248886969))) (node (node (lf 121506572181645) (lf 1008905283517022260) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 936833944174329870) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 9003074038853966594068) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 8707908134668730171440) (lf 11074117765)) (node (lf 130303739076749) (lf 94568200896536) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101424440460528091144) (lf 8264952088618760306734) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 109412288176133265261412394) (lf 936845489918836784) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758603405) (lf 783715955561054232) (lf 1153052360450097232) (lf 13758603405)) (node (lf 64324987297813) (lf 9371909843336049639448) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588686) (lf 9371846809433940754486) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 7822338307344378200092) (lf 516139) (lf 516139)) (node (lf 999917328870719638) (lf 1130511267736879112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 1153035863212032012) (lf 2072701) (lf 2072701))) (node (node (lf 6510092317) (lf 900827140743299136) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744825) (lf 117661435084876) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 936833944576983060) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 9076689879462610255894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 129754720993336) (lf 11208302727)) (node (lf 91277957880799342247591950) (lf 7527046284777389129752) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249731208) (lf 7822320302841473335342) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 12349300792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026924169) (lf 1008895936929988632) (lf 14026924169) (lf 14026924169)) (node (lf 9002857884217955877012) (lf 6420241642551826022428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 7896125303430559924288) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 1071986464089030764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386017198226) (lf 864785690750451747) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1130493675819008012) (lf 1827019) (lf 1827019)) (node (lf 1720444884832075838) (lf 107761669537806) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 7822203208151649861676) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 16845553686) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 127554355527716) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 129753513033766) (lf 1204357)) (node (lf 3154468875) (lf 1144030864524427348) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130537657895387172) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3211639) (lf 8781713136357328388164) (lf 13490004101)) (node (lf 35737416622125) (lf 7896017195049270280216) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 7527136372163099492404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663206) (lf 1071964473856475204) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 900805692213452828) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9371729701549977747484) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879316) (lf 8265096218100487585864) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323415) (lf 1153029265873731592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122707067016) (lf 1144009971319988270) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 698139315632504846) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8707655917696434176020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 8781541988576371720240) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 6346382606463792283672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 9371864818334892130348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 9076870049835984470086) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7896161325630509187124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479536) (lf 1107994370387132486) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 99516071190661) (lf 11544059948) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 7379562406379015110684) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426781003847) (lf 9371909876321398472788) (lf 65426781003847) (lf 65426781003847)) (node (lf 135256306679992) (lf 6493920523659648335884) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873420) (lf 1144013272338382900) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1040447) (lf 112163071557696) (lf 1040447) (lf 1040447)) (node (lf 141302345490641) (lf 1044920335231418382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 8707655918795945803798) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 9003074054247129382960) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 105563317338136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 7527091332868290822190) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1044931880975925296) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 130857722298476) (lf 112711552835717)) (node (lf 99517816152213) (lf 94568469331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 9298077847537477845046) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 16846274670) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691175955) (lf 15033720928) (lf 3691175955) (lf 3691175955)) (node (lf 1564861) (lf 9371864809538799108124) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1130517864806744072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 1153049057351761932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 117661971955796) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 129752439291926) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 9003074058645175894072) (lf 13355835527)) (node (lf 97318524510351) (lf 9297933715856727310360) (lf 97318524510351) (lf 97318524510351)) (node (lf 5167996939) (lf 7822338317239982850094) (lf 5167996939) (lf 5167996939)) (node (lf 139104127393965) (lf 1130537659237564472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14027202701) (lf 1134990677303123992) (lf 14027202701) (lf 14027202701)) (node (lf 31339772698647) (lf 7379472334386467536924) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718215763) (lf 7896161332227578953792) (lf 7718215763) (lf 7718215763)) (node (lf 65428660084791) (lf 6789068426640514777096) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 828747552983023628) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 8707800029585975410702) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026919682161262724) (lf 1144024264971190339) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130538756467507222) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 8781695104366632828964) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 101166881374256) (lf 1204359)) (node (lf 15772000427) (lf 1008923977362178134) (lf 15772000427) (lf 15772000427)) (node (lf 5839069255) (lf 9298023798844391161900) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 1130500274633703462) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3187075) (lf 8707800060372300988486) (lf 1006739467)) (node (lf 1369129474381430828) (lf 7084369463003828371480) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344827939109294114897932) (lf 9298023803242437673012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017630382) (lf 140750642962500) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 954852741669879836) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7527082315773431414812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 9298167929425630068808) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 127552476479496) (lf 16577896681) (lf 16577896681))) (node (node (lf 101165338624136) (lf 878307492533633076) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091037) (lf 117659824472116) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1130494775464869902) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 8707800048277673082928) (lf 2483200005)) (node (lf 130303739125925) (lf 7084252369413516525592) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1107976778201088038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 117660831105059) (lf 130855843250256) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 9371954894725486215220) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 16846028880) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639129) (lf 8265006121918684200988) (lf 12416639129) (lf 12416639129)) (node (lf 1540278906820018198) (lf 9372081014206750490710) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1024123) (lf 7674638245168773726220) (lf 1024123) (lf 1024123))) (node (node (lf 237593) (lf 918834384642531382) (lf 237593) (lf 237593)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1130534357884059662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195157) (lf 7674674279463350894614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8781532985775163473976) (lf 2617319431)) (node (lf 26941189349415) (lf 117657945423896) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 7379562416274619760686) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 1071953478740197424) (lf 8389501035) (lf 8389501035))) (node (node (lf 385039) (lf 900803493190197272) (lf 135255903092846) (lf 385039)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 9371954895824997842998) (lf 794705) (lf 794705)) (node (lf 16443662517) (lf 16846340214) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056381) (lf 8265105201110486532124) (lf 2056381) (lf 2056381)) (node (lf 1007691) (lf 1044920334828765192) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345131228) (lf 8781325797102559870990) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 963877535526600768) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 139652339056726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 738675561106538518) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1153051257046138902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 8781541999571487998020) (lf 7305658333200028598407)) (node (lf 105015240155279) (lf 7084333434206809341976) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 9371864819434403758126) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 891820488761327684) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936845489046913160) (lf 10940022812) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 93696104730989123407855638) (lf 8264916049926136627228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390070) (lf 6789077433839769534472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1677910025) (lf 1008900885470511148) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 139649520484396) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 936833944040112140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 130851414065166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 828752501791981604) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 6789194543922755797030) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 7305793455477668479024) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1144031966183538774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 7896107278036934131756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 936839992360697894) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3416479) (lf 130855172161606) (lf 11476787339)) (node (lf 12953460909) (lf 9371765728147973521432) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 7896107282434980642868) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 13288562758) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 1008895937198424092) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 9297969746852769595420) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 8265096220299510841420) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 135249057988616) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 882783600545136654) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 114359142055956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 130853695766576) (lf 10000343173)) (node (lf 130304007577765) (lf 7895909108658213191704) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 9371954890327439704108) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 882802294390292528) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537246853) (lf 878287699444989976) (lf 8707908152260916215888) (lf 10537246853)) (node (lf 64324987412517) (lf 9298113859841822457880) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449698319) (lf 8265006136212335362102) (lf 7449698319) (lf 7449698319)) (node (lf 16443662515) (lf 1071971070926241872) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309074) (lf 12885426211) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 7822320292945868685340) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 130852286586990) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827))) (node (node (lf 794649) (lf 1135007169977540662) (lf 794649) (lf 794649)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 792718756500865044) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 1153022669743390742) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 8707800052675719594040) (lf 2617434119)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 936859236700815496) (lf 8265006131814288850990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 140749300785200) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722761) (lf 954852741401444376) (lf 1153051262549065832) (lf 9597722761)) (node (lf 6936804533563976614036) (lf 117658213859356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 8265042170506912530496) (lf 6510223433) (lf 6510223433)) (node (lf 16980549813) (lf 1130533264412213352) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 9371954881531346681884) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 7674638246268285353998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894341157) (lf 1135012670153392192) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 891797948437413910) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8781532974780047196196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989884648439812) (lf 3506539) (lf 8781587035567761784900) (lf 1188989884648439812)) (node (lf 131404458745999) (lf 8264925054926368129048) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 9298167915131978907694) (lf 59928551710789) (lf 59928551710789)) (node (lf 909419) (lf 1130517868833275972) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 9371954901322555981888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 1153003977105915912) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 1135014320024813612) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 109962840309806) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 17249067233) (lf 8781713106670514438158) (lf 17249067233) (lf 17249067233))) (node (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9297969755648862617644) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 1130512369127571492) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p38043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc2a4510387ce440a91fc2f5247d492e30e8533083d4926916805910fa02043d5c8650f55491e0328094863318c4034842c862f0c5c1ac8318806f073401b523f839e48fa922c2550d29490e007800b02c549060058164a47f185c02f81fa884f0fa421347b991021ee291ec06f08550ba6380870302cd0b96174835105c948ee2c792398b4616d28a5c0752295223e096859b0a4921d6270867a8deb171437a88751132223a91bd235192e0e045f9523586ee0dc41b98bfe82d715842ad83b90ee5059e0b5801702cd469e38191a6a467075402381e8a463040c09d467b8b1e16d233bc67b0b9219da917c8a30fdb22243f6522d8c2a18ea915c20d04d148a628c8576a44f09a444ec89d113e1fca180c7230b750bf618082fd06d948961db8310a447040c0b252218b8e1724348521f8c06129c33d52159066227c41f510184d21ce488047e9a42a1fa290ec603227907860e680330456078290dc1030281486609c82e2a42f1a0c8295035a06e40e434c9034a3d30d348f4889aa42b227c456520f824a483a909c78b0b75125e1d984968b7b0f9c2c78591082516ee2de855b0b75484645a8817869a208440b4809915e2254404520f8b3643a20d7c199035d13d627a86c691172264445520d8ed61a3a905c1d9042a009a904c2f103f5481e1d983d0a40b00642f1520384ea1a4a900c3e100c2107a8ffc2ab06d947f61aa8367049147ee0eb862f0bc547e60e7817705ea01ec0fd91f78d2e1e8a8fac07f0faf1f5c8f9c8990f491ff644887fca3e31a5c43c476d8eda1a528f7c2130501374673782c11ba147b628591eb9142212e44a884aa1eb1cdc87a46c18bc61d0c3608576a3d322ac40851e7873e0f128f2c3770e95478e2bf874887ef0f7c1fb51e1912e20aa8efc5630aea12aa8eec2f11741476e0e681e0a3b32cbc0de8a388e971cdc3a54f8382fa05dc0c18f828e931cdc3a451d78e6e0df43a546bd8e861af28eac3df0bd610fc1fb51d38f621f6235ec6bd0aed00de16085ed006e078a405c3270fba225c40551d1820604f28e7c46b0afa123a8e6c59707fa12aa8e5c3810cc21d3a3aec741076a16943c187730c560e2c2c9875d0c9205128e1c5a52385125e1098299050d12462488553092d47262bd85aca38f1cfc2cc86dd0ebd47162c4865b21e9470e3a0878323830ed43ba47c98f321f228dfc59d0eb9051639f875b0eba1aec30085e2827f04fc007814487b70754020860905ae07ba1ecc3db069e0f628dec04d081946ee327847a885f01cc21751b9a1de219a8dbc299225d10be1f485430c6210ba8dac3bb0eed46ce2fe840aa36317fc32051af8bda07828d6ca490d1229728d5c1d70606081a8d4c3370e61469e1dc8770a34b075c3148204a3470acc1b651a18dca1cba8cfc3e9089e189c216519d85560c4a406d18f1019466e44b88788eef1d043bb480f9102203a8ccc3e703aa013c013519789e615da252c603094a104a446c21304911ede44c87b68f2f1e5c44651959b6e36d42bb51938c16013c207519190ca209a8c7c8990fad4636227918b8c4e461a8c4c10506d902960ce80a484e309c4136836c88530fa4214518787d210aa8c2c62d230718d4141517787d245da168c2d10c121afc3755181803a05b28bfc4c522fb1e6c3e550ff803a058a3b3c7390d0613243b38841a1fe21028bdc6490d1d45e68aa889aa2ef18d421551758c66081a104c1d7041145ce0818162a2e313842da516f872606b241ec83d1156219a8b6c137024a009a8b5c1210262009a0d6c59b035945a61f4842ea2cf0fa431a842ea28f06648a3516583ae18d4104516387120f5a8b0c59109c212aa8afc77f0f021de467e515d904a1ec644887b0a2b70e2c1eb51598bd617bc3595157867e29728a2c19922894556455883ca2a7164c2ca8b4ca2a31644255514f8e7e1d728a6c8991045452e31a8206909f22ac427479b8f3621028a4c89f0fd1215e43888568f331e64429513f833244fa8a3c59f228b0e240d75143904e21943ed5141870e4492068c59f01a144fe2d0913e8ee31d043b8513f872e06ba89ec6490ce544ee44186b0a273200c44a88a0a26f084c14151358ba6176434748a98b8e17243474883915222ac4415133a22a197445186b1110f1e6c443511586fe4452898d0ef11351d8e39c86830ec544be1c383d0a25b0ce4875512b863644a61b0828aa24f07640ed836ca24b084c12751238e7e0e54337875ea20f1cdc8835109873a44223dec89f0f79448688783c4a23f0ddc1b98c229003227c400511d87d60fb42bb511b89da14e288cc3e90c5a01cc21551178cba08ba88ac58d0cba1d3a889c2ab2223084c1c6836ca21f43cc40e510d871e04ac874510b835e06ac1c78140a2130a9417b51078b1a1d32882c133032d440e3038410903f1f5434bc8970fb91a5634a85d10d2d1e7e3cf881e8ff31e7c3fc48738e721d9a3c8c79110e61712880d0fd0ecd43fe44488b0a1fb22c43fac8890fe943ee32e8c248fe322ac3f850f98206009a87bc4f30a4943d6358874f110a43ce44f889c8f8b22ac3e250f191661f3643887cca1df22ac45450ed86a20c4a3d0c8a911621e843cd889b10821d3c2a984c6a1d70e141e847c1915222ac40d40d1833203441c981ae8f3b1e743e041ad833204b40d650e9833206b2873c4750951) (ReplayFast.packedGroup 6 0x4cb61c383d126570d6c1275329a4221da2993c60b03d94c9611e81eca64701040f4528780d24a1a990c12b263f0e3c259c59f21d112b6256855f0965447613e911ca63b1b4c2f1531b86660f4211cc2392633193404d531787620f4a98ac7b510d14c4e3198204a623086c2f1530f8c021cca986c10d004d147e28f8412a6171744338409b8136087a984c71b0b754c1e3728520a60b188c930515d8bde025c01a8229016245741fb53038aca148a980c48523a94bfe1dc836ca5fb164c3ab527380be49ca97dc62d22d14be62c78522a5ef17ac31d52f58b2212a2979c5e90c754b1e01a92c6a5e317cc1fc52ef94a2052c5df52ed80864bae2fe840ea5d30e2487452e783ae18bc103802725cb0ac408652e38b3e06aa970c5670b694b7e0339132a5bb103c20686070a494b6e28f9102a5b301a421452d780d2442a96ac6290c814b4e23b80a49bff37f46ff8576a2570edc89552d18f2a1f92967c5f90c814b360328164a5972f0426e8bbaa54f016c95352c98c2e07e27f7c6ab0d463fba876d0ed07a54b1e24391d48d771ccc35d8730a57f180c20752898c4619043bf88a8a4a722a494d524b8166009a924c78b07b147e6311917aa3e316541c781aea39f1dfc2dd51cb8b2a06aa7adc4b9096e3d6a8e2cfe108723f9a8d7c5650a4944ce13a911d8c5e081288bcaa90372290288ac72107b110b631a842ca217189c21647a18e6e1e8235ed11d0d79442602a91f8915710f4924489f8e6e471244cc1992215225e39b9132912b185c8f8489380ae4a5a3b3c4d70ecd22461c0911691130f9c95f488180a64a9a43fc05724b121de030925290e30f84925486f80c24a22432c1cd235d218e39b91ca8ebb1d748e14861899e473a3a8c7370ea1078e0e681e287f70f7c1fd485f863e44220fbc1cf03ed107e1f0841e83f3073c0fc47698e721da23b2c7390ec9208639b91148e9b1cdc3a6474f8e6e1d3a3e7c8210f9d1f0e41087c2902721c4409484390e221ba41cc8711085206643888388f5b20643d6479590ca1e52416c865105920de44488369007225440147b5913e1ed23c9c89f0f25040644f81009067227c419481591562052403c8ab100d217644088928fa722443e947af91321eba3c7c8970f1d191e43f86468b8b21dc2e2455990c6156242dc85d0ab1216642f8558902b21642ac481390c215623dac85b0ab10d3640a834c8f27204c1a641018f6a0402004c79300111e3e3c780088f2b1e5400452c58bb219ca93ec19924f94b0e3168426a4bb018492e431987d20c6291ec3e9247913d63a184f483c317c40f051bb87d646ea8dfc73f237d46f61f391bca36f0ecc8db51c18e824702252c3e7094946ce1f391b2a35701c48d552c18c5246c28a9c59122a504360cd810c8d8f1d0c363421f83b2087a3b7c7410edd1dce3a087728eeb1d043ba420583ae0812101c1d7040511ee1f5847a835306640d441ab833206aa0d8c199036107be0ea81ee83d707540f541ed83aa07b2100c1d7040110361f3840c88270f9c20946538e8a194a3adc73f0eb51d6639f87588eaf1cfc3ab442d87d210b215bc1db056d13fe1f684fe83d307540f4475f8e7e1d7a883c383220d103e1f3840e88170f9c205430f80e20c3a2a1c6310a85496e038925aa2cb01d48b2519387ce464a891c59d22454afe250840ea57b0d841ad8312a2eb009c2ea820484a71aec38941fb8c2e073c8ba81fa849b09341a98252a57711348c352b98c62461a95bc069256b18b48c3519b8c9219c23eec6150fba466c916526d8c0649b2889c3b722254ace317868ea563019c932482b8aba15123eec1cf07c21f7441581fb083e0bac2968168a55f11dc25742fb85f60db2956c5a72369214e2ac88530a7147c60429175a3e218ea187c1d7061e45d203ec82b112e1e8c03e430583ae0c143198202a4cb075c9324849913e212235ec6bd0aee042c27f522980ea459a28ec51d24510fe61ef83f8a557073c0fd5273839e185c939514b83ae452a2a6c1cf0a994aa62ac885390a6225442e514b8606452a953c61724b14a960379168a54721a42d652658c664992906c64924194a4e3258576a4d7062c949453f8a7e49aa950c6270862461a2a1c3e900e6150c216529f8b2e149294ec62708570fa4034842aa537188c32052998bfa1902368c5f30a121b4294bc2f11016021294ac01d01b94a4e01f8094a5230864140528f8b4a16e2408c8ab10220d3292cc1cf24b14a362fc8082a5171764349528985de4972943c3e90c4e114c215528583ae452a941c709062d14ae0c280948a4f149c2ae852aa5030e1c124527f8e12152a208c3e7082149f62cd81aaa4f7172434952798ada159c2a2527786c20a0293ac353050149ce17781faa4db0f9c024926c810b073c04252718baa175c013525387c20bd4925925d24a620b2937c3e90bf20124225926d894e103a935c53b0aed49a60ae8194a4cf1924904c68f104f1be42f1420783ae081a3cbc797104d021630f92088107192433a4001810600040425265860a081a931c3df005e0fe2930c6490d25497e1e18328a3e7086c1b64823a3e6208a0d2c1a5028549760e7862103f5496e31491aaa4b309640fc525784aa037292ac87d0c75494e43287e4a4a3159c254524f8bce18ea2a6c25b03f1152e2a585650a9945de03a9176a49b)) (q (ReplayFast.packedGroup 6 0x6e419b8b24a8cb1a0c439545d8b2a4f6aa2dd45b15420704558542fa85e2cbc0e08b40a8b7516c19b8cc4a8b70704a23c337197131161c39447053e31141da833f07a1319e06281a928ea093a622cc45288e319ca2d8d1898cf319c68d829f070e06ec2bf8b45035a031468881a9021e04ac651837d0d9a1d34450880328ba0f441ad83b10492331c0ee82a50595517618e833305920a946634d07a8e60922633c29f18ce34640dd94691689319e3c4944a989b0ed42d283d50e321dca622d44728ba51bc14f91b7070e0f641e8878706b60ec46838c4d18d231ac0dd857f160606b406880c518ce31940d482490cb6043c09581dd188a0a941be86cd28ce1d3a683c3d90f0e0ebc3428873115a43cc68381bb15b2519432a80c5265951961c383d90f0e341c1e8835b28e25194a3b5471870e0f441ad835923c61b24a389477818a06a49969475849204a4a39c60503dd341e1c383d106b2345ca398d0701a203245a0932d0706163432a874ea8e7162432d874f0e920e0c1be86c916823284a38c12b05c551be19f9446a7ff0e1c14c93fea8db13cc2a3546b9a2e06ec5a15469818a44faa33c8a110060b2aa32cd1703762d0ca31c12b28c303140d4545f818a2d02a2ed44728b71e2ca2cc33f053e0f62a2bc59327e5515623584c6a8a74b84257545182660b8aa27c06d004d5136342913aa79f172c9e7544b867e0f62a24c74b0e9a196c2c28d02a88f50cc52847a18f4221caa21c06301b950f6452943b908616b2a19c16f037a06dc0df9431286650ec0688ad8a87750f459e943b1a0d50f6a1e9443075e511c9ed8ad8a88f0a7c2bc85950b262d0c32d868310e622b4879874f06fa503458a544396824f6c06285790b3616840d48d0f1a2e043c32d9443075e0a7c1e891b7076231a46628685029221cc45987cd288b035c0da5443863a0cd419d8cc519420a941be86cd22721d3aa19d1d92866165466f543d853e50f468c9441876a1e041eb543f80e645caa1ec29f281e2d14a1dc0c5278d44ee89d8872a87345f42635437876250d619a83d0a86750c49ed91d8a8630e1c1c991d9a3b206e40db8aa0a85f06ec0dc8cdea85b196c66c542b8cba2084917822ca8531ce437882a52651509e1d8833507a950961c59400a84718c4213453181ae1ce434484c7107e21143cd87b50f9e22c40da85310ed1508642084c2a83f11ac328541da29e1954249517f82a2105c8bf81b4a7db4fb42635139a2720b22328c8731082131a051c24f0146194423d541b85ce50661b0824aa82f13cc290541586b6092aa09c3ef28261954246541387de464c24780a70499504605381a2a81f0ed43c183d6a81b1e2ca064139827243a2a06c33b07b1502e40c88b2a8131b7c3ad5407902622caa02c84b0a154f9e05693e6a8071b743ad5401853a4ffe1d983d6a7fb0ecc14353fb8b2a4ba29fcc6f10ec94fde3c593eea7eb159429053f38b4616da9f3c3f127e24f9c24853f186f2160c056811903454fbe2c785b6a7db45f40da53eb8c52080a9f4c7f910894f9e41b87be90af215c45953e58c6210aa9f1c81911494f867b981b31f994f7e23d8576a7bb228c41b8492a7b703140d753d984924f5e10b8670a7ab149429093d3809a4afa9e8c1a11f2d4f3e2ec8670a1d70ec419690eaa79b012c0f453cb866a49229e4c5ff03d54f1e2ca9144a78b16540d753c380e610a29e0c33f07b203c40ca53bf87620ccc1ea53bd8bee4d329ddc18524454ee62ff93b7808207b296bc45325ad0c9e9b082c3064d4d2e0c0934b0fae00029dac045028606640d38576a1f301ac87c53b38c4207e29d8d1f526994ebe08282b6a75b088414b53ab82a2497294ac06b252a05b29d4c02d23ea4e2a9d3c27d01b90d3613487f506994e961bc82a5074a08343c987f3052209a29d1c5a50ee54e8603792b4a5e31424978486f8f362162405c86f05de202a88ec06d22394e7e3ff82c8a73b185c31d42618bda00b430b80530f4a1e8c8c7869710ca078c44092c925560a941bc825f04c24e6e40887e7045d4a2e2e9928aa733011c0f653978c1207aa9bdc60b26f54db6025936ca72b002c0f746bf8d7e0ada92fc16f24bd069602281a4a727182c0279330a723012c30482dd03dd4e3e4288534a71b012420645418a8245a29c5c5ed26994e26305804f08254e1e1d8912ca70b02748dd4081805e02029c1c10709fd4e06308863aa6ff00ac029807ea6fb0b5c0f7537b809e104292ac7ab24a94de613192c8a6ef112444453758bfa115444452db809a4b6a444c04911114dce1fc83f70b064dc6276936f892620dc42c454d8c3615329b6c5ff26d70b540f753698c3621fa9b0c2c326c14d9e039918aa6cb11f49b1c5f707ed4d663139358a6bb186c015935ca6c317d40f1482988ea194a406c2ab06291eb641487ad00fd0c9e4068326a6bf186c02b935d84c64d6e03f91f703f14d66227923ca6af18a41988202a6ab189c3205353889e19029a8c63504094d3e0338094a69b00cc11291daa69700e416081e2a693212c42d53478c1207ba99bc03b086a4cdc0f1534585560edc18a53438ab615229a0c5c7230d4cfe1c69124a67b055c086533b80ca062404a53338082019c99953398bfe07b299bd18f10f648b299ac5650b694cce31485ff2663081c10281ef222607b2997c60b03dd) (q (ReplayFast.packedGroup 6 0x30840dd8aee99432d140dd8d1897832f040dd8ad8980b0eac1c49147035e43a49df812b194233146638c051986539c3df4ca1835e2dac05383ab041a539c6508379054a4e6c39c8bc499430eac6508ca319361efe26e944c8ebb537416594ff0f7e1e242dd87bf0b260e2c3c4914f0eb618049df84e50cea17642ed85dd0ba21d74320833f27e61c4c39847bf867e31143c594fd051a0a742dd84cb2782139407480f1028e19dc0cb810f0f7e306c5f18b0387561a1c23580d727d91efea6d87bf16064fa61d5820d0d0e11ac06b8f2d84d24fa426347bf8cbe02b43df8f2d01ae31aa3dfc37f0b1a19740d187bf0fda53245bf54db98ca0eac10694daa9970ecca65550186fe4fc436687c3114e531aa7fd3c729fb31143c594fb81de16eaa7cc789229d53de2c4874ea9eb08349cd4c25984a451c32f8d0aa89b0a44a2654f38d864ebaa75c1510ed243c687881b4a51f1e0c94754dda9ba1e2ca7547e790221f9c11654f1870215fca77c65d28fb0ebca3e54eb94a206fc5e054dda9ba0b2c52881bf29d60e24a13940117422dfc1d38149041a0a44a6dc0d70d0e536aa75c389284e301461083a702924f1ca0080c717c653ac60d54ed875653ae06b868708d613449f654e986760f52a73c6550cba197c8a780c71a1153960388200a9c7137427490c4a9b7536c13454e18c0a07aaa6fc7030ee5537652881b715b1536e0da94d98f9a1fdaa6bc58f27e553561c4810f0351534e410889b21de53461d49464a99f0e241ea5147818e451aa66c38b0f0e5002a65c29d225953261068291045d531e33085890ea153163c294c3872e453aa60c65d291152fe2d2877f0b6d20062c488628fd70e5c0d6434586e60d2440e83c5068e0d1411782c910061faa1a4d14910020d22a5ec8432977135c2d654b9821e1432a5bc46b092552be2d185b8869308bc1a482c8a8131e14a0454a78c02020aa44c3a3292151f63a79463a94e226aa30c84b0a1d50ce0fe9224a8271e542e2539f811a03f298dc3b12635311619f92488a73133c2d6448386fa1b343a6447f90ae14e2165d433188a4e7ca448aa11386271ca09839301a245bc66c8cdb295e51f4a318ce1191a51849ed80c50abe06a4094811d237a52d4366837d0e6e160c0ca82cb19ba13b4287884710962054450875108fe120c79d54b5872603140d4811d02524f6c2af8087004e482c63380e501490b2e1be89c71386051c0ad815d004e482c65c80a5074e0a9406a81b50f8e200487982cb0ea2077432a8250a95f511ca0954ad913651de87794b0a85f143c423846b1029504e597942f282652b46708737070616343a6889b22aa43bca5894b519c61dfca5785a527de51daa57c4eb2962338c2d194af0e0210542a254b5a1de52c440a8ce308d6169466c94b389ca16442da54a581825292a57d4b119c652bc26584d10b6a164466c54af8aaa131426180d501ae19f462b821305360eec14354ad8b26527ca418cd919c6162c2358739296222b43da859329161e1436e93f328ef336c2768cdca827504c67083830b1a50b432a865b295a3362a16c7370e9e226c45190ef106e52c467185a5285a16442c78cd919b6134423588150a061232a16c74f114620dc44d8737285a16d4a579476a9630ebca3254af8d9213442358815091a0fbca5754138d920e542c9949f29061d7c66c8ce30caa162c268846b0e720ebc341913b10e60a3445688330f6a1234a0984eb295f140c2908cdaa95b1394a55c5910192514aa54c3c51036529e8779464a94b02d401354a383722b62a50c6dd2915527e27280c90cde514aa44c1b929122b62a4ec4af293712aca4cc6030821525e40988a4a913511ca2fc1c1178150c60a38316a73f3114a19831d28624e7c0dc81c1291250bca2f8ab1072645bc0d7913f0352343c2bc8d17021e04ac6509487854a521aa4ac65b29270f14887874ea9134e7c0dc9488a9231a0c89d548f8cb61d2aa44d44715b14e7ea18831d188a50cc550833d191a0a94a44939f0d92522c67086cd19b645bca2e8b2ea9170e543c285930eb551761bd86c9054a1b342c68cdb0b1e50b429083ef28ba132c2728cd90cb611aca40c74f28f34f8c246545d8b1e0e9c2da923b0b4a3374671880982a20bde37882f70ecb20243b2542d8e6e1594a3c85b511361394a16874ea73f0c7419e8c8d054a52249cf836f072a0e4c6708b2f0e6e163489c810f0232336c2c7874d1136228c41b947929014e7e18e833d191a0a94a44948b19c21e142c985bb0eb64fcc2db84e50dba33742d2945d19b2336c2768ce3165e162c23594610e720dec40a939ea9170c7419e8c8d054a522439b837d2916336c8b7858f165e16343a691391146043c41b948128f2226aa40c58f0a4a148c39183ef290216eaa46c46b0919522e15294610b0a44e2a44cc8d285e51f48b78ce119b61614a3094878d9a44e2a42c1330a49220e44186aca8c70e34a31942ea90716943bd85b6a903132c2728cd908d651fe32d848ca8fb0e54a1785a127b551860878119165e0e4ca30513986fa44e43a6547b8c0e103aa33c59521d1516e0368286a88f0e4ca2e5431988a516ca189467288d51e62758565102a16d4235947789ca3362a33c39328cd51be27285b4a8b73114a19945b28ba4764a379446a8eb16942da547189ee0432a37d45d28cf) (ReplayFast.packedGroup 6 0x178a550c46708be189c8b449c38f362152431c60725b6104406681b0901315b42b385488a0b166c40442cb8a0a0b2c0de8a5090131e1436e8d028ebb1cdc60f42cb8eba1414a0e8ab110c6336427285bb0eba1414550941d156247642ca886319b213941658c0d101248e466e814b018e4f141c78c8d2396043c1a9836f069e44fc67089c713861dfc67183af0cba343466d8125026e34242da88b30aca159c3e68521095e06d420280d501ae19cc05280f518ae19240138067051534362c286cd0ea247aca2f48638eba0b2c282941d156247642ca880910c6340c6068ce10cc216241c0847d0cee50b487248638eba343428282cb181a5074558878510c550be325847a90c7338c1d78ce10b12518c4314d0d8eba1414a0e8ab10efe1d74282941d156216948ec8d058b2a16da681c3970eb5327ea3b883090131d7428291d910120e3ca0e8ab10b2a4f140638cd90d920b2c60686df19c20e0468194c690131b243ae850515420b2c60691d9283a2ac42ca8c8d06f220242728cd91a1a336c64f8cdd27e652fc3c28d049a1b1b2436e94bf1a0b338467194ad298d327e2728cd908d6132c1bc811709da160c2878d05109a338441b8c9e90131b243ae850523b250745588595247233746868ce1227e201c36e8809018e043c66d8ce319b213b439c8583285d34363ae8505283a2ac48ec85950596303464686c90cba34348eb545f89da143a878c3af21e150760df81c115412ac666f81bd156114163ae8505283951262d094c2900f1684403541da8be2eb288fc12b05c92cbe2d08b2e9a270eec144c7010b4e1dca142c28906b60a1264dc12d24f930962d387010a911ffe1c78c248f3b15f4a1e88628a0b1d7416587ff0372303464d85790b2233642c98ce10b1e336c3308737015a0dfc410889b1146229441b879d034611ac40a85050929326e0dc8c0d1a26162c056846b0cbe13442498c9b1061344e0dc8cd909ca344c42f8ce0a0bf029c07a4d138372139460688211a1b226c8778d098b6a1694a588ce28fff1d743ff8bac9a0b1cdc2728cd9298e11aca4b4d039136326e87794b1297e338a611c4ed10291ffe56c87ff0b2a52fc5e24c1fa92e1d3a5fac0270bba11ea3ffc7ff05962fd260ec12d0a452fd65fa85950b6a159c60f83a128ca44c460e4c1f8b2a031ca4e91ca983b16ec3c285950b6a15946888677183a306c64d8d090cba475c36486cd111e340a60ec683223e134460f8c23113e196c1e1905e97eb2fd42ca873907421394a7e812d1a0a307460d84ed28ca160c23594069a0b13942658c1e993f16541cb913f0f0a029ca0e4c1f8b2a0a54a6094890caa197ca628d0897eb16545fa913f0f0a031c2dd93f31a0a132ca818c1e97eb16541d08d1117ea327c60f8d130cba0a54a3294c1115a132c87985b523ae159436486cd111e34325fad11f0b2a0e84688923909961394a7e812d29ce2fd460e8c230d9a518ca2454e7aa0a539c68455058cba540e14a9488a9fb065c07681aaa9f3056c0ca54e7852a197ca44549d825204b4a4e54a9852a517632f90fb89a2522268dc5a50efe34561dd87748fff0cf43ff4d118b2a4432597c12b100d1ffe3ae82cb0ffe2cba682cc1f0cbe3412651c0c7227d1ffe3ff885f8f0a16ea404c5930b4a1dec2dc4807872e43a23ffc4cb101206e42c987850ffe2fd458a8397227e0a54a5f94e72912328a3ffc4cb074206e42c9831d066e52fc9f984e50ffe0e5c5778b45167a5174341865f22751ffe8a7875b0caa1b2468a8ba102a21ffc08790e91a222d123ffc2a506e20b243ff880710be1bc45e24d159a2a3446a2e94889a170e5c685913e9013164c18e8c8d066e52fc3c28cb919c64fcc1d382a510123372685c4a3237d09a63448268965f0cdc3ae82cb165e2eb491a8595063a52fc68583a128ba52a487d8d1a9a1748d41d08d0b1a365174a544d0b8b2a51741e2881b103a43bc87994650e9e16142c48d111a1604b4a51c0c70355517614a8b6a965f0c74a5194f9181a32346708cb9165e0dfc32e83a70b1a52fca2e8ce328c61d42a7cc1b9074248d45778295078a206c87794bf29622d12a51c5910b1e528c6068c8d19c22cbc66c950119b5330e1da8783198553ae2c994f8a9c70ecc14154dd8c66080aa6dc6cd0591533e27d810ca8d70cfca30c78707a931363c1838b0b2631343ad53ed87161e249df52cb867e533a880c38b229d3fce1d791009a1f0ebc37894ea998f16543c18c6499870e1419c83d4845f0a44106865f015a08ba650c20d01ae09a2636d461114131ae3428c69875e21ca632c5a50b6d301627285ba97c70ed43be83d497830b047f9475da9ba0b2c3ae8c050f0e1e045e08be31942330c96594b1115a43cca35865d0e9e20842bf8b408f431a0c3d04be3867e0e248a38c2118d231b46358c650afe2f8ca56886298430ecc14e83d0978330143c0878717820e240d6914716d62f1414883ab1842331c2bf85851a1d4b2e1c0837f1685301619f8c05076a0f541c48bc0980b0cfc1ec829d180a2dfa612c12b035130166028579067e0f641468bc1228e168433b8c21184a3464a718d0a98430eac34292cb1842308c60d93c18cb64e6e26e913aa5971a14663865d07024b2c87a4cc79a2e34243dfc65f0f7d331630281ec980b0cfc1ec829d051a2dfc6028bc09987)))) (q (q (ReplayFast.packedGroup 6 0x60492a80008e17192430281d50ad60d7474e83e90c5a178c8b4868f0e161dca686d509033a066c8cc8e811aa235e40158d0caa1354246bc54e78c06539aa84cd511c9638049d486a100ae014c7668e2322ea36aaa83c62b2419540e3b9868ea9fb001430281d50c920d8c2b893a708c618b42f1920d0e461b1a918c04d2461539e24f80829ddb3bb4317862b1c6d3bb677686331c5d531602c841ea987066c0cc804b0279530632491faa8bf066445f81b911a54e9e1f383e908c54a663018ec280fb01f443852718ba219d292bc5eb0bda38fc0278df2a2bb184c31d4ed983ca0922761c49f081d394e25586749b6706e44ec4d41833606749384d0989c61902670c6f91b661b1a66ec4c11b31336e1b3835d033a188c314828301b92e3672184b71c8d14a61788b8c838f19dc36e8524800b00147254111811e4e82002cec9038e0d541b3824f000a336c2b18043007e15d425881110452337424585291b9133760218e8099b700146a8495f812e02c2294c19912bd04466a08043008200fc66e86a71afa04443908d8c822335846b28d7106aa158c1b185711b120b9c2948e52800b00146bc407b8c423a2a002cce1038e00a41aa8367049e00147618cdb00b201ec3538daf21ca095413e8e270c4207e474587df086e463c74381e1009e381203dc05907c208a401480970d4e3424743804f009a38146e681cd03c21f543ec87db0f1e1ec43d580af022201ea684c43722b9336e0148cdb0d4e3a8a66dc2290aea06642b1819d0c5a461c21884490962342476c80dd04fa139c66d848b15e206ec6154cdb9d0e336c70c4ed98d4e36ba684d15d1a113b0e03c80fc99b7015c30b8e8a800b08a467081c700520d541b3824f0aea06642b1836319b607740e685f1269a1f543ed87ab24ae3b64257800507c201649d8807b086e10ec73e8ec3009a0b9c6e382c715d22fdc05481110f1d001603c8029000a10c407b93a11d3900162f8934d0fb61eac3ec87b104524ec49bf800501621224a2f8da71d32112c9d04ed999b617c49a687db0f5633840e38029033a463476c93b126fe016402b8da3274e386a76cc5f1269a1f6c3d580291d3a016421b807b1d0201346e48ed903021c9c73352578e423b626c0ce9d08763ad266dc22919c20d541b3824f19b636043908e129b03188c2ba83550ac61d7c5ba86a90cb63f945b684b109c64a6266dc229038e0d541b3824f0aea066c2b1819d2332012c2ff93c90962495c6c08cdb0ebe2db432d8b749b0308a46c08e60a4af08a41aa8363063a0b8c5b6872109163a5a8bac19d274d4576245915c9dcf1b5c1714e538a120b1c5fc4dd78606490a671c19b02de06040b98df71bae0c0c0b14ce1838e0d541b3824f19c21a746714e2ba1ca03ca703c0570a99338e66e8d850aea06642b18acf19c6373c02684b11d1e36062458b6c99c706846c24ce1838e0d541b3824f0aea066c0cc8563033a466402584b10d3a3a3c6c28dcf091608a44afc1a115e1071e1aa8367049e23ec0e3835506ce093c0cd835d033a394c6708cdd28c6257c14181d7004e338c6c0869d1b09360624594c099c736046718e0692bf33740cd819d12be495c773825b1c56075c8ba525792be067406e819b033a52740eb802707ce495aa60c3e70d3a3a3a66ed4c119ba3602670ce53038e0d541b3824f0aea066c1ae8563033a12c41f3802703ae0a0c872949d12be53046708d80a98308941148e06a93b527412e82591c5d52762ba856b0ac615c46ca825b232943960ce80dc9ca7071c1aa8367049e15d40cd835d0ac606747298d6b1cae37cca60822b09620f9c01381d7050638544af826301ba36620e3c35506ce093c2ba819b0ac606740e38e531ad652746f9822b2982439425854c19be608ac0cd819d28c6122c8728e3ea93b0d541b3824f11f5476670c82591b3933866b48d5f1aca0964113895e91f7066c0ce88fa838f33841aa8367049e066c0ce81c7044e08a447d8d649d17067406e825526b523fe8fb807e91f707b40ea85cd004d071e1aa8367049e33848ec85630aea12c4a31819b06aa06642b1819d11f6009c2ea85db11fe1a3c32d897f229e1df43bd896d038e25ea47dc3550332158c2eb85dd11f61a3c32d897d229e1df43bd8e8b12d1518e0cd819d12de25cc013545fa8be12242428d70a8bf35dc2458e7ca85b066c0ce941d925e24c4013525792e6035c6ce848b1abd47661aa8367049e066c0ce90e587ce24bc0134ea78e021512745c1c712ed33861aa8367049e066c0ce8d8119c2009c0ea8e07044a24ba6d9c7210ee533861aa8367049e33847158d81033a0f9c1f48e8b1d4e00d4310806121ca381c11285f723b636cc3ea50e58b9a07b26d9c69724b207e492b8db299c3066c0ce81d7004e17346708d8119c607b47034d0d80b218542f5925500fd338e112893099c3158c2ba83e70962338c113897321ca33842b1857507ce12c4113897321ca0d5432d8d0d1b19439611383e706aa158c24586a71d0e196c74b8d0d92fe1c843af4ce38b9a0f9c671822912e6122c0f68dfa9a131a9c7434ce383da3592670c6a71af9257e0cd819d12be25740134cdd844e359266dc2d703d5336630186010a4132360ec81d70501315e89f8045100d307e2798522981b08641434ab187ce0fac25446e78afa52da36cc6d90dce) (q (ReplayFast.packedGroup 6 0x544c6b849eb8c524b3a480c1110c52071c103856303ae066c2b5819d1202023c04980270b6a336c4f58e870386517a743c9eb1ca706ec4ee4cdb86aa0d74a1a49eb8332248c0e0890c9203044431492cf000904464808d891202336c1aa836713d609240e38e4b02223a1c6ff8e529d0f11349d041119202392c0e3935313d60d541b3824919b615d42b184ab2762066c0ce8e871bfe04449d0951d004d46460cc951a9bff15d42b585630ae235cc1128dfe9d0f0664a16803f022237148fb8d7292030d541b389eb04924d4c0e38e4b000a0d741408e8712025274982895d044a26249c587db2322394c96391d89ca7010ca1649899b5e0964713495d9be209646c949019c963a1c1ae83670502336c1aa89eb0492071c0cc8e530bae25744808225015a37f44c492bb23bd394e9a9835d06ce0a0466d81c70aea066c2b1819d28c612ac9d88e53004d518e0cd819d07ce010c0134e8786ba0d9c1408cdb26a6071c7258d731ad2357c12c8e86a3331de43ad4e8787d2066c0ce8e531266009a729c5750ac6010c255808f16fe13345c04cdba6a6336c8cc835d06ce336c14085751ca60d544f5824926a6071c72585631d0e547c25594c3090e518c7ad8225011e306aa31d51928c5547e1ae83670502066c0ce80431a82009c2ee89330d265272a8cc2251eb712e46c94e878336067421994c30086350401385dd0d2652744ae82251eb5336e7299353038e362466d95192a3e10e42198e86aa3f547c04782caaa3f066c0ce951f004d54660cd819d0086009ca8c951f859654760cc80932a3723040db88f6aa3310e47624cdb800a0d541b389eb0492071c2fc8cdb251a477c22c86409b130d9c1ae8d88aa2f1aac6be4e5386aa0d9c4f58249000a15d42b183e70b9a176c7295513844a37eaa61c4b91b39466625c8d5e93d74d4c0ce819b233215d42b184ab03aa071c0208027276227ac6bc48eb91d606dc49149eb833a066c0ea8041004e46647408199090e10cc48a89eb283b024c0db88dca7630fa40e3835503320d746b98e77090e24540d081b70372371446e89cd03160f429a9c1c7000a066c0cc835d033a497c0ea86050082009c0f788f9036e06e4461912d1285497e6bb81c71c960d9c0cd8355033a09247f28225283a066401f8dc723ef068456750e5886a0b2a03dce7700b212dc25c8e8f1b3a1924311869304fa01ec70c4e979ae612dc6c24e61896e3a3a709c6d30eb5342636986c68f53075c3d4487f9d02110475a47a98bf20d8c2b886490bc61c9438f86c6838f071c07e470b80fe47dc2a641c78e163b146a88e4b0f520d9c684835d050e06740cd8355038e09248cc8d6f0aea15ac2b185711c26183c31486270c4a5274730877710fe2e2c34191949c27384c72587a906ce34241ae8287033a066c1aa81c7049246646b781d5000a17e40cc85630ae24d4c102949d1d2e009c0f2804b0a46398402b8ad116f201fc5c187a302321a5c6e793691b1d3a5ea4e89349cc338bc70d8e2b89823652709c19d03360d541b381c70492466400285f908624d546a247a986aa0d9c0e382491a120d743d484312582362614190e48f534d640ce819b06aa0d9c0e38249233235bc6848e4b06ba43941418629040e0bac7098e610ae2158c2908e8100fe1ea440787a5229a3b446c4936d2986497c7334e138c52081c0cd856b06ba0d8c2b887250e2e4e4418a8545032e05926b7c02b005e35c20e3cd09000a071c6a88d6f09c60d9c1ae8e2b2a2e0a1a6fbcc1503762bb26b7c00506aa158c33b8df70eb61c9c6fb95131add36269788dc89adf00146fb819d033617e433a85db0bba009c01481c71aa2392ca8c84311c02113c6b78e970f4a463c9b08e93277a36226fbc19d033600142fc86750bb6177401380290cee071c6a88d091c960d9c1ae87532a32113c07990e50506540c2188e971bee384a74bc07f1cc3016474e4df79b1a1e948c793bd1d2d35be6b78e631cc237dc02c85f72761546600281c71aa203cca8bd3591a8a0b2a43fc05310fe1f943d5918d1a8a01fa0e3c5f90ac615c424f845527a6071c2055515850e0812a89c35506c64f2447d804b05c5540e1aa83630c524f2447d82070dbe012c19882e29aaf06e414b4d09800a192468495031aad5446016802b1ac9543e347877929bd540e2fc86730c460d542b5835d0ac61a3c3bc875b0e2e1dca6abc0051a12539c3858e4b1afa355c743802b2a0638149de85f70fb61eaca8793b126fe015c6d791751c4d543e2188437256a3a8aa81d50f0c0a020c27182ca9a131c2c6848ec4a413188c3474d098c460014324856b06ba4824a818623000a19243478623000a0d541b382490c0a19243bc8d090ce1482631180050c920d541b382490c0a06740cd91990ac60d8c2b8871f0e2e148490481ef05c6530c34781950e021c0c0b652098c4607540099208aa1f06740cd919908624ad4a86cd511a8b3a0421b8e9c8e1700141b3819b06aa067438592552a1a35148cc824929cd351621892b51a8a35262218e809a8b352421a8d44aa1b3544385950b888a3ad2a84c6a11d1d460e1b3835d033a03748c1923ca9fb13046ce470b8e16495672586a11d9934363508eaa8e1700146a895091a1a1c2c0ce819b23323a042f581d50c723a741f4862d256a009c90694fd00963b547338dc90c26) (ReplayFast.packedGroup 6 0x2e3625184a71cf926267648029005e00b435088778332067474788771c151c2e385861a920300a4480470b9c86395c260870b1b312406017802d1c7e37cc43bc4a710e3091c069470b81c62e3230dc005131201b4438861b2212385230dc005131201b44388ec90c3621dc3858cdb005624046b54cdb800a014403f87a30d2e4b243438ecc8e1700140288e4f1afa389c770802b0e1521c630d8ec910e221de6c28cdb1bfe3a8a438c9891d921924002806b00da186c028887710e235cc70d8ddf005601fc3d18697259248fc12a93511d5d21c600280510c362624036806b1d92192443b88711ac618ac9068d8c90e300ac03f87a30d2e47846f28ec90c9221c46c592c904aa4d4476a4d8b8cfa3b247768e37241a38ea43bcea31afa389c6f4802b0c4221dc03f8ee50f46497c9a84d698d5638526b1cd7d1ac635a46c5843d10ed3fbe7ad8db502893d6e2b5835d06c615c436387530ee537fe2228e990862110ca878e769bc717ac1fb4db58c921dac3484daf9eb63f926c2d1fd1bfe336c751844508863a6473b94e71a19336e21e8ec4931301e4079461b800a01e403780f7000a01d44c4835d00de0d9c140805100163b240e38d770c36389c6f88e151ad2336c70c4d7788924a6230dc00500a2186c72b8ee11c1636147478cdb88864ea230dd51123fa0014028861b0fca1eac03f8d7704c62d8c6d78cdb08863fba6d7ce4f088638fa30dc61b0a9a07e41318d9893130d74002806f06ce01d4140807300a23b244c481c71cba36bc72b8e3f1c2a36647278d6b08864d726d7cde326be36d43508daea6bf4d7c3d18697221222049b48ee0a213389c3508e2e9cbb1124a874de39d9210c4a878d499a923b126bbcdaf088636724c4c0051cba2624a858ec4931301bc039807500a235dc6be8de91b5e389c4c491089aef014403a807300de1aac0a7cda71bc635dc70f935f0056025c12c814ea6bf00049bf945e9cbb0d74002806f06ce01d414080731d9238546cc8e4f1ad63774723802b088a4d7c9bf8e570f4619243168697247e3974348876b1cbd543e24f9192a8c718b4349545b86620cf40b34e53808e394a95dc36706ba0c14a2d92648f2f013c95d46d18f2e1b42a2fc1771ac550d603194349ca7181412381ec9acb357c6b284c11d7d248e72981b90382248a729ce53121950d606f80e5000950b602092baa6ab17e49aa53b186aa158c33b86750c021d6a9bec19b033a176c2ee8026a6a710e416553518c561a4a963c52529314aee11f8cc4a4bf095434b81f8a21300ac9bf8097029f053c3d1461f8c3e44228fbc443059547d621b82caa3bf066c0ce81d700ea009a8ecc5f7007647d48ed478f80ae01fa2e1c071060608020fbd37d03de0b54292414f839e1a5c0fc81f70b86053c3c74ec38016037275cc1b915b53a5e5da8e8783722b82730ce471d7e153470f4e058b1a0e0c3a74dff9c9e10f47214dcd9aca357a6b8c07526a1359625d8d6189723aaa6afc5750ad6158c2b88da7232a12dc6d148c3a41a05120e3c62d24c10446245895e800b00140e381111286230a4a4ce811d8a10d474e49479c1613046c949438c06010c22b8ec29187230c08881c71c960d9c1aa894303aa09244978cdb128e089407381d71ad20d746468d5f04b224ca4a3c19911ee175c0ea8d65015a25242719187128e25124a1c1c71286010470081c712860d541b380410492373401f8e4b1ae208946b04d7186aa0d9c0e389430082092472581991ae235e26e6c199159e06dc0468a469ae308948fb4943833a066c4a18026928f10d46fe49438b9a04440e3819906ba23e44a381ef1ae2025489681b9128535c60cc88f909ce306e0dd8952928f0fa446181111c9600141b38355049250b466d8dff086a251c2ed85cd09c619d2461c8c3183635f4725836706aa075400882491c0a0894a1648c39ae2306c6be81c70222039c6d7800506ce066c1ae819d1cc206846e6803f1a82009c9308281036606dc1038de9118605749dd4e61983635f40e38e4b06ce066c1aa8199033a23e40138041049238141128ace9ae3306c6be81c71c9635c4743836706ba0a1c7304e878222039c0e34e6198363b8408881c701ce4d446d784c11d4535c6770836706ba389c141825b033606640ce8ad1126a009c01f81a11b99306e08881c71c9600141b383550ad60d742fc845b0c82188c31486251a820a0c3bb804101ce0924a4e8b8b16c61a0c6c282251c1523ee3c383d68223071c00285750ac604440eb9463095623ec3178d711cc23ae460d82069cc3071c08881d728c635c473e819b033a18e47308041004e0fa474c843507d211744a34e61a4be35c672586ab000a04442ba8563038e075ca3184ab11f618bc1038ec5183718bc324856b06ba17e4a87867092031a846c248fb9202392c47d8ebf0d423ae247dc1c70222075ca3180050336067447d8605008207bc6a08027040e0fa48758c1b1ae2121c74b4d7187d2398260dc5750ac612ac0cc89150372273247dce4b038e044448088fb0aea158c0eb9463095600141b38355049235c460d8635011e461a60dc5750ac612ac74b8e61090e023c60d8433087e3a8a730ce611ced35c60cd819d004e17342ed867491f7088447d8e871ae123ee02088fa9fdf35f41128e049d0f545c1128fee9ae335dc1128fe499b7))) (q (ReplayFast.packedGroup 6 0x3aac2a68e1b00da373203dc07b005635e403d802d1c023b240e3802900f6098420a80790332067412380d3094e1c2a130c02d005e06640ce81e31ade37ec251887080f7016401481c71d9206640ce836300f609840f184a301c6034c1108247128e47642ba426180f61054725802904c23594036819d0336075c01383e7082a01e4385426180b218641308d8900d601fc3d1869723c2398420f84b71c5e4eac6f54261882a357c6e682611c3d01ee1b18ec9038e17e4324862300f619c433984a30442091c1fc8ec9094e128c311864900b21a4c12a87d704fa4764a618e7c8faf3b24253805900fe47643d18e190d2e4eca1fcc0591fca01fc3d1869709721a4c6c9825504fa4ecc6f8407b838e188c764864906c6016420a80290bf20d9c0cc835d033a0fe43eb807f0f4a1e8c8a6918f0d2e1a4c12a93b310ca0a048fd887701a6540c23e84a300f64d8c6d7407b87ce3b242fc86490c461f5c20a807a90ef016403f87a70ffa392c1108297077e21dc0cc82cb09ce248a43bc07901f501ee03d8e7c90cb3b24014807901c609f44328221048e37c48ed8e3b0bea1d4c7194865859606640ce80d3094e117a3ebc01b24090fe631186490bbe17841fc43639d92071c01487d7000a00642fc8623003619242f183630ae2219436386d70da607bc8fe867290cb00642fc86230036499a3ebce4b0fae3b342608daa8faf016403f87a30d2e00140368ecd0a9a388a30cc6190c4238ba3d4c019003617e432486230bc61a3c2b5835d06c615c4670473b87ee450c8ed41e388aa4a62067c47d1af900a6725800b038e0d9c1ae80290c52033c0f195148aeb53f474741e38016001403c804903c615d4071870b88be0b2a30dc1bb146d15d6005800500923512067c1c7005218a4005800500263b242fc8649019e47ea014c02903c6002c002801100263b240e385f90aea002c70d8e2f1b1238aa014c1e30016001402481c71d9207c402b8d450c363624a4e80290f461a5c2a681f90c423aaa014c02900fd186e00580050022004c2fc85758c92188c2f180cf819e1924008801307f30d542b1868f11863d6a130c05703e201fc3d186970a9a358473041e3801600140e38ec903c6098431380491d02012443f8057008e00a4764807f0f4a1e8c8a686970a9a0fe41fb8e011d9a11f48ec822125190fe60238ec90b7e17dc0fc8e0b04aa004400985f906aa158c32485e30d223fbc067c671019e19ca0f1c1c70016001402381e31c4601242ba83f91d02380473385f726950fe62b8800b0c4e004c764856b07f115d60058005008a37221fcd25b0f524aec2a4916684c3189c22792ce83c7002c95081c79d92186c0e3843124da35220e3cec50c363b240cc819d0e161f5c0e38029005e00b45c6873b01a6098466d41c78fae1c2c30d8ec9038e078c1fc887707d2477c0248e8087f3186c38581c707d20fe48ef80492a1238fa130c60326ed078e7648b8d014e06640ce800b00a201d403780d31102091c6bb8dfb00fe34f470c82611b39071e3eb870b0c363b241b3819906ba06740f185750016014403782811102128c0e380d30442091c03f91d91be6257443248819c8e220470f457583c61f5c385861b1d9215d443bc9011c3e015c43b490186ce0d740e380e3050121de30b88769103369c47f888090ef3b241b3835d038e3a2c140457583c60fe63eb861b1c9615d4a4e83f900a601fc432c7a30d2e4b24884457581aa0fe635083f883c7186c38583e923be011c022863500ea17ac3eb8ec903c615d46df8dbb1b8e1a842518dcf0c9245d46c7805322ba47646e98221241a4ec22bac70b07d2477c30d80470fae3b242ba87a5229a463c69f92f124aa3b247008ed110ca180411080828aeb05f400043f98aea15ac2b18571232a038c75f41e3801621ec43e914d231e1eac1fc80011b92338c08b81e28faf1f5c30d8049099601e43edc46705951f5e30d87d70fb61c2c1f491df120221dc03f49019d921e948a686ab131121de02b8d688fb71c2c1f487d70c36066c0cc819d01a6088443b88650fb61eac03f800100a205bc8c8802690ef3b240ce819901a6091c3558df28faf186c76486ab10ed1cee7298dfa8e17186c03c8ec90e16240439d8029005e00b43eb84cb1a76129c6864d3b8332067406982471bf6119493647d79d9206640ce8b8d01a6091c700473b8d561cec76487d700b201fc3d2914d1a7634fe23e8de3171934ee02c807f0f4a463c7648199033a034c110824710ca38023ebcec90332067474c84a301c6034c6d18221048e014c6fe807f0fae2192686c46105951cee76486490182030c02380450092029c39d87a500fe000402c805700aa05bc73b8dc51bfa386c6ef85eb2696375c731473b9d92463c39d8dc31bf617b40f18675058e1804749473ba29a3a742f583df00b2185403f87a323c2107c6b1873b0e7a34ec0e6879092033b240cc819d1c86016443b807f0f4a1eac8a6918f10fa24044c480d324ae48b24c4c47d0946129c72391d51c7d24067648221048e21946f9487783320674480470b8c361c2c4c48d0d014e3b240cc819d00b2185403f87a50f4645348c791e1083e1a8469f8d6b1ac63a3c43b84a710ca35f611080d29ac717ac3558d6307ed35ae69f80a70092011c7478e0b0bd64d8c3558d6388d64dca66dc2471fc9) (q (ReplayFast.packedGroup 6 0x464a6d4db58c5236d296ac6ff0c814b26027932ea5771b842f152ad8ace12aa950c3ed07ce148294cc047008a0b7a770c3911dc20f52937c39106765182933c3a328c9363e3458d8ea4bf002c09e52599eb21d6292bc38f221149568eb804105bd442609591090ffd48fe24893e31001393e7278bb4a45b17543158dc5004d10862108464a433086405d92d2a41b17e48ca92cea40b17fc2fd82e4a3fb180433951f383b2075c14151df910e1aba8ecd22f0e95475e16f8f6303d947563028672a36b1bc43b44d8585561b8c36b8d84a3331d148f951978b2e0ff429051958ba219ca8c8d18300e20a026d5c7431b55460e143828122ff18bc10351758b3a459e1c886df233145762cb91969dc33b8460d51438dbe1de460d447f89f615da0a6c6f11a8213b40a6847ea2133d8c9cc82de9fdf0ee4a6f4f6385be18241714f5b85c20db40ee820b04593d6617086051bbd3bb67b1822b1eb107d601f813c83e707d40f9941284d30eb41344ee59d464c4c18a4ee185b2201a76ac5a1100e0b643af4ed180c6019c1404ecd82b250ca75fc413271201241244eaf8baa176c3474eab8c5e1a42751c2ab06213a6644d8e8fa1de3502176c2ed1d1d3a4e1b08248859f0b3c1b64e8f874a0bc412f93288327043c0c94e8b85561c0c1894e7d850e0a043178e7780ce081a731d03f20761a6481e4e61886218ea6e4c3bb1b91395ea6e9165040201c42a54e478556386c88987431c8d393e52c832317511c4638887769c8f0aac88983b70e8a3612721c6e51c7f04cc1724e3b8c561c4a6c0c38d1b020b7a71bc68d23693726346868b1b9138ce3bc870302d61d6a717c0490a4538ae0ad84230a95389e1f884909c47076c6e64e1f8e8a085c1b64e1b871a079c37182e09c331974106822c9c2b13cc4474e0b83360ab48884e018dc61cba6ffc071040937f60918135004d36662cb8d989bf70e3c90c4df38b8e49ea6f8c36106a60d9c6df4deb82a22b0a6f4c36106a60b826f2c11f004d334e54d814b19a51b4636880389bbf0b841718ddd809607b24bdc97712f6178a6edc65d1855374e2c4858d1695373e38092ac9b9b0ab40134dc9871a444489382af0bc5371e1418db5050d371610c828a9b8701242334dbfa24e4c441b64dbb808e4ce26d7c39f1b5d36d603682069b5f0e746294dab855e0db2173cd8105cd369e1b69127042e178a6d1c0490825367603382009b330ff42544d95859a0db26c9c5850cba1d3a6c8c3771b15363e34685e29053085c4144d8d808e4c9209cc38f0271362e32d94f69b1304cc2934d858bc635e40ff83129b030d841284d7d859e09426bcc6fd0e0e178a6bbc4931ae720643f74d6f871e43a26b5c3a722fd35a61d6944c9acb0e0ca154d63920252d26b0c45b25a9357e074918297eb0fac5fa4d518b26527a2fbc5f7266d218e30388629a930e2ca354c1d89e63072373c4cf0dcd351602b93788e7b016c92c46478e7a191a6a0c3a927f1209e1c888269a7f18ac6da4d3d80c24eca241c58509052f8e1c58be2807300e497845418c5a150269dc065277534361c094c69a070e4c9ed41398b3604e2671c5932905338689091d6835b0e240d6451f8c0e147a66ec04f264d336e1c594ea983716846814b8d88b24bb2216c0750859262626b949092bb464c9368248929316941dc877290c7102c2cf8862928f1b942924901818a1ffa47fc0c71935230e3818314910335ec6bc857690ff0a7c1eb487787461a14149913a8ab311ac2c1855890e3156c2b288658dca5212413c6df0eb11f5e14182870132513a3d6c38d28320b823d4c7010e591e962cf81ae8e7719bc8df470b8dfe209a30cc605048a07b228fc04d0a3d16fe0328103030a05a22bac649089f18b434743f98016461a130c49f0ced071e24f867081ef01ac06e4053837233a2014c0291aa250d4764836703320d740e380f700d2019c043828104c20fbc4a487a900a652745248363836e2b42130cec9038e03dc0348e9d1b563a044a184b91d6903de21880f7000a3504076926d230e3a7474084331d69071e2b58563038e001407685b5059603dc0cd8199033a024c8c88027183623e20e3c3670ad60d742b880690112019c03280870502151c5bf92ef1bba376c12c8d9080a701a402940cf8bee033a0a7c0c90ce103de005803d0009033e01d873a80f700ec2fb91da80a7390c72b806319b900a6764802900a601ec0e38d4503c6360203dc05308623b249aa81c680a7071c029807b089e0b2a029c05300f701ec74e405381ee00a40e38ec907d2477c937836300a6053c74083e923be06740cd802703aa033c0cc802f00fe1e948a68e8b0b7e0fdc23e80d3044247642688fe4819f033c70c414f80ae388a029c3e90052477c0a7805700a636520a7c35d07d200a48ef83670502392c0ce819b06c6009c0ea937d01ee071c764926f0c4e1a4c13040cf833206746f8814f019e47621b1c0f7038e3b2493783e90052477c725836706ba0144037828106c6394c13043638c4e4982130c2610d4639f4730802f11fd09860cc819d1c163a3c01691d900fe08843d280d3229a4d920a7cdf11c3200b43d6936281ef00a4725807b000a03dc028801b1d32477c039806f029d03de002807904c201bc07b4261800a014403d8e4b038e3b246b987a9005601fc3d1869700a2) (ReplayFast.packedGroup 6 0x10c40889040ab6f3c8421b908aab53031c25655a1805601fa94ec23d19b9480638d871f20d9434611e8dbaa08318943204f7b8c424802088cfd3253a044438d90a482231c6c2ff85f90bfa56a47e9908b086641043ec87b1022203c485e4f4d84aa34f2088d0d51fd610cc822803b044e42f407680e71e9a04447bd50418e361c5c38f85ff0bf217f484595a120823fa483390d100764d82820cfeb007601ec113901d26c24102ad0cfd30bf217fc86dc0f101d63f9485a81e11e853f4e2fe871b21161c6c790871b0e3e18fcad4906d0bfe1c5c01784371fd6568486d832705d63f4aadac4171e214a7631f929ca0fb41f407790228d031a043c855b38556386a809c591297d3f4e8528543250a3f4c1779012ab63163c29055af8712537aad6c56d0abe1482ad5c5a328d916ce2b285b2ab5318fc16555a78b2e1482ad2c0670409568e07883d8a4bf005c92f55a1886e05ec85285431fa5505e2c79416ab3b163cace4b758cbe2dd2acfc4e50b2249442d9559d8a4215942db4ce186e20a5432e8ce0ab371e1460d55998f121d6aacbc58f21ed4a4e66c86710e8a4a4aacac38b0f120f5a880c787220155ce36f9572ab270a541e25591863e0f12a26c7872899563e1dd8770ab1b189c21352118e7208349088c6a98db120c3668c6caacf01b48d2551d875e06d29cac2030402171c9ca4e8b86623a2a6afd3a11abd0dd61ba9566a93f0e54a4f4dd3874e547227ec57f1ba50ad615a84fc8a8301cc2a051f386ce00a432a8355049d1f7603087dc8faf47cc3eb475d86ee1d721a4c379069150a61d494288a630ebc2984c678726319aac5c06b244522fe0dd81bf117d551637284012a8a1492ac4cf0d087e3c5aac3c1bb037e28b2ac2c2e125b60b7aa93c1c12a4d560e0ae927eab0316ac491556786fe559aaa1c1c12a85390e19e8e42aaff005400580d2a67b047c99e557d8c0e104aabdc6350bc555e6024840e9b47129c6d1430f861e1512abbc21d0ca50b9e173840caab75564786955b1e2d55d62b6855f0a4955ce1c8875eaae30d641a782e0aadf04ac0cb556d820e04f2aafc1d52abd55ae2d0875eaad315fc2be8bcaa40f0e1490355678706305aab2c00f055a049c8eb556389ee05b2ab0c44320f55566aac9083086e426aaafc1d904955576aac8f0d2ab710d47885559887a110c83a533d89f64cf2aabc227044a3d12aaad193081646f430382e4aaa717ec2ff82e0826b04d420655518bfa104276ac3911da91d962bf857b19e50be61d4876505f10b9e02782e68db30e4436c875e826b0e3c09a80490351553e19e8196aa9b167c254554b8186009aaa4c3ab16f9551e30293b6a67b0ab499e5545824e009a6d3c38d1b4d54e60e09538aa8706ec48455418afe16042bd8b52aa7f0d3c3bb553da12a42cc21e8f14aa7707040dd8b30aa7306ec56b541b871a506a30dc1c1037e186aa9bc6030815368e3018da29bcb00fc6f28094aa6b0554751553386ea0dcc1bb8af89b2b0b4c6ca52ff8e820aac97f42d5831e0b540ca42e7871a012402682e6aa630ab408f810caa5f01ac0368ea2aa5b0dcc1bb897caa5715fc2be8cea9b9b449c6e6836caa5301a407d501184ba096480847a5818e1e92a93c1bf119d549679c822b1fb5548e2bf857d0af63482a90c59b1a05547e00b800b028554760a881b4a5771b5495d551ba9921fa63f48c6aa6bb16649ae487f876a0e1c43f51dfa3be22c2a53cc1b294e5122a8cc6010ce9545e14f9162aa2b093c0259472aa2745ac0cb5511836e29b2a85cc6b2a1344c46c55503959606dc5af54fda2621d3aa7bc2a527b553ae0ac81fd062d0c2691993cd035109c618482709bd717e4300872a99a737ac66954e78bf244f260ec59b1839537e2cd81ae841301c41044deb829237aaa6ecba917320c7c5da54db8b36148aa63c0cb298704a40d4527b8c4649eaa5ac2b706d9527e33586db0eb11b0e36182b6a93b0ef41b6549184023674038818ca90b16642905483915a13b43da54358b3e04a4a1a54518dca5142a35c8ad18d551861069336a8bf054417b51b5875246d240bc387284d088e1bc822305860aec40b5397a72e53843ac544f814e44fa1e9c3b107a54dce1c583b126e551361c59368a86b03340d55433988e0c7c629542b903650668779266a8270ddc3a7540389f604341b285768d8318c436053f9874e0ebc66b53db841a0de43c9475186fa1d429ddc80718ae050215fd1490f260afc11653b39152466a6edcddb1a52197c61e4ddb8cb6376a39dc3950e75384e1ca8e12a763092432493ab8c0a19c23dcc7012499054e3dc8152a7531c0c3bb53998f02509a362c6c509f60ada27ec4fd0d8d094e39882530e654df629185250dc2103a9bcc5d70bba1a3a89cc6cd0b0a045c89c537786fa362a9b9c78707a70cd41e953698b32500a9b2c6830d0e320298ec2b106294b461f092d08e231b74396466987721c42331c59d237e1d6c331866926394d8e31385e2898f1a1c263535f86a20c529aec6dd0ead4d2e8778c6aa5a301849688d3ca1db0ec43c0870321d94cde1d28685285109960f8826485ef0ea417b4817902e229c3a5532984924c9e302826aa64b07f4140531185620db21a3c5ff03dd09b613692bc84d701040f7426784d60d1c13352f18e1205749418d710a954bbe2ff824ca5db))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc42993ab1d19214e01c82731cfe214c3528e8890a717fc01c82731cfe1d143a181d50d363a443118eaf0bc509ce13980391d6d16fe3a2873f275509ce01c84a90e8a1cfc13984850b7e17fc3388eca8e6b12dc77445bf9a9e00e420a845c84e700e4254894b047a2eec20a87450e86075422e85ff1a8d07ee3508d5c8103019c18180e701e2460c6ce4039847a22545e18e311b423a147348ed70bd2185439a92f310f621e443e914d0d2e47843d580390102372c6aa81fb1c4a019c31993130e8a1d043478ecf098236b413995ec83f7018493981fb1ef6379c175852d0b7d0fde0c18a50810318540179263010253141fb84ed08d6160c4294e31912a3b5c76987151db92f0e44a8ed70e3a3b725decbc3177a1b345c84895912a353a6d0cda11d8d36de18991dc912b36dc6d08415047a1d047638e851d9e118c020889507b63b4c35b88a91bc207bc6e582b90da122562f5823d0e8a1d0473488952566389244ac061112909d63a2874104ea3aaa6f0c04b26d536e6341895a9b6f368476386991d964754af64da18bfe353c2718c510c7a1d043a2868f1d9e07543a18da10bc536a62d6846b26293686341873f0e822814515865b1d952dfe5e2868516fd353e11e82ca9a8f18f42f14c518e8a1cfc338423d98a2351c97b86250c524b2415c843126f608f46a7936d1dae3554449ce69112638926a3c23d1a8e575a6cdc5730ac2475486884b0895315cc2b084ab1ca612a26a7c5610ade251a628cc51047a351c7388ea498a3351c11e8d550a9f10f4750423d9a9e018c6a384310a9e314411e8db11b3617fc94d8da1086636a42608ec09b4336842608e909b6339048c94d9bab9a3aea11ec54f1a8e08f42ff860b2b9a3a9211ecd4718a250b4754854f1d36010421885730ac207b411e84af23265734752929b0d363ab2628cd471a9e153c1af836900c6019c14087410d2a314474d8da509763ab2628c35f06d20a043a0869518a236a46cbc4b71b6d31463a08695098212e4760454f9a9e018c0328d4706d20d5c07680f11bc2153c21a8de718a233744a1824e98a306cc6d0454f9a8e353c031806700ca03c400d8de71bc21d143a181d50a9e38a46cb85ff0bc6188c2608e308a9f37841af836905021d143a1856906ca15bc0ea81b31b62366c2ff85e30c4a188c18d854f1b7231446db4de19b4a06cc6f04d4f9a8e10c46a783e70b9a1754ae586411d8d3aee74484331d75353e1b485731ec6353c808c0ed01ce02927b1c041086202546a3874506d215cc3a183570ad20d7c2b083650ade075401380ff2682353c07680e72ba23794086818902aa49547b19183049e178ca4889432b963a847638e4d11023a146d68e250c46404401a809725a3073c96855d5812e073c12c92d09a9f10c402080951a8e15842b78d4f259221949bd537f9d423b1c21c95c4a683351c21885730ac250b407880eb095e464c6a7ce851d4210cc75b4d47886215cc2b093411a9e351c9b1937f285a03c407584af232657529bfc4311a9e351c0208069012a0fa41b4857303aa4dfc07680e7014a009cae8933d25b157461b4835703d207bc302824ea6ff10c49a08d4f1a8e4d8caea84312682353c6a3936325ee18b4ae495d0a6c722ac1b483571d12337497b91930c5a0324771937f1ca2093c4a19362a6ff03c47204e5d91564dfc66e4e418ae615843cb929d095d353eaf59341088a353c97b862d1d9e182c34c86a12bca1e5c7654d4fabc23a4434c86a11d1a47547204d47a682351c97b862d1aba10c44558d590d3e353c97b862d1aba337430588ab1ab20da41ab8e5d111257741275341abd6110c9a0843f1aaa07543a1874507d2178c3168eb71d9e03c4af6c6a11c994d06af5844308624d040348d54abd73b1c455c1d50bfe22aa040c05502f60202af4c6ab1c8955ee3a2874307d255eaaf3ccfb0d123172927c7450e824aca0e3c7450e7e493cae495e50d423b040e38ee8abcb1d1439f8e55038e3922ae4c6ab0d3e396201cc4350071356e3a2873f0d561a9c6a781c71ab5361e6db80e31b0d4dfe97b8e510c5a3b8c9bf8d7f048e57229bfd2f70c5a3b8c728836906ae029c1278e5d26c71a8c75d48938306224a455c7450e860fa49b147dd805610f49ce88ab10fa05bc3d587dd26fe01ac6d655e3abba3572aefc3ef2bbe1a647654eaf8e823aba736c6991cd947563a2873f23a957863a28741089d577e7508e851d9e18b497b55dd8e8a1cfc34c8d5b23ab08fc8ea408188860202aedc6970d0e34f2aecc43d059539c6763843d1aa9314617a853318a137be3788e711c720bbc6f755d79aaa3a8421b8e84abab3a1421f8eb698a3096c62851178c36445c0de81b7166d3bae7758e40aba71a8476755d19c921a8476055cf8e0a1512ae6d5cd087210fc73d55cd9d3610d473f55cb9d4210d474255c98d3a3b7a97bc7450e8607541f3860b0bc518261f487450e86075430485e30c1e18b497b8eeb8d423a42716c6a11dd1182630286091dd6185c3538e2c9dd71a9c9798eeaab8f1a8475655c59d96250c75b55c38d2e4a9c71884c11c3957067128e4d254e36b239ec6210e7a207c03d559987165662adfcf3f086a3ceaadec01508f53cce1138f32ab7746ec2bb55b9871206a26e4c7411b9150261c88593281114ae032803f0a5556deadb90a4a083) (ReplayFast.packedGroup 6 0xcae324864d050d0ca62e3927080fb019c9354031808201f4218843920f603b407880e71e7640847b383fb1ffe0ca482a83c30062551c0f481ed210a171c1148e7721d62da2194cf6726760a5a018c2211ece025c8108031052f06cc7e0403187860104033809502de14ac7cb93d1006202bc3d987af101e1fec1958329052e0ae4175825527290fee0208259254e1f840d987fd1f821a9c99d908520aa33141e193ac80fb18e420a807d08ba0b2a03ec0f1204203b40738f670982421c02e861500820b2c049808909ce01f47ff92a70fca06cc4168fc10d4e107c842852d28e6186469d816721d606a488b407d9d023a1431793310c0a1a9c842405580aa01f21fbcda30a3e06c211ec3810cba15fc3a741e1844a00cc24481e123a6257a0fdc7b1104a0fea0e3c6a9219101fe03f81c703ef3f140d98f6a838f10e49f0407f9f9206cc7b64059aa723a5a02bc49f0c02102c28d85170ea64a4c2d784e88073164cacc402b80563adc03f80392592015c372805880ff015c01c92c90dca4dea02bc03900ae182c6f085610ade149403f40578072015c03fd37b00b3138c9c440579cd200e402b83fd0892115422b835725920d941718127026637ec97b807f00b24a747638d550c661cfc3a081c702f63b4c7508e251af6379c2f487dc838f294c52e8a2d14b61c1c3828383149a295ca848d4080b300e402b84551d8e00e402b845725ee01fc319862b0892183c305823d03ee071c43c869700b238747568e071c890166726823d10f2016443e87ab0d2e570c0fd95a11b0d07ee2a68e2483ef07ec6a1407f8072015c22a86c080af00e4964835706ca0b8c09992f72a1e015c763807f234200e466e950f06d20d5c3058889049e03c411e83f700724bdc3158cdd2a1e0da41ab860b1112578c127407f9d8e39ac8d0862b1cd9015e01c92c906ae0d94171813319ba543c1b4860b1112093c97b823d1cd20d941af86250c520c4c3a0878f174229445bf832305322eb2015c057007200ac97b862b0c6207dc03f87972b9101fe39a8ea8805700ac03f80570c721b0401c402b80fe00ac01c860b0ac215bc1ed84a8889f113496c42738b6a1e3203fc4cb00724e2472080570d563932031c6f121a5015e015803900ae116476340578056015c265803925ee4b24027937b1b6201fc139844f0266025403188531129113e1ab83650dca0b8a03fc03926f6464c015860b0ade0f6c2df405780720fbc22693628057015c015803925ee01fc72e82739d4a391431186a31d5901fe02b802b2bd200e497b862d2b91015e01581f700721e5c75488ab2bbe3b7a015c1f7099600e497b8415005636c43cb87350c461192015c74500720f9c3a1860b005647ec97b86292b9209ca015c03925ee182c0158d431ab61a8c6ac86231ab900ae0fb80570d561a8c767803925ee183c11e87410c463b7c7148e531afe00ac227405780b207dc01c92f7047a1d0472a8e171ca635b401580571ca2572403f87a30d2e3d3434a40578c46015a227d2450c1107de22788230bd600e466e865506d20d5c0fb824f1296037c429494b8072337432a836906ae07dc127894b01be22524a5c03919ba19541b4835703ee093c4a58bc31d59252e01c8cdd089a252a5e1c1f70caa00e466e836906ae093c01c8bc3089a12ec06f8da4978700e45ddccdd129703248c948238072337432a836906ae07dc127844f25ee22ac311882301922e3244ac4b91b2d07de22784cb00724bdc6d881f708b222ac31188239a9612dc6ae41f78072132c7209389253a36c496483e706d215cc2b0856f03aa07dc23280e501120294aa246c1a3424b220fbc039099639049c492c90c160f9c3a2857306d615a42b081d50d8207da227c03925ee1a9422786a90d3639443118e58889f01e4265803925ee36c434d878f08ca18b4227478f8c463b3a2dfcde1253d07de8d080390c16013c2b0856f03ed12a66f08524889f1a9434d8ee284e712dc7714057896e396201cc039089e22ac1398e4500ae132c25486a90b7e3aa2139c44f007222ac02b84cb09521d143a082731d521a6c5e1444f80ae00e42278ea510461a94754444f8f1e113a411c057099612a42df478f9d8e1a9402b45eb8d4a356202bc5eb1d6e00e43c78ea500ae1c9c75940578072208c31e80390bfe015c3a287430e8207542f188951c8a1a743478eac912b17fc01c8e7b1b3636344a5848b1ae9208e11e91b11cca0d7c1b286250c523ac46db8e1c8f1f57ac2f5c5eb00723a822f5c5eb2bc23b3a2f5ceb70d32015e01c88951cf63aa472991d51aea391401a80571d4a571c3c78d4b2a8e08847298d75006a015c75285eb047a16fc23e8de3104a45343d8887b12be369488e939d1c391e3e7298d75006a015c75291d51c8a08f43a287410d423ab42df92b308fa38746f188230f1d015e8ea8e450c0a08f46288bbb1a96015c70e84e32581015e3a2874100ae1e3c3d186970a9a2f0e9048eac977708f41b4835f0e82116c6b0929b1d5a0a0c5bf48959156113e2278ec68c13015c9ad444f8e8a1d04227860923aa3b2a304ceeb047a075444a8bbb1c5a1814abd8608977717ac11e93811cb1225611e887b229a574c72a8e531ada00d46f1847d0b7d214e3a2836906be1d0434786950c5e0a02139c7450e7e181411f8678807300e413984a90e8a)) (q (ReplayFast.packedGroup 6 0x27461c08997a9fa31a24c1c77d22b525fe21a8f248f471e8c4bf865f13fd23e60dd88f892bf0a7c1c3940e929700ac125492d8a061ed248ac5db0baa17ac34748d38712308439394008ab30a642ac48238f0e509a40fc38907a117ae0fb8953043f069c10f85df837e0704469421f8f02069c1da8289004a006c0b285eb0e82176c01285df004222fc0cc838922c650041ea829f0676087ca5a45eb876a1c0c19a831506a21e042ed85d50e06469c19a83d324060c5a0d3c0310596024c40f85eb0382069a2f5c5eb0bb61754012801b067e0f6414e81950d2624520d3c81f00620b2c1f383e90126117c27185db0b9a56040d388231a0624b433887a321a9207e01882cb07ce0fa4049845f09c6132c3c087792b02252c496881f12bd208e2ed85cd0ef2208a4afc57d038216b43ce89d110d225b487989010906265a4a5c1c1139924b60e089e2924f0ed43c092ca922b469c0b6486d906e21b2486c417098520f641e85ac91e30ee419a870326be0f4a475c4d108d64f72472c02b2661237636f87871835230e3728d8891731e94411d4691045207e096881e916f51a433a48ab89a252da44ac6752201074e012801303a5214e702913118d1209610682911ac9208e33a9448903f0f9c1f694da901f0e5c0d847fd865a4c5a3fdc59f29451f866c5865b114620dc24847dd85560ee446147b386fa448424147358126065a2ccc5990a451c1e840848b1e8d1826267879c8a130ee47454481867a024cab743eba37216b20d3c1f7034e278c2d08922834f069c0fb89dd0062271c1f483e70b3e24340e288d309c616fa0d3c3eb03ee27743a387370af2176c2e683e7139a19c432d908521aa1e342f589d70b5a219c43490f323c63814486859b13a213b428488151f4612040d38f4a87d707dc26b89dc83ef07dc3c283eb0b7507de0fb83eb239d12a614c914083ef07dc1f5c03109ce0b2a0fbc5db0b9a0fac1f381f70b2212a20fbc1f714561a0c1f483e70f2e117c2dd85db0baa1a3c2e6867113fe13448618609124e024c47881c30f16278a304c65f288e25fa0fbc7970b76176c2ea868f0b9a07dc2ca87350c1219c4a2383e90f461f7434187b30e0e226a3eed0c3215612e47bf47b3940a20044c14707a1de52c43ee8a048c13176c2e687070a5f034433941f78bb617341f583e70fc207dc254c7070956032433941f787d20f9c3cb845f0bb6175434785cd0ce21fec32d81f70c1224b20fbc7e10b6a168c3d985bb0f2e0fa41f3845f01261fec2c4865b0bb6173433887371c0a226c877878b0e4207dc254846b09a2205429790968ff7507448a47e187d20f9c3cb845f0b76176c2e685910ce2024c3c587fb0fc227340e188dc8ff724543f0c65b0fbb134485a460989a218223ecc5a30a891ece1f483e70f2e139c22e47b18cb652223d7c6eb0e651e8e32d865d12e50fee1fd90288f2f00c4165478fa05a3f641158f348d830ce49034559876647ba0e9c559028502160e980848c3b089c39e43dda10e13047b341f791ca06f44eb40af917e23aa018c4310baa173432080af07ba0f9c0fb861d0062420a30ec3dd0026006c21883e703ee187407380ed015e173404a81ed03de240421a8f4911f206849f081851f4107de00980af003617341f383e907ba10c404a81ed03de240483a909b087e425447c80ed01ce3cfc0d08f9b030a07da35bcf61052f130481f40af886217542e683e9052e02bc320909a815f0fa414b8fe107ce41d401d801300360f742188095087e425407680f101ce3cfc8148f6b044a4e2c04b87d90f6202bc0d08f9b030a06cc7e2429787ba0f9c14b86b70c3a03c481d843520410a5e21885d50b9a1904009801b07ba10c404a83e907ce187407680e70d8210d4adf8fdd1ece00cc04b822527161f643d880af27a2061414b46c18baa006c1f390831fce3d247b9803b012e08949de873d0fb240343d887fd040a02bc12a8d568d6f10c42ea85cd0c8119161128f4a8c3b187483d84352165187621c843321050f7621885d50b9a0fa41f383dd0c8255622f9d021086e40a22acc6dd0ab10f761f483e707ba55743d78f168ab30f9c1f69484883355c48ce43dd87d256d43d983e91e223c742f985590c3a2824281878f08321d843608a170af622dc3cb84cb07ce0fa4aae8f171aa60f74adb904123921e043bc8f1f10ce21a44eb8a1b0d6e1bd440a90f306ee19143a7478f943e176c2ea87a28c3b17541f48f1d1e221ecc2ed83ed0f1e3c7c2a285a70d1e3c6c35b861d0be60f7434188b90cfe1bd23c7c3e707d255748208f168ab317341f383e92aba3c5c2ed83ed0ab214842ad85990ce23c643c790410a891ece1f38f0c8f5f1c84adb478f93ea196c50d45eb8b4e17aa360c3e707d2575c3c787970d8256da3d1c68f0d063c6a3cbc3e907ce1e5c7868f1108663c523cbc3e907ce1e5c21d844120e91e5e1f483e720f610dc84a478f87d20f9ca86473587ce0fa422e845f004a004c04980df11321c8495047078b222ac2360c3eb07da16bc2d8857683a7207c9b041d183a2074c3c9460f8b1a51e470246098d06430a2f5c3e907da3a9a2dfc09308bd15662cb92a08a5f13b429787631425153641b848c8a370e141eb44a987ce0fb4ad844578f86156222ac03d1b850fee82185331f590bfe7a18fe5044a40ca17dc2ff05f5) (q (ReplayFast.packedGroup 6 0x572c5b5407b8a560d5c2b4835f0ac21cfc3a08043139a0f44a37878c806f033c03e8edd0bee294403d852b1cd238946e580370faa1a5c30b82f10e2a3b5a30bce250c2e4aac02d80e51b5901ee528802b0e8a1cfc7348e251bce49cc3ef914d231e00dc6e592db1d0a00ec03d822123fa3b2c98090da8bef00ac701807d019e18ec31c85610e8215bc7348e250962185c39785431d4201842fb8e850086491c0c285251b96526401b8ecb0faa1a5c0fc869904aa1a54767463b80fa033c31d80690c721a0695c872e8c7701f42a7ce69096238947508de702f2202a067c07d1dba3b1c390863b019d12c62a78e68819f3b1c76e8935019e1c6c03e87210962195e1b2802b06ae0b84294c36506be0c4c7348e250a523b5a258c02b06ca0d5c17083690ae60d7c2b0873f0c5203ac73b89eb0c82094418a85fd0a5612c41628ecb0beb17d432e865b17ed17d6655865f17fd033e6aa8ec71dba01f40158e030e4223e406785fd0c8218a47348ed31dae0b0c44940cf80560d941ab872105c21d142b0873f0ade14842fa85f926aa19c433995d708fa08845de80cf1d2917d62b787210ac21484015836506ae0b847348ed3005a073439f8741058617d49b08bbd173a24e45cd8b950faa575c36595e11d963b3c32b8680926b3b1c03e8edd00560d5c1b289350e420b8249acedd00fa3b1c49a89531c9a0f0c734495386be0d5c1e88b8e926b1c8431dc02b1cd2380c2a7c2c31da50b1e0158e3d1bea0b0c72d42c580560b1c6fc8e0f058a36f2163cdd105860b1c6e043cf805624d46fa8d6d04563952130c6291ced02060158e110582375203ec07d12a63b1a03ec08100fa0b2c130854e80fb0204130807c84e707dca888af684c35784ae9407d810209cc03e8d5509961a9cae295ca80fb020403e82731dba1c8c38e8a2b1aaa18ec43c8697051a039cae0407d84e601f46aa91770a9e0b2a040c2611c9901f603e81891bae4cea03ec07d138e0b2a03ec01300fa019c0eb83690ae60d7c1b2856f00860204808930c84c33b741398a5112ae0f3c165826101e23552130c43d005a110c7508e852bc23b3c1308d4501d236b2130c73f0fbe463c8ed86990442098476543cf9dba09cc38e8953059615a42b78e2501e239c41e78ea0938f271cae54a518056380a4abc723145509ce76e895704e63932515c02b0bda17a4707463ba73a18ec3098e3892db35542228eb6887f10fc16542738ad2158439f874104e50f3e8a5896c84e70f3c1394a179ca2392421c8e44940b1c8c29249e99c52387421c8e2093c7089c76549cd8ac215bc96e49c78ad215bc958896d8a9210b24adca051d7924d6015895b126a38224adc227044a360a4a5c02b06d20d5c124926d1295255e4a98ec70d563ada4a9c7271db924d61148d668c3f00b430f493196f62d9c12d802b1c1a089c774492380260edc10982ab2226382c0ce91f32532009ca979324922b0d841a982de809f013c66e933f265d23e63128fd30c810f9e1f38df703722bda45fc013016e552a2efc013017e492a2eacf831dde05c477b45cd949e06e4516448980261814a604487801e4902242c48709123d0c2428f3a89131224245907a890f42d47a584872109014ea9d805316950fa632f8af687cf06ec0e08aec83ef06ec0df8a2e834f0cbc9a2401383ee004c0e08952806352f445940138baa004c0fb89530062069c4f4403180260ebc3b0803103ee175404983e907ce117c23185cd0996138c31c9465139a22c444389230bbe1ab2018c0130062271a44ad4b9100d203642588348f47084c14d82868bd7137c1f58c6a8bbf004c32d865f13c651a44b645db8b4a1dba2eac01303ee177c4a945cd80261a0c4f443ed8d064362009c1f712a6004c1f688f8802707dc4a988bf00260a7c2ed85cd018a451ca3495b90ce24cb46f0824c87db0fb400945bf8f0e512a1f6c29f0bb61734062914728d219c419f932c865b19c4126421f8f0e1cea00dc3b10035074e1d98299226d02be0628248804b1df48e040138026074c0fb80ae80431e1c413401b865a2032009c5db0b9a004c2d091471129004e2f5821f07da074c2df80250036004c01080e32b72050419d920701b9087e1c4943703ee254c10f85bf099624542ea801b040e0a143d143ed8b7e166c8a280ed01de451c1f383ed142e14849d3872522291e5e1d6921083a71e5c0e945eb853a16fc26585eb0f4724c44ab895b126a19746b441d38b7e28ac07880ef14a203a40fb895303a623e42ed85cd0ce624541f491470f463e0487184c12159074e19f913f03a6065a528c1f712a61ffc47c4a2b8f2e512a50fc3b50ee11e5e3c385bf0f2e138c04987a3274e16fc26581f712a618e410f8931143e2214879823d12ad287e6dc86ac943750f411e4a178b7e07dc27447078312152a2dfc3e907ce1e5c2df870703ee254c8a388be94270e2498d47078e0e1e5a504d0c3217e1a8481b470787ce0fa422e85db0b9a19d450487070f4642d2383ca0907ce0fa422f93b91fca176c2e686750f0e1c1a4b9c22b044a40da383c01307ce0084a2490c501a61c1c4b98f46941307dc26b895292e708ac4b94a0580563f941138e4892970da44a549ff819212aa297c52f0ce127d62c284ed022e31b24eec8432391275e2d086dd028206c23fec3850ff925fe787897f1e25) (ReplayFast.packedGroup 6 0x2f0c481831f1209206e0dc83a106ee245c1e2881d21e6362c40d877f0b4a2f0c2dc891090370ddc1e2881d21e6206c87787110f66499c45b4917851a076414a88f718ce24ba45bc929141e23fc6c58a008e23499c4d745b38b4652ca186c58f297d078e3c2859303c60e5ca2485bb035e128c3c294490bba173c45b41e383c60044011830d027616cc3888917036e237a48bc1190b2606dca5f89a311e51c460118011061a04ec2d981e30f0a164c00c88bb122e045c9f9891b02ca052c7c245b38f0a164c36e85250b661e144cd871093474de43418fa48e231e14388499ba6ba1b7424f85268e2317742e7936926ba0e5433a430d8b261e141868711066e4fb44cd801927e6175c8b485bb1346416a4cdc7850b264fcc4d947118b2652fc3c293f30e220cfc4cd89b3923606e44e9499b8f0a164c9f994bf0e220cfc2eb8023003205b48b485bb1336268e273899f882e0b2a4cdcfc502a226cc0dc8904861b0c344cd47118bae004400c80230bc205b438981910e22050a4cdcd491282264e0dc88f6861b0c743c285930bae004400c8023069e4da48a78143132216ec0c8819702da0c34398845b259d26160ae928283c7261418e87850b2600449f994bf0b7626bc4c9935d0dba56740f187329327164c39c85bb0996268c4cf84ed13260e5ca2481af0caa029c251899b0b063626235936e9327362400880190046240c0a1819102da4fb40dc89929b1f22cca324d898046363c4644985804626144648d891b1f4eec0db89029b131e142c9801100461b74282813b13c526463c29456930b217c3c285930bae006401185e127e652fc4d18985135e0cdc8b489910e2605b437881511f8e105c2738998930b268c3c285931b12453c32a885f09961cfc0ec80190046076c733836d1b1e26140b64d8f83b21cfc6c481db1cce0db43c28593229e195442f84cb1f7205444c88985876e0ee49f68985135e21dc4c94d898716264c1cb81b91205361e22685448f73169c3dc4d8589c216ea6c1c65d11d9032e1db8213050e06641c9836d05620acc24480b90196009a6bfc4d128a935ee31392a49af30a1c30b82809aeb230c8c98e429adb4fdc3754d678e6e16143da4d65891e15542864d63882e13226b0c41509d615126aec28f23cd356e286810f1add35663bf8bc29aaf168c6aac7850b6d354e01b84828c5718ac3b94d4f81ae3dfa6a5c2bf0ea1122610984889a8f084c3d1829b09130a0489284890491351620b85369a8716943c183b50ee5331632a91c698db1494918852098cb0fc42464c518b42512460d8b652a312ffe32a9100978b16942c987730c561dd25e1c59518c92efe27385ba9743496c8a5845c848b08dc122836c973b169434a42f385e60bbc7fe4b959f660bc47d44b9189a2227a045c0910116009a5bfc099008a004a5b5c3910dbe49625b2c3951c26527c8a78665063118ae315914f0c9205124a4c70312912bb61099137069e092a558c623259d29460378428945719243168318942f1c0c8d449e989da14da2dcc59109ca16e247dc38b11f5278e8d793ee939b05540ac88be938f01246d1841312db181c3af495b8c96027423d4013802643e24abc0131b4d1b6600986d892a7004c71149398026544a49ac0131b9924c60098de49127004c6fe488180264aea331c0130cc5202e0098d848fbf004c6c747d7802637223eac0131b7d1c2e0098df08d03004c723465780261f5a31dc0130e15185e00994c08bef004c6bc45e3802645aa2a7c01322d914a600994a48977004c6b144b180264b9a1b2c01324150d7e00991fa828b004c0a243198026178a013c013004d01568c385d108f500be017843700a90b1e2d387010edd0b161628f770972427a162c4b709763daa13ac3312339033e276858518d901f6021840c80af4c4c18a8200806f4d2c44d402d859600b40678037019e00b48bb86391d4239c49bf86990d4e3b3c13a8e4c806f45dcae5402d819e01f476e8037059625b47128e69005a355401583690ae60dac1ab85690ac20d942b784431c063b4c742860725b6015c44482df1b963b2c1288881058208ac5b2402d9aaa00ac1b283570d920b8421e8e031d4200b425893610a521f542a1869724e6379a040c49f27a501ee8988762806f033c03e8edd00560d5c1af8365006e01ec162894b010217dc5b5871505c22e44163829507a22eb2040c35f06ca01ec18885690ade020438a8319079f4f942a3431980560d941ab82e10086252c1af83110e8a1d0c39f874106321c4c2e3862b081e19cc2a784a1079e2d94ae982c68a9f0da41af82831cd20d94188802b0c7227a450b893105de153c6ec40818c721cbc2b785690a92010c4a5863900561d141ab873f06ca4b6c8fe82df139a4b647348081079e128450b895b13c64712040c74116ce2ddc5b88b650de20202162c07d1dba033c01b807b058a1c542fb95cb2bc2574c72645f78e822f141af836506222e842b4856f0a9237bc5df42c580fa0d7c1b28edd019e00dc03d831100560d5c2b0873f0ade0b8429082c517422ef47378e3505de37b2162c07d019e18e4ae580690d0101ee015835706ca14ac16f807b0bee0b145c895cb0a86195a2fbc02b06d20d5c39f874306ca14ac16f856f0ac201ec29186eb0c02092c2e380650ad20d7c3a083d10f1a16d40769187079e)))) (q (q (ReplayFast.packedGroup 6 0x25a446489c883b725641c789690f4a20044e441c591e60714a5888ad0bc2076c4ec45e191e607141d7828d2a8626244ac89690cba197c4ef8ca31391076e4c582c312aa0cf468889090706076a0e2c5e11b7e07122f0cdbf0382150e4ac88f326f20a342ee85d70b9e17844bd86830a86328ca2e89f68a8717742e786730f1a150c87148f393ca23cc6df8a2492b325646d64dbf858634444c948f393ca06f44794a2583822892134c0d7041a09a25b5c33d16d536f61ae856b0ee9253e4a081c1129d36b60ec81d5018a36b26dcc57f287a120a6dbc2a50f2536ce06a8dd29b6319748714dad872609426d3c8810b36153c87b430fa50a0c3a6d2c7870716198a6d0c78525f907960f2895286170c2c183836c9b3b1de433b4d9b8562533a6ccc03f0a56009c08385489b2b182c6f04d5f8cc248fa6a3c3972ad532362fd85f90ead2396007800b02d112c60cd852923e5032e1db829b191a084c14081fd1a8e357c25891f306da0e1c06587a303fe03cc02c85cd011a2394126832b093a1a3a472c8e5093a22a2258c3b705363234109828103fa351c6af852903360db41c3836f018202d406480a70196319c3d185cd02aa36545db8baf15ae11ac26887370b12196c9b7849309d620ec25887c31b2f043c0d14d9583722b6c57188eb8b12196c475874e8b9b17340db81bd15ad357e1db829b04260a0492787a29a8f0edc1a882b1056614a46a34c67876e084c14081fd0e7e0e54633852903364c42633c3950e7e0edc10991f32346351a5ffc5a70e021de41dd8772978b024c0ca497392e63cda405c331101528864808c66848b00ac12248f18f0223c24c2c2911441256e19b89848fbb0cc43ee470b86b61c2a4a4c06f1abd20a60159332893b1dfc4a44451893a256a135c5ff04d50bb63338828857f114495b426386f20afa111c22b044507ce13182ec839f073c0f946338c6648b25e0c37928c1202e1db880a85cf54dc1734b9587064bb2510c3811c311a061988680941f4bdc9c94135827204d2500c02b1b2927ee19e945093af0cd4876470b86d21c2a315c2b30d8d00963be862b0049274e3bc936885130ed43c08288937b15fcab4858115c6451c0e08bb6937713dc29148c39c86337446149b3874255224d7c2b102aa48923bdc77b1789053e1c3814e93570eec1b640af872602ba0a7c5dd0b9e07640ea814e91ef22e447b8940934f0a94a2f48f78382269a45cc787071622e447b81bb134f262c4a748b98bba173c45c49a38dbe448a0f1d57303c5266e47990fb11b1263627f93de93175024161497d81ae1a1c2688f7092df0cdc97849598bba173ca3480d10ce124ee8ef8c68926f08343439227104123b607885ba83b716340ed81d50f7a43cc3a68e050d92195417282e1021e0e340d180a7125223b46c5896e9253139438848c981920e3412848bb8cf6163c9fa480f854a44e212ec26304ba3fe217acf8b1e5e08ac7c742f38b42203a0f1c0110046275a0ebc1d711760ecc49782911265075e45d83b103c60d3c0ed81d506760b8416f82f51192075c179871507b10bd600c802302c63114095881a85e724a41798b951f550bce17a82f31fed24a680d82f31f65078e49788bb076a256445d83b3126623240f18936919322ec1d8893a83c7078c49488ba83c722ec1da895911760ecc464898d0b7e0ecc46381bf03c6262a464d46b0e7223224bbc6891197035c68748c991760ec41cd82c31192232ca25878712fa53dc4de48cb919653dc4bb48c9858626ac4d38787119125de4cd8976919726ec0df88ca9193512c0df88c8933706fc4624999854a1e5a4b0c20d23d124a6152873707364f6ca3548bb91760cfc49482c3129e06fc46048bb91760d5c1e8494591da25f432d896e925322ec1ab891f86760f4248dc4e70cf522ee0ec81db11760e2c1b6856317fe00a240dc81b11ed23b632e865f13f522ee45d89550cba24ba45dc029224e0e241c288f70586206e0dd894e8a87288432e8976838b550c6d9891e8387070c0e481c51211070e48f81c313b10b0e16188c103c60b0c45d85cf0bc223b437580110046050446a841111aa1e2c1df85d70b9e004400c8641012a1ca448885431035245e48b8f0702fe3bc248bc18302fa3e4a488c91102ee05f47c249119de205c477c45d59f0617540bc8ef8920b060c0bb8fb891db006445d878b29ae175c8b485bb0586173c00888d509ca0b2c04a840f2b6d237e207852291ab139c909414faabe053c12448bb917606f44a048bb8586233c482877f11e622ec1d182c303c623b446485dd0b9e004401185e103aa1654a2388c50ce6360c14a88d50dd6050446f86cd0f662f047d348d5aa0a132c26a84d10b6a235446c85671b31241616181e311da2414a2388c51a0a169447985bb09965412482c2c3117706e445d48b7ab6e0b2a388c59128a50b0e161871124262502388c01109ce173c272840f0bae00648c387110586206e4a089450f1656da388c2c312821e2c19f95a324250b0e16181e312a90b0e40d81b9116e0f0c2eb801911ee1654a2382c3135e1c444b088b10cba1a0ca828887099613543579239133218e48b4809308c90b0e0dc88b705862562481c6871a9d0b0e0dc88b711ee4de42ee85cf03c6511c339837703aa24bc93386830cba22b47f890f305861d2a45bc77f1292) (q (ReplayFast.packedGroup 6 0x244a358c3bb0d61319e4dc837708460f7c1f181b9121e244c6c5865b09b651e2628c3df07c6136c3074c1f9b16506444d4bf585260ddc2688687113d2dfe1bb85890cb652025b2c4d10ca12abe4a088510a6d2a264518837092928e627391ce91030a6c4404a2b8f122efa211cbbf0f0a108a512c9df24cd27de1f083e309a22796a5889df8d0650824ecc8d1139e1fac485444987ca0f8c6b389d888472efc21184490f1606f44f044498f16108c3bf81bd036e242c4f3859509ce511c2da896b0ace277c1f283e321e6359c40089cf0892272a4efc8ad296127664288968939b16542da49c98e6e0f7c1f283e30b122054418865b092926966b3883e93370f7c1f283e30b12264e40a883128fd25d62c489638cb61d7249ec59122e121d6049818e8893031c8e6442387be21d449e89631432168c4ba858f09e6266c21184491d023a1460f857713260f32224c4490cf5266e2d1858f09e60f7c1f08ea128da3a7483a857702b6055c1fe840117ea264e050809d13ed25d643a89631432168c506899312ea27845df83e507c61e0c4e6497592c621d450c85a31391258e49e887513ca25d44cd89d91a22258c4ef8a0692c7165439b83df07ca0f8c2c2885b10961434285810f0d9a43a44d28393247252fc4b184cb2a0a26c24ecc3e507c624642c28d670eba22b432d9267122624ac3bf8d849337266c46a890a9337165427392390b761e2c4ea497592ea139c4cd49758b1e289448e916f297e25d450e865d052a541487d84cb11fe2762512c5a31235279643a81b913c927de273809301e927964f284e70706163439b83e507c648e42c892131396525c6c549e591aa27524efc59509ce48e24ecd23b13e526e62c685891225266e2c7873707ca0f8c4cd81ad251e48ec48e8a1d0b1a26e24cdd23b13a9262e32d8e04927b21d447185a3177e1e2c46881b9133622f243ac93d11de1cdc1f283e107c6262c29b8151119a127447a89b911ea0f7c1f0858d0b12161445e88db11c2138443a83fd0d06159c83a90870aea55324c5c73707ca0f8c42887990f6a22bc2bc94bf296223d249ec3df07ca0f841f1898b127a276429b88510f6a1ce474f8e83145211248e749d9927a0f941f18151137e12744e6ca290e7226e61d788139026363a49ec3e507c20f8c39b885b0f3214dc0a381510126065419b893c93170f941f08579297e139c04985bb0b6a15944e6858d0b1216144dc85370f3222bca588989131526e60a38151032a0cdc3918907111e26e24e6c3e507c228a4a5888af0f3214dc0a38151032a0cdc4df49c9837224944cdc59509ce16d24c9c5790b0645c44fe498b942227c42d29170931324ac47f8a0292fb272c651890a92f706f442483df07ca250439b8a0d13c214340db810f27f624924b9d40510b525a61f283e1029614da4acc6c90071255606b83e107c620fc262894f899616ea2a8c38523fd144628885510a29110e1c886df1c6510de221908d086e42a2221c443087a41e24a2caf716ba20045a5494187c60f943da493980de442a499c5930ebd24c6ab88ea2925f555c4b94923823a177a24fc49f2a6d24261b99592804b0ed41c5859d00492396472933a91ef086405240b9804e04ec0a080b929bd23ce025834691cf0d6489448d987760a6c89b48cfa8d2328c194944891931dfc2ed48c78c72134493386831105231634190e2918323044628a3902322aba462c113022e2cfa460cb151512045464e44af8d8e13d42ae856d095e4e2245fc6010c96078a008c0111b4d22e60088da4912700446cc48818022319a258c011096100960088024903700445bf408b8022022a405c01113991f7e0088a2a8ef700445b246d980223142358c0110ef51a0600889228bbf00442ef4663802222fa009c011002518ee00886d88c67004449c45f7802224c22f1c0111125178600888808bbb004433145d7802218ca2e7c0111015153e00887de8a8700443404529802218ea25dc0110bed0f3600885e2863300442a742c3802214a2101c01109750516008814483c7004418c40278022009a0edc24503d907661dd83b90405075e2c885b50ace23fc06381d5a93624a20e2c0c70387138c07e414f8b2a48e2008c1c3002225040de8dbf1181004600881d711ee053a0e1c011129e206c0eb80c5002207640ea928103ad008e1de8934803f0e3c3d24011803e17742eb8011053a1a4c14f85cf125e24cc34388b90ce636c44aa401f8bba175c008829d0d260a7c2e783cd079222e43398955125e24cc32e86871d923ba489340118022250200cc65d003100460088dbf129d006626b857f21e900460de81c3038a1d042ee85d70022076400c8023003e264c0cc8595058604e41c7893511321e941dd80ef01c22364349897d118d0716a9388e683870a3447981c503860e8c0ed895903c623142f085431312197c6c18ca311b117864ac88c5051a262c1618d83071e1e944cd41e3838623cc93388b50f3e4de40e2868303b625641d1828d0bba173c00880230392150c4c582c30b2a19cca968139071e22641e287a501d6060c4a28f2683b7264c0e1c1c511e60a344678683296222b445890f3110e076c4ec84d70d62070c32a8dad12d2197432f89df13920e5c2d08d47018e078a0edc98b0586277c2f081db121117860ec81d5070638144108d8b0caa) (ReplayFast.packedGroup 6 0x218c418889b0dda051c0a888d111ae07044bc842313f1235e1ef83e312d6108c4e548d1803626dc4008964901b1d1c39b83df07ca0f8c4689523101a20541c488471136235c28684c5021e26740d480a71391235e0b789a126ee244a468c117119922f60c981170b3e23fc8a380c7221a44fc45e8a23119b282c26289a8917b2034435c1c113c120360e089cf098a2652288ca0b098a4c844d444c58e6e0f7c1f283e30b0a1b344b9444987be0f941f1857b16fd064e08b819311d222f4224857d0afe236c65188ee8893045c47483e107ca112437685350f3221ac28885ac88931314477844911ea1de44064449822e23a439c88cd0f0e112446848cd872e0f7c1f283e318364da4364897311c1203608b88e9101a0ed4417c1c111a12036a248655072e16841ef83e107c61dc433e8511098620fc41981af091a031c46d4511822e135c47444c5898a233439b83e507c214440a88536898b131447a811711d207044688389273114461f283e32551131608b88e907c20f8c34184d7107a130a224c4d71449064e0df8192888f137424744238cc212521a4c57f289a24920c9c193022e24845058423144e06f40a5896913b621442cd92e9021e45140538389076a045c09c89a92a421e944bc89f9088e288c3be8be31836453c1eb831d0d9219541468348888f1cdc6c744238e72166c08b81bd029625a443189db0f32451445780c713f216245118117289a499c4ed42f3901a12520d3c3970b42271c179804d0a3e104c3018d46832706f44b4844910a221240c9811707be06fc513892113b6288c403877d021e306c3648510832711240a58117155e06fc2c189211446328c4fc41178846064c4f281a7022e1314223892b0b2a4f1c9748389014e043c40987a51405204e1ef83e507c627ba223c1a7088e045a0c9c1930847235c08b89e5143a313450c91c30cfa069c26283e507c20f8c6b3883f0985064e4f28813105e064c0a588f48327045c4f28813105e05444e083b1028e13142c3842306664efc9f683511452064c18a482f898a161c08b83df07ca0f8429b886310a21cdc4248a2912b2142a409c4c50b0e045c28083df07ca0f846268d430dda14d44cd88510e6e21244bd88ef0a1a330c08c89ac888f470c4aa8d4288471e2c08b41a7822e1e2c4a741938e6e1bb44cd41179026045c4688447034e235c4ea899313ce1ce42628423138a0f7c1f283e107c616ec4be87b5155e2154417819292fb131440985830b0e16144e5890b1a162782223c813084613544e241a79026264c4f388d713aa1ce408b88d1098a0f941f1878513c216146b38c9d155e266c62888ad132a051c37689b518d6069c4c34193828e05444238447136a143403c83370325255633e86ed1385045e4098117121613142c3811507be0f94286884707c625544f08737102925564098117121613142c3811507be0f94286884710aa338c4f3485587ca0f8c39c8814822f131440983df07ca067c08b885510a2212428685830b0a25064be89e090ab235c409896913a9045e2ca84c51026043c08b8d6f13291316262881313ca279c18689ce898b2794262885513da24ac63388f50f1651346228a290e6e16344a08955053a263a633c8d7143a513451487370b1a052c43149ed8b4a4fda4e1c3e507c20f8c26189c30a69266e1f283e118cd21564f28a11189a283439b87830b4a484c26585b70b22266c4f844c593ca27b42628cc7142113163c581ad07120f841f18bc30b7623d4265896910aa1e6c26280d72802263a4f6c9e511ae331c50e49e593ca204c21189ed138927963c585bb099627926c7c58910c527961f083e313c92abe39c886293ef1e2439d49ef8b06123c406850c93db0f841f184d513c9264e4098ce313c21cdc21189c507be0f941f194bf0af216444e584db1325244e4f881ad11b5235e2d188d70b2a16dc3c585a311ae16542da84cb0b6e16cc40989cb288e25ac32f89130f0a2782489c3df07c61624a3c880091af168c2d988d71026108c1ef83e507c6244c4f689c51396279c26d8ce313c21cdc4c949ed8b4616cc4898289140624ac4f689b9145127b621189f713dd244e2d185b3122526e62c987890b6d244e46b84231225235e2bc88d70b6d244e341873907c20f8c4a0883f0986243e26a82ca91af204c46b87891216162c4e548d7937224942c589fc90c70f941f08aae880f0f3401384070a45204e431842311ae204c2ca94bf1b1e0b2c48781d7a86a075a409c8130efe244c2dd490f9b32280a409cd8f0b761e142118da5102636644874813874627b42c688129b4b06e449548d7837a235a489c4e5122527b66cc89ec8f931f2429b48d790c6236c27285910846235ca3a84d5144a23d26ccc4d51449363e43184cb09ca28945014d85805a15da512c3e107c628926c1c4270852171c005840e993b0f7c1f284830d9a47b2633c941271d2dfe9a4850c92eb0f941f1897490c70e844ef84d116fe218c5148d5918cd218e633839709a2108c1ef83e10f0a1414acd86d32892218c36486010caa41e43ef8c9d0bb60b1ca114c9d94220f7c1f283e30b061234406850a96ff0f7c1f18b7e98cf11f448949df87c20f8c26889df28c9314639c83e507c6501c6a048138e720f941f1881293ef196c628491398ce244c0dc892513ee338c49549138372))) (q (ReplayFast.packedGroup 6 0xf866b994c887bf19ac3af43498d0e0eac65041b1872603140d842f3a85624220e4c807124644fa0d3c779058e512431683970ef20b1c2ee86490db1033605d80cd004d064e2ef913e82370ff427195ad0955045e18f87b2804b47ac289400782564cf43ff85df02b6021c0c74003834e00940018007037e045c3fd857f0e720f941f181c1102a226c08d836f07260e243a7896b0cc2272a08dc57f07c60f9439c881510ce16b444d87fb03520314267823d12e1045e39c810f022e064c1a4811a832704b4417411b8382273a08bc10f0afe1ce41f283e3228e20541a488670a72244a003c007004a000c0d3811702361ce4403810f037e1124a2688e08237001c00181bf11dd045e001886b000e009400181a7022e328c39c83e507c6064c08d857d262a16b20c9c4cf0237072446d41178006069c08b89cb0afa0e5c1ef83e309ba20d42d689cf10d220cc662848c822f11f44a04007800e009400181a7023604b4087873907be0f941f18449141a273c8a3913f129e27c4053811682371ce41ef83e507c6201c4f092e92b7215e42cf80a713fa045e40a883110c1001e0e08003804a069c08b849511d2000c4ed8117000e288c1f089f910a2046c0c984231936282a0c9c117014e03140c988bc8237045c095812d1199001e3f582f28007045c0d38025092a23a439c800700060efc0d68a0b0396451c3e884470f6e043c08d8807098a288a24ac1170a16288c0de89db0a2225e439c811707be0f941f1914713f2214433088151062125405391452b72166c08784468a23045c0de89db0e720344a9080c529aa111a285c1170a16276c1d18ca313be27e2285c807021e1ce48a3944d088f045c1ef83e507c6282c2238b7e87ef045c4a842f3822e282c2d083df07ca0f8c6818979100e44fc651810f014e27e4223850d0cbe0bca1a4c3e507c616149a483df07ca161428641938cc225e2012c1a70326045c012834907ee142c2888a150512276a288c51113aa249c0df88e28a230a242bf873707ca0f8c40a8867113616b411e84dd12d603444e5450b94320a244f043f787ee045c0e08a2287ef045c0e083f712ea27e21fbc11707c206f447443e1822e23fc28843498326069c0128a2907c2280c08b8a270afe1cdc1ef83e507c60d244f3885910b620dc42583f7228a56e42cd810f0a1a28421fbc117144e15fc1ef83e3014e031424a866113010f860c98117144e069c0128a2908fa0f844c4914711ea07244f343e18b3e045c513857f07be0f9450883f70d9a26c41f088a11096356a1fbca11022e289c2bf83df07ca142c42588a107c3045c513823d01a22602012c0250ef2218c1a4c1170382289a012c3f7004a328c5014025822e00944268c1b28920e5c9b483e11b4644fa012c39726d20fdc08b87df069215ec2238a15004a276a1a4c39726d21f7c60d86c9022e0f7c1f2850b108e45542a682c7051219f41a489da8fbf27c450389cf004b169c012454d93aa451c4f943f7872e168408b83df07ca0f8c23e885510c6512460d93690caa1b241fb84470fbe0f8450a854d140d218e3c3877913cd215608b88550ef2289c50e84dd106a284427986dd111e072447a48358afa0f7c1f18835289e123a41ac3df07ca20d4425889490ab11f41cb85a1022e512460d93690caa1b241fb87df07c221360e08a148fbf11f4223811707be0f941f18a271422153628584dd0a9a21321f0c6d30c020f7c1f082c70fbe41d20d3c1a7075e21540d3434987c20f8c1a44855822e24841f083e30d0621cc458879b0693135c26141a78326247449588d10512242a0c9c1a71232242c1a4819310c624ac39c8855155e266c19f889b028e0544376890707620c541a883b1022e24846a4931b124a0a7c11e88fc90c7069c48c890b076a0d240c98863028e0544483833317c6249439b899b0dda0c541a88781277d218e0d3891912160d244318737124a1df476d4919834e234246bc7791db50d260d383491216234608b81c112410d260d38117124215ec1a48918917b0f7c1f18a892825204e41992a2834f22f40c98117034e06b43f5916f1936204c42889fd0afa288a428c1170afe16244fc4813814e045c1ef83e507c6204c51189f912f21cdc330881510621252409c0a707ca0f8c43587370382205441888d6901b05540ac85de888f045c4a78a0b0b0627e2211c11707be0f943ff81a913520e4c36689790a1647ac68641a7832622f41ef83e507c2108c4688813088e069c4fe880d2b72029c4aa853710a220cc4304955ab72051c0a889bf14260ccc075818c901b043c2248739124e28a20d3c8d1129e0f7c1f2913f100e069c08789230a1a20344234447902622f40c988d1129e108c0b783df07c62834489913f100e069c0538923101a20c4223480d87ca0f841f1884f102a203429b4813917a064c4688813129f15ec2be89f09027064c45e88d1084605bc409884710d60f7c1f28807021e14340e089d89027234421183e507c20f8c42788150a6e253c40981c11395253e89f886a9027204c403886a9027029c0878923101a069c2678813141920361ef83e110192346211811707be0f941f083e31446282c4fc913f100e069c2c18923021e1434423884f102a14dc406ce79036601bc6cf4423822e0f7c1f283e30e6e203488687ff120215e405388151336) (q (ReplayFast.packedGroup 6 0x44943388da58726084c06289ce8567084c05740b9876e06641c98213018a0a6c2a180af056606a4015804b01b61ebc05c4d9f826e04946cdc0d901b6009a159c3b703320e4c10980c505360acc3d14d9987e25232340c3310d01364e14e82131941363e1c495af241e177a14cc0c50531347606a87a088ff11fc1448d1c9afb210c3fb40198d0e00626b9c4dd1a161fbca644d71841a1a141488d5d81ae3fca68ec1bf14a634746ae81bf1505357668e81bf037628c46ae913f28d2029c52f865f0dcf52c4a0586e69abb34740df8a811aba53c452f4d5d837e347454081bb1462548453d83f58cb6137439c857d08d652c4456883321e60fd26adc29127d134760df84dd0afa035c41e89c89a1715f4a1d4d0983762912670c4d90b5933161ad8ca18712031405795152b7127161c3825d853e50da12dc9c504ba3d7c12d8f5c993b18bc6ff4c8baafe03ca633c65b0cbe29ba605c65b0cbe302a508c3591eb127268d68d7e938b40e480582591ee121fe3be887e8e0b0dcc1bb8c2c8413272410444258e0a1092472c19b2805046e2cb811a898b003c26248df83122392134c29104d1076e30281da85b71aa446f42cf85b60b3a474c77911d125ce1c689728aa30ec42a846fd86e22712224c6fd089112261c28488853346dc10983b3053247cc1c38a10926f0a4449b42238e6e088a0f9c73903e5278e2c789e28d030e34340447f89ae11fa496c4cf15450fd6a46892d23c50fce1fa83f30b89314610a821708f52dfe66088011805140e518898b150112368f1848d0a06359a23fc1c108fd2abe1b98d5c88ff11fc0df8aae80330a4400c4aafaa5629dc06b8aa30d0e20f46bf48e18706542223fc47f037e2aba23fc73f0ef2169c163861b0b4244fc4038c57270a11fc4704aaf954629dc2a68aac9513196c6204a2988f255da513d099218210d483f4a25aa66271491b4a238e3a152a50ec71d0a9128664b78e56942b010c209495da3262574125417382e63efa3aac365049119963aa866527bd284650082488b3313cc2cc4a0d82f63f22505c5f925dd281e2ad925094070d840868364933b49844ce46698b4e19a24fec2150149261e3a9898693f3010c01f8522933b2674349470d80ca01a4a3644f989f21c324f9c24f139e19c24f8d17727ca0c5a4f7c69d216d1d660af8d9a8e1b1c3431546c58c5a573a361c36d0d8a1b0c2a446fb8eb21bec39649eda6ce15124f3c5c7261527962e9864093c3488494d49dfa06a237c85f86a12185237e34e86a721811ebe0cd91888d774f6412645598dc2237a24bc57f0afa2ada1afc6bb0f5d0ade1d98387092e156415b9135115246641af42b78766084c8c18497002e0ada4edc46508be04442094425884a01942a549d992d211924eac55d12f250fc2a249cf849e181412449cb83fa058494146c58ade1b141b649c99ae218a46ff927e8413459438d86290412152a4e2c37d06f62ce24e1ccbd19760fc465c49c188ba010c23242e78816181c17349bf8ca618ea4acc6e912b126de279854500e649324dac5810af62cca4d8c5490a8a056c95a49ada6f609324d5c043257d11fe0cd847e9353010c026818e8ccf18dc33349a1809a050a1efc3950db60f7a4aac955017a009a4cec217049d266e3a08213135526568bb900693271bac397498f8cb6504a4c4c5c70825261e127824d00960d924c1c63f082501ae03591728c9f193c4c0c0a108f525fe2e4877312fb4d443ba497bab0645dc4ad497592ea30724bcc55d268525d6a3d8e1492e70d846be46678cda199c0f1495592aa009a4b8c7150e3a0b8a167c02b059d25ae1b280a492cb259454f831f152925a631e863f03c5259619183251915234696493470a411bee37d88d0886f10dc4bf4959880a569a4aac36525a525468bb93a1226d244e0ad8912929f33ac6728483191d250638c8c1a92570ce493786df004216fc11f9570924b13cc2cb88649243135c6dc491d804e38ac38e808a923313648e4491382ae009a2a6c3ab01ae1532485c157023a0642045c027011653e20d3c701034e152a483c249049a17e49eb480f8642203a409c8130dcd23f600b800b028105ce0b98f9491eb1a0c32848ef872a4da2474d49f0a51238e3bc949f0ef6384c2a786ff2b1d1be637c854e91c30e5c8a189d30281236e343922a91a319ac33281e2919b1a1c6bf42b7a26a0ada45ec5cb2589225628f8466912316142c48d1c90e70e4ca63486b867e46da431d22f11211e5689884828d830a6436045c58f2a171211dc23104760db2430c65b0cba30a242dc5852825215633e8d1a839f043401340038006073a004c0030011171600185c48f23000c3c8479580061e5237ac0030de91d462c286cd0ea121461c08d92909b4e348de91ca84c743cc39b826323c900661c08018908f0e24a204489876a1e04a7442b3a24a092424482b3048920d6410910f121120be1d182f28fbf0ed44c147d18f02512a3dbc6cd19c11d7e330880127c61b9a2eec3b311f5153634484cf283d0c1e3c593fe82d30c1c084807102d114e637686c90e5d144e14c85118676481a285c3770526227a262c5df29850ffe1ff8aa0892b024c8c343f7872a1cec20595370c0e1d62001c00303760fda224c2b31a11111e382872c88471c1437d81e287cb0a741c3943687c7024c1fe84e308cd) (ReplayFast.packedGroup 6 0x27149ff88eb0595140e2818a5291d71e2c1eb839b0b761a0c2658a5711d629e44bb8a9891d711ac6fd879b11621da451a8ded0b1614c2281c683075e31a445690f31bee140a441c685110523161be8383146510de41d82e7086e296242acc67118910de46a82cb14a61e2c21b867718ce2154a00836f14b6232e2c4947c90ab319c3b08695118910de3c588d50ec20e2c6ec8cdb289a208ca0486950caa0ca49679537084e1a0c26d8a27086e21545358a5f1196298a42ac4db1ab628c453993e714f510de9e380ed086d20ee1738a591076257c52e483b85ce296446a82cb10762ad455c8a67082e31342d28d43198e122433b8ab727ee508c51d8a8b027e197455981191f3920ee52e88d5059631348e185a51a86331c24486770cfa4fdca11813f0fde1cdc2c492130996319c41d8855131e25944758a6a931f2aec45592151bf525962c487372a022a3c475c4ed1b11215605681a114d6105c7ce483b947e28f46fd84ed08d626923f7ca4314de2afc54984d118ce4f9a3aec4d11ab62a0a1a2ce9910010b9e52c82e706891946235868316c9141e1bb88ea85cf511c328875d154628dc2c4865b07060b9ca3e8aac85cf1944a23875d146e0e0c551865b0b121cdc2d2877f093a4fbc552846b09a2473c27382cb07e25234418883b106e20543e188a309da523c55385070d9a1c049f981a3150e275417393d08ebb1944a23898f06ee511c6c5889b21de1d740dc926714891d76a2385a50efe4fbc32d8589037228f42358bf510aa1d7468984ed147d19463f78aa31556338c55683af0b26511c51b846b09a21a0c32880d50366035c53b88810f0a50249f988ef150e04fc0b38aa502323e223f7d4470fde25944c7c1b9147525966718593288e1e149f988ef0372291451f8a3d0e7211ac9338583290521560dc8a308fdf06e45214345868a294a358c685132d0d1652c83450b121d1c63386b114ca1fbc6fa8a368fdf29942ca8801113643bca5894bf15591ac61a28a590d621fbc2c4898f113643bc1bb81b9146228bc14a84d124ce227c42a8a448fdf0d142c4898f113643bc52c92670b2a1d1c63386b10fde52fc53847ef8b12263c451883706ee0a543f784cb09ce227c165867d12ca346c52e4965950616943bf948d27de375a3f7c59528ea2972358c6b10b121d1c63386850fde274453247ef86ee542a358c5890e8e319c5fa8a65155a0e046fe87ef146d0d1652c8e030d622a8c5338a79156e0a5439f81b9147606641cb913f100e029c087878528121414acd9449119e2a2c9dd86c90db61b4c32a8105068a1f5418f83b715311ac652c89650d622aac5378c67153b0a5487d46b194b2164c4b287391c062a745328a770cbe11ac268878528121ac49f98a87146e2a9c1bc858b015a115c9b78493154a13ac41d86dd0f86365c2924a9d8b26259439c81b9153a28bc1cb913f014e1e1428293f3229e29a453586550b0613b423584d126dd2a76a5489659c06259433b8acd1502319c3bf849d1a26059c54e8ac502a23f5a4b2c96519c62ab24b2c96519c629c24b2c1b912ca338c52249658cbe0a5439f8199072e44fc40380a7021e338c541878528121414acd88cf152a4eec36486db0da604141a287d5076e2592701ce0d1c06299c55b820d19c6357455c4e039c12380a706c29305222992704c3ad0d0a37de23584d11bed381e1068d5d8d123572701ce031bde29c2701cce3155629bc0dc8a431bfb1654a3a84cb1ab537ee23584cd121937e60b38fb488af4fc427684569bef035c3284df5815a37c645588371146381240cc7811ac11fbe05694c90fde20644554def89a2356a6c9c77d1b2537b653a86f114f928d651a86f1147d379e5388acd152a2914a808ac09bcb163c2924dcb858609326b7cdcb084d048e1c78d6f0246177c0d74de3853644926ecc7892849375e1f88a7a8d631e142c983970a0a1ac4552913f27e62ab42c180a7154e11ac268873926e137569c482509ba319ac4994dcda30e48f4a944dcb94a23722211c4230a95372631691770509370e233862708bd36de1be8db69b8306641c9899a983f1dfc6894b4d8e022322470c377183d171647094b0883b2d3432e8af08837106c20e85c49b6331ac62c4d93876a3b8411c4d618712500265cd1a70a1232743ee4bff870a509a50fc3b50e06509c19a935e9423105c65c492d8712208a010ca110041204e2be82fd89ae197c409423987120ed40cc87410efa5124403913f284a2f8c46792610472287c1b682fd29e523ee1c3944087a70e1c14f878107a51b9e1c4943687e70e2c411410182020fca340ce8f10cd0a6614c8d9284bb0e2412e45438a860dac340447f856e06fc52943f5a9a2300a15bc47f056e2ffc23f82b70b4e07040df857d07ea186c4968aab0e6e11ac6e787010cfa1a2c6d38a65047a226c8aa88151ac2130a1fac289056f07040df82b707ea186c5569469227e299432f80a70dcd0fd623f83b3056e0a7447d42b7838206fc15b861b155a2aac6d88aab2a420fd45524db1a9e2299215bc47f076606fc14e82b7103e0cec6c98db114b6455c6dfd4ad100136c65388a6f14c234761be8d09a95a362a15bc29d037616ac6848a43075e137432d82b729e209ca15bc029070e144ca1b8a33056e0df468e4dada8ee219a402c8191009369e1c980c50536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54dc6ea40a38aee1994051444998a215da132c15902aa0b0a128c1a718ce268c064866f22461cec39186db14b20944684824c84a3140c6338a59034e0e54064866f1bc61d8434a91230e761e1c39189a304a25374341906884a30a340d3946922461cec38a87870db61c8c1ca80c90cde378c4d18d0904a2112434182648893112462f4265875a31ac87e82649a134e440f7808d032d319e0d38269184a05aa632c5c71152371a219c433059521fe03881948a0721fc28181a7159633fc612c29f0b7d21fe28181a70e8e457c39d887f02d5306e14f931a8a07306c0cf83bf034e309439d87790a0530961df816a98370efc0d38c1b16be1de439d816a983751a40d345038a0633fa5b5d57f16d530366e4918696d7034c1e68e2e96cb03646064af785620484a3849c9837a3252266cb4b099a2d024d2c28f170d0d361928b98834f0e5c0d389a5034e0e5c4e481a7072e0cfc0d383970b7e0e5c5f181a707162bdc4118d4907362dcc5c393650e720a341068b9916ae035c1bc834c96af2e641528ba895ef0e5c5f18bda834f069c1cb802186760e2c93786df00412afe55f818302f23bf255fcf0902ee3ef20d3c397034e451c51aca3514b12a3e0db8b0a834f0e5ca6681a6946b06dc57041a796e629640db81a715c24d945478a59072e201c89f8c57016651343c3921b11fa529c51a80dd02923d5c54ec0d7170d2a3e1f98396946b314c6f78ccc834f29641cb8d93036e2c2c0d38b4a944f08341488ff301aa35a4513951a945f2a84039845e944f132c82f4a17866e49a21bfc337032908be1bf822e93ab0a44a7a4397872e2ed24e8cde9051527263c3926f06b22daa4d2c29d0b7d263e1df83e6929b024c27180f4928b254c3f782e2921310bc39748e989aa358a1cbc39711c70efc02c48cd81ae1a1c6e994d924550e5e0de8397077e1e940b5489589b6319242cd277063521568da8841908237ea402c3590ee70d841578d788cff0a6c1098a2083270cbc308416b979205ac0c9867f19fa09a4684837d07060e0464a8b371202305233fc16b032609a4402867f1bb61dcc87d480582d6064c5ec83772a162e1a3ebc65b28f9064e0c98bb48db302d41618913010e06521f4c6831275064e0b58269032651a4743419387d21dcc1d18b2f0326537436c4773852a2dca36cd42b12121b641e24193900e04740c98087227e1afe19b86be8df70a9418f945e87d306e41f446f581aa194236cc37117f91afe4068194888f0e5422343e987d22a7457b46578d0a0a4c8294493919a45e49bb416b82d62ed20f3c3950426092c89283bb0e82382c0f386570d1a1a2c3eb85630c750ee664d812d101a06420b5c26902d6124c1dc865b17b10996105826525790ee61dc86bf0536084c51085028d7f34e45fa8c8087730ee433fc2130536288402c43b9874210dc5ec83770b12524c0dc83b929ba240457043b9863a0ddc21b867f0e06362c45188871a060e4c10180c50ab606a41dc867d113e1abc26584db0c720b2c44a872e87730ee49d4467f97ea2c2a249c49317b5168682883c320e1124e5b983a104d205ac6ed83730b4219fc0dc8493103a2424a6e8bd90b12504c45188371156029c3ff8ae0892720cc8798d8b128a32d43ff910d08d61344053857909251ae604380268cff0dcc15c94dd121220748798d8b17b1168614a837304d205ac6ed86770e06434c0dc8bd90b12504c44d88a3106e221c2d046118556495a2d0c5890e6e2b844a6846b09a252344558815113e1acc8ac80a70d72184433f86f51936308c5e841a79bde2bda0b5c1a702d651a4281c1b916bd111e22386fa87c30cf4049910482d705ac1dd87790a0505aea34826902d60f84224c1b916150f861498daf0ef223bc0dc8b511652160c23584d10d0e035c4668f2d108a1e6c1a587cf10b206d46e984eb028e30945ab416b8ef20e5438191a702d6453c9828a168593035c46641a784d2069c5ed877908920eec02c81990b42201c8868397119e306c36c811d0d7d069e268846b034e320461f83730cbe0b245af858b015a0f8424942c98cbe44fc3f580a71a6653242c18d76834f06e4268846b05922bdc5f587eb07421a1c14980d7186223347968583108a1e6c1a587cf10b206d42768147034e30da164c3730cbe1de46f78b0b0b4244fc403910d0fd61dcc60d80a7021e311c63c8c5328661b242c182a50592201445546bf8d7e466241dc4db1c4d1fbe08f812f004d1dce467944924c2469a281c8e30ab634543b9868b11d111267f78703234e0cdc2b2855b0d1a1a2c22481e30db637ac3ab443785262e1a183cc15015a2cda173c1510cee3f5a134c307086e0b9c52c87ef107609a453394470a0509a641d8ab7296222c43fa88ad21e609a44108a7914761e2c6b047ef860e296421b82e70fde511c41d85038f164ffc28147ef8b4620ec633885507660a743c588d527ee146c9f98d6105961fbc462857928f9215641d86770ec21a543c5885492bf0e0c4cb48eb83663f2a3aec383070228ba183c43705ce29643ae944712be291455c883b159a23ac41f830712cb2a0c06b89c891d743cc4c5483b8b4626e23aec75d05122ae23aec5a310761d741d9829d0f164fdc144851b1ac2379a3aec2890eb920ee6ec8c4d0ebb1d74538443785ce296441d8437053e511c1c3878b11aa) (ReplayFast.packedGroup 6 0xe3476c43ad84324b4a018c2b70c2206ec0df8a2d075a23740df84890062186c8a384972975186e43390ef18d6219c8aa848912c900c68a38497157200c463545e38bc606a21d6c1bf0b56186c6ec8139075a125c0e08aa3154a13b40e08aab0e6e13746d443ad8b56376430d914328d207041d647638b96171c38944479572182453843ad95460eb45564415837e06ec51f42b7856e1d8c30881bf0376105452b890115bd10560df81bb082a00842238af500322d62223c339070a111c1ac9108888f1ffc19c912d01d655ba20aca6b147e451c6f78ab4856f1d8c308841508fa0adc19c828908fa0adc21181bb0a9a2b9220ac7630c2210540dd8289088e2b6c19c8422888f06ec19c9321124a111c14f8aa70596137c5728c6b1166277456e4447a64224940dd844715f6312c5794447a642111c0dd8a3c98ab37ac5b04a3d9ae2256600c8b608ecf03ec07c80870cc5108e99e812b0ffe02cc05f85df1226021c0c644158ec618440dd847f228e06fc62a8a3d09e60a245228c6b11661f3445887f507561a5406b8181153a1d9c0fb8147082a0bb44ac842298ab11fc8a38289037e06ec5228c4b98d622cc42184d723912f865758deb1649111e19c87870dbe111c0104b79811a1ae2553c73509c6024c0e180fb14e7206c0ca492b8bd60b2a431c20d0522218c11e48db837e2ad243bc2150f3b03e4a2180fc8ec71d8c308892b10ee1e740e088da8f3b070467386f519f21374480879d182521de0e088db0dbe2cbc8a18d47037e1bd4563865510ee2ad2495c7630382007c46dc1bb16691d8e3b1847f000e54e242bc7ef05c91d8e00f95388d6319741c086b08e93032412646f5837e2a9a308cb790a7329cc5f08385091206ec3088901138a0a7c5878aff225a0d644fd8b070a722c24340cd410de2054442b45398c2224040dd8be1070a0a7c896835913f62c1c19e8e1b06b6122458783af1256312c2bf8681160a3afc32d86f5059624641f8886710d2421487790f313ce1d8c3a492cf0a711bd699e848912022c3c14f833d01261cd409786d90dea03ca340c611120206ec5f08385053e44b41ac89fb160e122458780c903860b2c26f8dad2391070e04981c28c232f8424481bb189615fc3088ae7161e0e04a77461197c212244958c4b0afe0cf4990812b000e184439a82cb18aa236c2bf84df1bd616b43408bde91b731dc26e88da98ab37ac5f44c4b92562f84244833d190606ec58693211202001c3088c7518f6315426e8d411a1622ca495cbe1125600825f0c33d1bea37540e081bb18c62c044809321000e18445f08c5918ba0d146254df59bea07040dd8b0112024c845f0860918b137d60e081bb18c2450c5804ded961a51345834deb8afe08f426f943c9bcf1fbc0cb4dd5838206ec6308b2f160129ce6ea81bf14e537566f381bf1bd611fc53c8a7d0afa13740dd848914622a0c46e8a810f3a16b452f886704ba43bc6ea4deb837e06ec8a38a309bcf06fc0e08a769bb3007c88b4bef852a297a50dc29515cd236e5f78a1b1905060614888da82e705cc0c0817b1f1105d677f8f0b02ea3bd26ebc42f0e612dfe433886921de43cc6a08b7f19750eb653283ad1c1a1a1432f939a9bab350453a487789ba21da6d7c21525a5365e27b8127253d27a642789e890af215c88d4d77808a00fc079422386f20eac1114d63a86a1fec3d2811d06a23b346d74d4b8b4e373c380868d136e0042628c1510de20be254ec3ab288924de3858282880f165c203434d90162bdc33141cf811a062c0e7416b98a20d3414e816b228e0a7c0d38ae117b22dcc54e83ab126d31461a6829d170d272693085c722791f9e3f387f2869b0d345da489da4f64a6a41ac15526391f9e1be873721e6352a15ec3fd057a47321a6c7e702d60d340dc80d116390d3641a87e7034e32d41bb816b17fa19740dc8b1d113a32dc1a68a9111fe32c42c2947c913b1f9c0dc8b1d106a0c740b5889d077653741a68703152235dca75943502aa36ba44ec16b0fce069c65a8bfd03722c7432e83a106ee0a3462389c90ff62a440968cb10b0a1d3c44e89d4906b1f9c0b5883517fa03443f381b9163920d614687e70742069c65a837702d6197441a9493163a161465888ff13922a423f3c1a70fce2f624eac0d711b50af623a84ad23fa046a111c20d0cba1cdc15e82bb044627523f3cd9718a20dc43f38d6316e62f6c2c294ee8fcf01641d087e69ac7358c0b54c519b2e31426e4c68701ae099c0da81f12861365e6ad816a98a30e846288703054205ac6cb831d069a016452c80c70b3e06aca1a94eb023a36be01380d92431365e02c87e782d60a343d987e69ac70d3402c8d6317a135de19b831506a21e926adc0d100b1314614683a129ba1ecc0b580590fcf2f4447f8c5114b10af639b87e7057a356a6b1c8ff14b1356e8ec822c9a870de4a85426384c6207268ac00f001605b20b5c16b053e0a745b98bc91bde2e1a684d5891e29319e026840e869b0d345da416b82d631460de8bb4951f01cc0b249a3a51637cc375473b801a3b0a337c5c7084d0e5e0478089004d094684f8f77097242da0d3c1a704a2087c1cb45dd80ae0c4221bc437176909460d38397053e17740d3839728d20a7c128937302de1f7ca818a8f036e2ca45a586850292035c6bf917d2a391996005813a8a07)) (q (ReplayFast.packedGroup 6 0x2c522ced541003200842ce85a903760cfc58b8b210d6237ac3088b150d730a7404986f3038516a60dd8b1e8b3b008426cc1bb09b114e63818781234e512c50f93bf02b20d44899831289330cfc39a80932a3e0654081816c831b006419f8be3071600843c393971842208c2d581bb09b212640c684d70a7112665938b4f16922f04582418d8b7e03c46a4835d067e2f8c3c3838b0e7e22e42ce91bf0ba61d6c24c85a90d7a15dc9c1818c8a730de47f2906305761456568879715c913665908b1916361a04588408b89ba36e200cc5150382022c60b8019181e15f40108bf309ba50f49bb408b8a2a070400c8c0f0afa54e43f5880718ae44fc608810f023a029c059892309b2021c16586bf08d6022c6088c13297614e427688671832235c40a45158d7214540e08609176d1ae6a9c913f014e204c28a449592b6560c50b8067143207fc24a4515803207045d7408b8a2a022a26cc57d09b20fc495188331092359228ac807023a315c715891d128114360968c1d24fa01240598975122621d2269c39d2b21118632e8d2c87730cdc1dc413589a636e200cd539286a1fec08e80c70f4a0d4c47f81c1003230446518c1700422fcc24188a510861de435c8d9b09ae20ea00cc7a92a72328c47f81c10eca1fec08e810f286a031c2cf884f104e143436580190d9a120c450884b107614541f795a9095611dc23a80270ce6021c03785f908c204d241dd53911fe070441d46cb8996138c1658db90d95213e3d481c12a721e941a987fb023a50d465180c711fe253435c82cb09961b2c413883b9b7214362868c5a904f1d9436f8c608f530704a9c87a506a61fec08e94351946031c47f8d9b129a1ae416584cb0d962edc6dc8bb08033006430847798996472235cd2d30d7203d23b7c3af0756318a3b3c1950ebf040c0a1470b82aa2bda37ac28703fe1c2a379c80b032917ae0ce85ea8dbf0eac14894bb1afa27521a4c29106911b46a328b208d97008464b8deb17e5181619b94eb076e20d401345eb8b2e15dc23b84068b0304b42cd888f0a461b84abc4537981e196c60b450f8f2e31c2237cc2f08de31da286c0191821133e1bc8d7289231e3490b446f803234b2221c2931435008601b85810af615f4010846f003e00842d59117057200c41c2844288df06fc51d8139156500860e088c3006e15e48869541004226d2061c0c309c6023c07a43f587ea3062236cd152afe46040694091825e02440cb44438676308217ec2191ba904d626982ca820331747ad4037837606fc0e08443006e04045328a371556007c3048aa2820300dc0e08135003e04e417e8101182233944008481114a0b2c4218ce082030bf409a810109020d0e6f582ca82030bf409a87ff014e00dc00f81c10572259c6078193000e300c609815109da1cdc26e865b0b5a342c9b7886710d22294237846d0f8a213c4198d8b23c6374c88d8537107612441a186cb0da21bcc02e810085fb04d43ff80a7006e007c22181c1182e0bf46754135838206ec01b8443167216ac1f3823d297a229201bc489088607040df8037026a007c2678a651546182455544cf826a04e401b801f088607042868193000e133c6088ce519e632f41a28cee899f04d422180370a1a001c0c987ff014e007c0e0850f0a7217ac5bf86810b5a133c65d45eb8ebe339a29ccc030d02304a287ccc10d0233e2286c01f0382340460c860919d9137e10c876701b6198c9cf8026826b07040dd80370b560f9c2218b39070253bc59d403785720e1419d850d088600dc19d8139057204ac99095b929961cd429c82cb026a17ac05384df1a6a218c61a44df814e19dc28788631a5a0a4426f865f07e241f2287ca89185e2464436883a806f0e1415c833b006e14366108030806f110c0dd82b92996230c29c803715e62d543588b52806f0ae4a658539056e110c0dd8037270e0a343028e07270e0a341c282ab0572532c15b84ed0a720eac19d844303762be46358685115a22cc9e0884910862bc42d684cb09be0b2c39a8093021e0654286850f10160fbc3648f590959181615c94cb0a72256457d40378376181436f8df5006e2cb236fc1bb0d022d8462a82cb047a218c304889b014e2d3c3e28db31299181657d868115d5110e30291430c0a1bd41c881c1037616ac88b86df22ce274c3bc91750886209c19e855b16661ea4a9d8b23166a13740a885ad10ce213c88d86ed0e564a343b748cd8522233237ac2b917c61df419c9425006118160e081bf004237dc00f8b2f02722ab423f8aa50c0a1bd43408a969bef0084a9c43a9875219426fac23d165537664308c3895132a2461744bd897a14da6a3c04928f5266e94282070c5211923b9c7410776382c1c6829b01921dcc8f9899a8ee70e34109829b0192086430d824f139e1dcc0134a9f875e0e9c54f46058dbe351c1c882ab06620b84302833105561b7c1c88dde8433086406c8477016e02926eac4e3072e03ec07e80db0cc536a627191cc8ee7036c3b94d719da20252641ce77050931ee873868e98bb00ac1704c4b8cb622aa413c779104d2bd68c292a4956b10ec84d41759e3e3be42998f1082e705cc0ba4a3daaa6377a4eecfc90a66425246ed22911ba0a124b2ce6312ca1a7435090c892cb433c35390ca894703ec25180f291bb0a0489a88a90c5a1c2a30dc29b0426) (q (ReplayFast.packedGroup 6 0xfcc35ec019037e070452746b98322065404383cc803306ec00c4645819219121afc35f13ca1baa2acc56d0abe1564aba46458126138c1fe811b1b5212b46e186d5117d16b606481c28b571dac4d8457f81e6093404681ee8afb36c4676448d99ca32f4677846b1ad50b1e38089b1058d075e73e80f28033123400c81d70a9b0a7c480833f103e0d6c2a641d78afe075c2be866b0c8a0064246829f0fa215f47048b608afb0064246829f0fa215f40eb86b90c8a2c3428a8b0e8aff0064246864503ae0cfc14f87d10b562b8c2bf837d15ca1a144cb8655265a032456d425f8d0a0a9499b8c5104be343a2d5c019091a0a7c19f87d103ae1ae43228b0d161e2c142bf837d01924cb426bc65528f9075e0eb8019091a1ae414f87d10c22382457241d78d72184400c8645091a0ae414f87d103ae2cb45938b2b019215fc0e1892a83af1ae400c8645091a0ae41c3829f067e1f441e885ab06b203240e1861115c615fc56981d713f6054416584d7125616b45aa8867082e27a235cc01910d61232322c019184a12322d5c611162e2c9c5a7897703ad12362d5864503820064a3480c5120219fc8b78d030af20e4c0d4848d021e156c2ae86b90d7a13742bc883d05911af626e8c611b72316a35cc94f19d63164672889b019e1f148778ce718d633b43808549028e2a72246cc8f192e3244308865b09ba11ac164883f106643cc246466ba6ee226c8aa82c88c8b070456b461b86ee52520f3c74105360eec26c8e0b03ce366c32a866b100a00a4888460991d20b2a2f5c7410b4e13cc3dc815702b6101e2f584068b5716ac6ad80188b53160c44a4503a71a140a2ced587146915ee2c29486817319fc05c454d853e3282269c37109a5143647f850c8a7311fc46d423b805608ea287c3a10edd064e480819289b3030430d44978712308215cc38718350ade14d8da485670a6c1594239892e09a2111c611188d00c615c803083af0ae415b40bd817a36ba045c4e503ad00860a38238803306ec0108019011606b456740c388be35ec23340218376006419f808b289a030c0d6802101261cd40ca81210a1e19dc29c84d90fa21e04146829d0cba41c4569822315a114e60458019289a06b4571450f89c60ff415e845f00e6198a061c1bb01860b2c00c808b035a37ac57144d98186006404581ad00422b4c1bc8ae5137a53bc571449981ce39f21cdc19500e246921a1d55b0595030e00c944d0117030c045802117f200641cd8c3306fa0d0c8a38c2707120cfc4938c21186a542c5f3439b8186022c0dd839b15e5022e06183430116126400c833f071230841cd914709b215ec287851586fa1f5a287c54d17d913666168d5317c9022e0618343073600648a38499124e31040458c2e8737006419f83891842451c4938787289235242df865507360a345bb8b6316da1a149cd4499804200644938c0107120cfc8a38c2117ee1534308446f86a64ff21a1c0c303762b3a15dc37929dd08f611e952504523cca11ecfe90c8a40f20c6ca73032d030e00c80c30512030c00c818d0576451c1a1802112de11bc24c823d0c12226c5e6934b170112661bc8bab17ba26645c4446f973618245c942bb831a0aec0dd8adb0c122b8a15dc0c3092a0aec00c833f031a11bc1d7849903762b74571876515a912660c68019053a2a9c0dd8ae31bd62b62237c2bb00320634237829d03762d845878b55165a0eac3b2446f80320cfc0c68aa70376315416542bb831a008415d85a90376182458b42bb80320634aa080210b520aec30886b103762c8215dc33f053a2a9c35e418d8032030c144801901860634403913f1246021c0ad8239867e06520c6c18d06f200641c58021067e1e1c610939720da3fac15d81bb0a29063601081bb15a5030e00c8239124e030c26e86090cbe00640c6823906862e246b48bdc86870e2419f8c2084730064061818d08fa19dc11c865f0f02435211cc1bb0afa137430485ad1b5a2d820c6c0c3031a44fc0538812831b00640618021031a08e40dd8ade847300641c58747067e35244118be318420e6c2be84dd0b5a21a43de8239037637b43df8b5484734fc456a868115c906361c5833f10462f8c26c40c38032030c8a3818d2a4608e46928389228e249c19f8d2718421ac463842398042006411c91472a460e241a18d21124e0cfc6918c210d6231ba1a1c019124e00648a3834314260a7449086df18e90d0e00c8389228e0cfc6108343189e33443588cce86871a042374239a28e548c6558389228e249c19f8cad18421ac4308418d8186063401080190472451c1c4892d09320d0c6918cc9067e2f046108c6e89330de41c491471996349c19f82a51842143a1a1c019004208e48a38bcd0d022e8a0c6c021003208e41c49147104632146528ca70d0232b209ac685144d030e0c6801900420cfc2ce8499076214e4aa086f303760cfc0618b4716aa1ac41a186b9160d030e19f848311361f1409a87350126043c0ca80cf028e05545a48b5b2a3a050c06a80c2826b04d416544998032008424c86cb0f02512c14e86f303762f841d387651bd62cfa3b2c2a50e6e0de4241889b1022083456846f383762b8a365c34303762d645958b610d022d4a2cec019067e00842ce83b50f02512c1ea83510d961c0c8d38a1f0626056489946cb893216a435ec1bb1bd6) (ReplayFast.packedGroup 6 0x2f62421c019166d210600c8b5e907b00645a0483b80322d2a418c0191639209e00c8b50904700645ed481980322f42409c0191791204600c8c72900b006458547e78032317a3efc0191a2d1f5e00c8cfe8f9f006469547bf803234e23dcc01919011ede00c8c3e8f67006468c44a18b1e24a41e684a08f5300640db82688f0f4a94232477da19a422c21a90a48ef706f45db476984264ec48924417882e135484c4535a786109c4f3862d0c4e3f3c7e886991f9907de3b488af11621e643cd81f70a691de637d81d68e1f1c3c71b476f8b4624f23b2c5f923351d166738cf91a3a324a3a1c7430e8a078a37cc77f0df21cc2261c59309851cc61dd93a28df31be468d46fb869e4caa379c4ed1a891b46235886f1afd1ab600c86772812069a2d6c7830b75046e00c83f7192a2cdc62f811b0b5a006460a820d0756069c67e858d01ae0a4432e87e7030116b600c8c5f19ee05ac06b86ad197e374c3e5879b0d0e0b244748ce90b5a337a356c01918be035c1d581a719fa05ac64a8703066e1a1c2498ce90192070c66f88e9108a1f3c3fc84371b9119b626d889e823700641fb8c5f19ee2cdc0d38cfd0b1a32541bd8cff0d0a31aca8586b1115a22c46748c1521e61e6c064910709061b24678811b19be035c474458180322b821fbc2f311c50a3e14794f485e706e40dd877f297e163c2dd84e70aa61644179858116910bce0dd8ce3297e16442c7877f0b76139c2bc849d0aa62b7456f846b09da258c5958b4302a20fc420b8fc520ea345420641bb87be0bcc2c987850b7616dc26584e509ce15941fb8553037219b45ad8b45169e2d5420b865f0b063a7c0dd466d8cda52a45a4466da95216062c08b3c87d7422ca9b90d485e70f7c0dc8ae50cda13945719267115a43cc1d182f3063a1a0c14a83730cba541449d874b09aa18e436482cb0e5e024c1f581948cdb52a456d4553a78610a496c951f031d137e076932887bf06e41ef448d8b1a51f2012c58d023213b401243f78dba4f549ae43df95be137c2c987850b76132c27284e70cda0f7c57d8b4f168a0e54477914f07ee2d5432a858307e23a0c0dd43df8f0a16ec27384e50df60f7c5788aef0aa6499a1efc7850b76139c27284cb0b260e5426183df229e174432a92670d0622c43cd88870d5a18e42468b271bf62c92336cb21162e2c54a5885538d06210226fc6f30aa62b8c3368ae50df62b3c27285910b6a159c06486d5053624a426f81c3001e52643858ad48cdb1a5457284e50b7616442da856507421bec3368ae708862bac34280d718d60cdc45688b1116643cc3fa879b0f9a120c4748dc915e60b2c38a91968cdb0324176892915aa19541b894b10d0622b4879874b0d9219b432a833709761cbc31c893b05262b422a9c3a115d22c8458f86d101920ddc34188ad116224a4879879b0caa504c3a585530b0a1b2458c811b162a135448646f395c62b6c6c8889b21de499c57246df80de4bea36ac59113fd1b2e6cd80fa819b00645fe8c3d090630c205dc12d1c2a326c60e8d47286a063c97180bb1225018e2cf80cd004e018c0d746bd80322ff461e87b318611a066848681216611048414681888a5582335c01917691846683932c804b1b340124581882e42922aac9c3142241d2250d29f0a4e159425085b48a730e743db4515aab62eb226ec07f0595133e00c8ba917b60d145e444c38f0a1dea259ce990e9912a600c8ba888ef197432d8c0e88eb4ebca4e41c1819212a20dfc3931bc500c68ae847528c649e200cc1c10031004638085a703321d04279915d0a8a11d423b89b700220c64316953f0965006601881bf0032293a031c35325a500c6018914700c50af627182bc891b0cdc25d873088ff48cc9e681aa888f1e9488b442f874e233220acd150ebd0fae217846485cf4b64214829980de03ca12fc0d7091908e60aa92e483ef155426141bb88d6308c4188d98806f160464d4031803211fc0df8a57006e1af4018881900c70064ac3403183761af401b83b503ee006423f81bf0062018c5458a931466196c1c48781284e545c0b382e71509018e0df801914a61af400c81f7006e018c1c483b508fe06fc3c094272a2e458c0b3867714b6137432d90c51fae03a40d98f8080c706ec0df8a31148619ac51d4037803211fc0df8a5703ee1af40df8019006e0e2411c829d1ac2125ca1b871d06760a6433b825f152a2a142fa806284bf1af418e81bf0032455c0df89a7149908e600c81bf03ee08e4018825f15162a541f5861084bf00640df81f704721af420a8a7915722adc1be86b104be299c4e28a98882b07dc0df8019082a133c2238acc899f00640df81f7075e133c1be950b037e2922267ca810f7e29ba20ac03703ee1af40df8019138a548406286df2b72043c20a8acd019e2b0220ac1bf04720fae63584dd07d500de0dd8019037e07dc11c86bd1486291451d84150a2a28cc2898036882b00c451888c52a1507de35e84150efa364c00c81bf037650943ef8a3b14620a7c6f781f6882b1af4a6686bd003206fc36584150f0e513429c84cf15722a643408ab2899f1b7c54f80310daa44fca2480a70caa1bcc54a84cf14e11bce3df8a468dbf2a0c53a868114f51b560dd81f7148a1efc5184539803251a4ac34415803206fc3658a9f08fe29f429c8415158e51a43df8a6a8d97)))) (q (q (ReplayFast.packedGroup 6 0x8ec5d742ed80fe06c4099816b032a051c2c7812d05360a7c14694bf05da132c27280ef01d211a4a508bb717721a0c1808a9d1886316437e889e88d3088414d81b1026604b40b5858f028e52fc098828d07be355c48989fd08d2137432286850975191632286e183722c32322c1b90f622c1226ec4dd0aab06e458744dd8a161a1c26e450b83722d8226ec50b03722d3a25dc0d728722a72176c1b1026605ac2c7829b297e1a5403f8195028e04b414f828d247616d42dd83f70aca1e145db824104ca03d406a84dd0c8a1c4456e82ed0caa336496d84bb0e5e18e41f087c70f9643cc4438e050d5e143e3418b3a89bb0c041f0c50f03690c063e387cd21e622cc2be937713162c4a120c29b053e4a5407a80c9048106c603f81970362163c19e816a836306c403f83e101de065c180891b0b76159450243e1836201fc14d83e109ce065c0c7923b01ea0cdc94a43e183620c061f0816a8187030c07a41b189ba06c4007800b060201fc0cb818f066e05b4acb872329ad11261b3844889bb163c18041b183620c060b5807f2a9d06c603f81970362159429285230c0e103c2728300836352cc9be807f2a9e01fc0c7810b0cf603bc074856d13fa009c0ac84f30b6e52cc0d8829b053e0fdc3bf824195e208ee5dc8e0916f908d65dc86f1173d047ea5081a680ff2b4c03f878511d901fe56c8ad301ca03ac0788093011a021c2dd8af313fa2de403f83cd0b1e13dc29285230e461b840c8840f15c224a203fc0eb01ca03c45698af313fa2de456c8093005a023414d829f00fe062c081811f293208d41208add0f5e257c1de89f109b9047e56980e501d603c457989fd16f201fc08f810f0126080c046829b053e24a4206823b12de0fdc5db8485019f339467380cf191d08ee04980eb15a603940788af313fa2de403f8103020e047c56c8203044208ec2aa83de89a722b445a90f30f3e364426981b9162d134e26981b915a908ee07580e501e22b4c57989fd16f201fc081829b053e2b64046809312521034083811f04062ee411d85558b460f3c2a4423b9252154c5788bad0d061d1442a855480ff03ac07280f115a62bcc4fe8b7903362b64101829b053e2b9c03f819102aa04241de823b1b02039456980f101260a7c14d820301d62b64573892900fe06440468af313fa244c5bc815507ee2bbc5db4af38abe4b82577caf115de0b2a578cced18b2339c4bb8cba95df1a5432d84d521862bae5dc868516f901fe2dd8093067a1c74393818915d20fdc96c807e95d325e491c4ae795a603c42dd8ad901ca03ac0498203011a021c14f949915ba279c4af918715c20644511807f067a0fda03fc07f17592b861208235012600b407280eb05360a7c573855f0ac62b82573c241046a024c0168ad301ca03ac078829b053e16d42b3856b15c327f45bc81550212527256ec591255a52ca56ccad301e2473a476c8ed15a70a7c566c20300b1008e0aa802293e7085405a80a508f227ca4b5c087011a03b4073896b16f11bce276846b25521bca4bec5a506b6084c10b897d27452b2e21394230c5a2322564cd11003e09a2563c78526d12b0e27984fb02812b061618a0a956f2adc4368abd852628620fbc6f103ed2ae650982911435247e1c2891e8caf414c55b8a190f6e195c4364ab785220a543f34ab3a9a226d2556c29110952aae5228695086e414a554c0a516f117ce2f98f02887b3c0c814843d20752a9e809826895472fd45e649adaa6e26b217ac29105e923d63bf93ee8b6716cc13443a3874623d254fc33d1bcd2a6e0d388749533037c0c6487f9cee21fc10348ef8b0a209a428c8db10a223ba4d7c781104509c60cd89af04e220d254bc29d109d180630082e0952b12240b54a91948a265a545c585132d2a262e39194950b197432d8be494ff45ec63d4a7d9512118632f846094f73d940d98fb08753208c40983a9095129e67c7817d1e09088e50889e5101e088a53ac80f1031133e43384cf109529ce8db8695148a4182538c3bb0426034406283930ed2371a536c3f7068124d63358295109507961c6836d126a0794060883c94cf249c52cc1b913d1257e4f392ce85b70b6c4ef86a30d564372196c1ef065920f61a88e92839f06240e747b38fbe20f44af87b294af42cc84d84332105294e1bb9492949b0abc19e8ee69493021c1024a4788b2010c20844cd8b4a16f42da401980321332522c01926c9290600c8b56886f006421b49a5803226920b5c01902d5069e00c81a684d30064134430780320c1a51dc01919a528d600c94dc946700649fc4a278032376a50fc0191c9d286e00c8a6c943300645f54a13803229fa508c01918fd27fe00c8d2893d300645ae49e58032314a4eac0191651274e00c8c88937b006466649b5803232fa4ccc01919ad25d600c8d1e92cf006455e4963803233c24adc01918f1256600c8d3092830064699493d803230da496c01919ed24ae00c8aa8924f006467e4921803233a248ec01917f9246600c8ca8921b006454848ef803232c2474c0191929236e00c8cb491af006465b41cb8032072a466c0191585231600c8a9a917f006456548b980322902452c0191591225600c8c0890eb006461e486f803230aa436c019182921ae00c8c3090d3006452c486780322f4a431c0191731213e00c8b86909700645b948498032) (q (ReplayFast.packedGroup 6 0x146e0db8ace89331b441d9829d07ae0d4c03d88d50932146c2dd84e504d216b492189108b5b103c206860713c5146e0218d7089330a741d983d706a64ffcaca807b0932164427285b9140e51d45448a7f1b8d126614e86d107660f5c1a9807b04d21264632828902ce24442d68e7c89331be49ff829d0766146caca867704d2235436883d706a6458c03d85bb0daa126448881672322168c9f9855d061e0a0c92991352742556c6b688c1177a14c47d346d58b1e4c0c9f746d187660a741eb83530a360f648b1807b027e163ca6b88d51ade52fc2dd84e518ca319cace872509320d0a20ec65f08391a6e0bb8ef28b5b16b407389108cdb04fc48b407b853a4f2c03d46598e861f521f2c44501262a6407d438b923a200448c407b853a1b9c1f286590cae0e2c3768581109601ec41146598e060e2a03dc07b1041195e0d388488c8b06dc45245a9a08e1a6c82445878b26069a2bed4b114b90e2e19a838a8ac7121c04a438b853a0e2c610835327fa03541db8351062a051c2aa829d07b21e2c14e83b7103e16743e888228aab43c4a58438b853a0f6414e83b7103e30841a88313062a09f41c582190f161674405883516f203ca1c5c78b071514c62988b75179514c632e865b16d90e2e1db829d18420e1c1c5881f1092212c2c084cd102509ee13d92bc8a170edc42c44359f3610d47d04503881654dc4b64435886a3e5a278c82b0b6d13be7e2905902f63c42191c323064a274a26ec8e9124e258c40789b48447284c111895a873f1ce439b87be84c70e7c1068263155d136e3c68a450d2a195a269c589069513362c680ad069512ee001912e888b024c27380fc887310e478b429f888a2ad2107c1bd0fcd000e107816b071a000c14f844704d2123e0de866a88d306dc34381bd1601105e51c92d511910f8627286d487471ea426881bd16610c0614d82c9837a2baa14dd06902f23f42121c65b15e109062ae9334847f52644944233836e2b5a107d44700060a7c2e641b189b60b2a061c1bd036e2cc2048c1bd04d101fe39688f90e6500963bb871d0ee9000e0618025071a083c00184e715e601fc14d829f239e0cf434a83bd032e0654081823f0746158c048823304860b0c6d5865300e62762048c29b0006083c061807f004a0cf40ca823f074615e42b185610122065c14f84e7239e0ef4120830106ee0e340d8828d01ea004c10a836d12e61954252874f08ce228c31c88870d5e1acc268805e847f139c2c880c9129a48e494a40c386020904012838d041e000c273807f05360a7c19782ab032a051c132815d01ea0b2406a80c30e22195411f82e10d92479444d87c507c10c061208301041e511c0dc8ae28187009419e829b041e000c273807f01ea1cec0d8896f0556030c70d841287470094001820f09ce06c403f829b24720cf40488195074603d406192952b66104a1d1c07f041e009400184e7053e0cf40ca819702060a6c2da8b9d0ad651d41c68af30466090c13282c30ca60ef40398dab13b10906180829f04822eda180c025071a083c00184e715e606c403f829b0b26338c6a892390d2a0c044e382330486370c4df43019aa2139c07a80c30e76104cabe8dd084830094107800309ce511c0d8807f05360a7c8e7833d01220654180923915d6090415582651c36030c20987110caa2b5c4298bb8860301fc1078025067a06540a38197021e000c27391cf288e0a6c14f828d0af2164456b8aeb0746029c07a80d5060215f48788cec87472b5c1c181a30f761f0c87788a71b1615f21a5c65b1be10b2627380f501861cec26685c70bfa1e1a012c20f0006139c2dd944705360a7c14691cf0f0a00942d1896f247252cc11d82c90dc2134c933855485930d2c1d188b10f3606e41649152874731ac285434b89a631ac55140258006083c27391cf288e0a6c14f83f715d6000c14f820f09ce511c1fb91cf053608ec1a58003053e083c27385bb0f0a511c1fb8bb7239e2bcc0d880c90e22458432a83ef0746326467a8b3b004a120a1d1c85316662c4c2c286fd132d0d2e001829f041e139c2dd8785288e0fdc5db91cf05362cd467d95e7070616344cb87450caa52aa180c3831721099e3f3821183722012107c29f041d000e14f8003041f05ac480805882a7462c9b38017001606540c7833d02850026303893280070a6c0d882cb288e0a34001800909b6054c107821103720e845868b5308d60b2406b85831e5a20fc1d1834b0f6a2d8427584ed0b4a1dfc1638ade8423164ca048d5707ed083e1bb866c82a71a1c33e80030536511c0a986830aa9054e14d807f0362105c16585a50efe23245a6897d11f2508c180955a80bf1a0c3438c768013000c14d807f0362105ca238eb880070a6c03f81b1082e0b2ca23816f053e0a3426a89b3175e2ec456b893f16fa1a1c23582c916060fc42c380d7107e211479688330ff20d2c108820f091e16a413386d10156196402f84f109de13b4004800302a5105e27280c90e222b7407a873b29310c06281840b069e25fa176c3a107561f9a0d8c2ed036204cc0b5812d00fe0a6c14f94b309ca032456e85a3173a03d41fe83f7176629445d68b7d0d0e105a176c1b1026605ac2c7812d05360a7c17683f717662ebc56b8b7d08d613442c58531297e2ee2176c1b105da061c099816b29ae168c2798a1c8477) (ReplayFast.packedGroup 6 0x1760d389910b32069c379804b19c60e5427284e70f0e039c09d82cb0996511c2c382210ae2453c3ad85b70aca159c2b1816f12d61df40c481550f62084c11b8915173a52441ef8aeb15e210d438b90d704be0fc482b8f69200241dc7ef8f990582017494b425f84be316a21ac43502332ec456b8119171d1ec602586f3034e161c2b88395229e000ca0484de8efb021c046819114061ec22b1c1a70de6012c2c38571072a1d6c8a78ce301ce04ec272800304d2158c3da877d04c21c943b391f905091df60d386f309ca012c2b8839509ce1e1c3be82ca8f6b158c0d386f309ca09a402585870ae20e543ad8ce309ce1e1c073813b059622043b387250ef9158e0d386f30096139c03285628ecf1a541804599834e1bcc0258ce3072a1394273878701da04ec2c380030ece149c29189bb0b321d4c2b6896b224a093413492cd0d2a0f6c1804787808600223b3d14f0b6e250c981404b872a069c563804a8a07366c142404b8a06069c37984e5288e0e542df804b28121d9c33645bf832e245c1344503834e140ca454107820e042c18d4503834e0e5456385028097000c02587871aed140e2c381a70de6139c1ca84e50a06511c22885a305965024392955b08524f0c2a98421a4be10822b8c785034d11460d385871aa90c6e0c7842085b315c42b6853f0a7a0c6a16bc45108f60284079413b834e1bcc27384e5288e161c001839500721e3caca835b12ba1ec416b80c10b7e56541d880390f120b2c13485b70b46059c48882d90276005c21495b68f673f440bb8f1a85af0e5437981a70072000c3c7959506b61ec4370824901e60b5c39d93468f63000c07683db04911d56007801701291cfe16187548147000c8f98587072a1cfc00e84f7014505ee781817b1f591e665068f148f2b007400b80dc8f1f069c3c483d88f0f000c060888d0e7506360c680fc8ee70a4c5c0865117151ce651581a68d031a043ed46f390be069a36ecfad1f921a8c7e84009a57e002420746c18ada13ec4fe80268b171e2c23b42c7832a051c0cb82c7159e04b4a7f8d590b2a05bc5648c1917e6304439c858b181e160c33385bb27e6139c60986f30595199e3c294b10f2a2eda2c5c4e5018e03d406a8554858f06540a38197021e0b1c27292130b76473c60c87850aaa52c41ba8bb701aa22b42c680f50f7a5042163c195028e0b1c6718785132216ec27382cb0102094c6078c191822304c2c587390de50b1e0cf8195028e065c08186670b4a12743bf8a39297e23d4165855d0af20b1c0b6951f19862edc6078c1118261cdc3794667832a065c33382cb091a1e2c03f851f2b6e4d9c6eb466791aa12365db837508ee123460c411580f6469c4eb8c9d11e1044e089811517f118460388312844f1e3c3088f31044e3d02308c22504523f8a2bbccdd2b09153617788688a27231418f890c88cb1d8c700429f88ca0a7a27ec3f10595098e32e826289b313cc94944d5811600da269c5a50f0616e2129c785188a0cfc66d803927da000c19486db0c82094a15cc40b2a6e0ae225ec429002a005c4c64421922209a2192c5670b6d0bbe335832510c50b7e0db8b3481031e1436e935d13c6567404085ba85731b6c6d04247860601c410382b9048e496c2108635053d0ae6123830300e206248d585c705720c3c2ad85a3248645cc99d8ba105be0cec4a38413263e445a16fc34125d2167215cc30300e206240858162853f0a7c1654247a452496c15c8465048e0b2a15cc3030312059a123d25b060610c446f829e84031cdc23594971a1900862c688050b0a16244ad88ff1021006601084bd0d820ae4043820101260234001912d076a0d6c1ac833928b20e1c34a801901da039c274824f25a625543f7933d05c629344b882e70e42199a00cc021011a000c25e912d06b20ce4a2c83b5034e386c049838713f610443608a450d2a0ae4043820106b61534123824f01f2195406a80dd01420064539900b104612a4177855480330064255857909aa1eca00cc4d500321f7c2c687b2848f000c05a87ef05be0b8c123872109a512f625e8021867e12ec1da83871842213c41180d70042155225ec33f09760d6c1c381a7000615340468611014e032425e44d3921e277a25ec5811092134c40943e59a0e1bea1a5c4ed2962155445688af1ace1e6425e41e789ce0f920f2c74109b20eec3b981e71c16366c3d1868b1b4e0794571877303ce0eec26c87411c16366c3d1868b1b4e079456d87370ee6079c1dd84d90e82382c6cd87a30d16369c001838d06961b840f285a50ed2029c9c285890a0e196c26880291b1213ac2bb858f166613b460f8b3483cb0d2c26c87410776382c6cd821300060a040f38773071a27cc0f2807100ea3b443d181b701f609a427382cb12ba0b54aad8ab104950d2e26c87410776382c6cd800303ce1dcc1c687a30ed2029c3458da70f0e144c53384fd0696014a3c3c4d90e820eec7058d9b0006079c3b9838d0f461da4053868b1b4e20ec4f485890cb622ac41b88a31b22144c42141e589620792183c3071241046e4da896f02351d161bb838110d91c1e1a782868e0733148b146fd812610ac38346ed8776153c49b46e793ea249a336c66d04d11b863c586d08dab2bd446e4439a4762a8420083fd01a5073e04381ce853f54f414f84391e211b4614e944b0931))) (q (ReplayFast.packedGroup 6 0xa3c04983cf01ce03b40788b7904a2023404384231012152c37e896b08724ad42e3832903da08ac11d81b9088508ae7ed8f3914f62bac0dc8acf1dda08ac0d98fae879f168c12083cf15d10c962af83248873366c47b4251851e13942dd94b30b4616942b28087011a024c2c884230312062c19b833d0e4629b42928251047f08fc1dd4251a5b2198c06f80eb021a0d641b08e7d0d2a2bac128443189ca16eca5985650b220eec4948753258d108e147841f831616548748351239603b40598241039d0f961ad834f07c90a3e19b828e86e3000c39f428f867e01640d388490e6e0cf40b584a9067e19ac1ce886306e229040c582030ff6212c4098661083e157487481ab069e0d4c05380df1cfa0a3c427441f8406212c0d3884903161fec40986610b12024c19e8863006e206427e8751114620dc0d8948c880f10c420f400188620002165c4410595100e21d82ca822b1e0408a43ff80061c0a1b4c36908910eee2728adc8717012c6d343238f16126218ac58918950c4e0018ac086134e344d6430380222b2a176c38f0bc50ac60018a208513000c3a441bf818a06fa13ec00b098902be00180ae84f7161c31d42678bfa291a108c0030961078ea0481a683af030436c41af80160ffa0b0c74312ad057e2ca91cb007e226208bc5d10b8e257c025867480a717f46334031802e1992010c2cb0be646cc21e401188720a2402c86570022373c34583bb034e108c0b58289004200c4029867f022e28d4335811b8e8a0e8431588a70f3e24d41e24117818e50d43fd87a5023a0d4c6cd81d680a7069c029811701a2369a08bc1bd0172243450d89670a72231205cc3230a25014e26e892a8063373c34585a70e02143492689b721fe352a010c701084605ac0088117092a373c34585a70e1e0eec68981a7051202e4010872309f2078c02987fb0eb2289c33b82690bbe06a40d583530aba00c42a280d9230e0e5c49a8a78822f058406d81fd0a15014e02989b711f9014e9e687230e4e069c0b58053144628748c384fb15860bf420186770c19014e0af830300a6009c6cd929080a7069c01f804d0c1a19dc17e92b50685008600880b91b9e169c1dd81a7084605ac38089cb04f600840af85df006209f418983510f4a0c2433b823d109500c62ef80f301f20afc93c8545014a15741cb8893035500861dd831506a20ac42ef8979035d00460d382890022249c52c81a700220a242118a11004205ac38081a7124e00c406281a71a06080c068897901fa27fc0a384cb16050046010842302d6169c38080530eee00441c980c51a0626742ae86c48023108c13382ed00220e841088293037220c408b882680a7108c010811b04ce25bc008828900a5098e2c2858d104d014e1ad8377074205ac51a843714420f14131881d21e6014c06486fb0caa504c70288ee85db008408d896f002227945fa81b9137a03444ea426782360044144850d04c6046c2f5850d0512014a131cbf504cd046e1448021002200c688b81bd01a209a2008c021084605ac2d382890e021d043f388e9023624ac00886690cfa00c44b18483113645540db884307261f9c06b8d7f088e2482018c7e7136e12c401880d709262482008c2891256069c211828909ba23a406b81b70926210c0088920823723a43f3816b01ae124c49084070192258c24188a1100603440e18843023625ec51a82a5172900860d38423051216a44b78a3505da158c27a923504c628440108a190cba524a131c423034e158c91a84f5051216a44b782ed146a169c3808741078a2074879863504c6236c1c5840710a1098e144896f084628d40d38263109118d60d386bd0a1a263a2d4c289091f123c4344599a9b22a7227ac9a51579108e211833d08720a242cc84f50b5118ae6c88a2710b625d22d4c2890872108c19e91168847166421c8423051213d488b45998872158e144866a8a2f0e0c39b89611041108e21c82890846016227ac38f088e0242278c79920b9137e92684f313d90a8600182a088a30a541498b6288732d343bf870127e6097c51c911912f110d632d8bae880f13cc4db924d02ae101a1f8c8d50c7a18fc27385bb0e361c840498727032a1cd4081857103ce000c33b82a1051a0f7c31c824114721a3c0f1862b0d8e266c47383f101c214c4242839487e3139c2dd87210e3618fc02684131b36239c07a84f52afe10e4514896887bf139c1208093029e223c0948413145d0e561f48bcc8623139c04981950e6a0a7c233851f12110b6e109838707660db2160c10302c61c24911425f8b4613c2110c683104508069e380c704d104ee8c995551c7e145c374840f13f24412082c4ed0401028e7068bee80eb0b6c4ef85a913be1a7c352904c80bb18d403a85a322d1015e40d89168097069c37984e70096015c4c892d880af069c1ca8ac700ba012c0518d3b034e1bcc671839509ca139c3c380e701da04ec16584cb288e161c001822108a2159c2d789fd229e1d6c1608087031625ac3f7939101fe041426f83df06b6084c5758057173a0c44578825f07e23cf48128f69200241dc7ef80332ba90b060d3805d288e502409f40a38096017401f86f301ce03b40d384e7288e168c05182c124be0252160c03f010e061436085468147069c379804b0b0e168c2db839509ca139c3c380ed00061c34a0b80a3130d) (q (ReplayFast.packedGroup 6 0x53404888d5053a000c5f6899107e60ebc5f48bdf03ef243c4cf868303ed04fe0a6829d012204fc118921309ca31d2118c8d51322484c27282530f5104fe04888d50f1611f432f81b1015a53ec04888d50f16000c11886770102078c4c883f304a604fc13481671e8e03c44884231853a1a0c34a8f50829b02443c5829d00061d1c0a685a3002216e433b8a850d2a438c341814d00220a745c5414d853a2e143a3809111aa0a74001814d24260cfc07884e5032a19dc542822fa786267c84e414d8122235414e8003051a053452f826904021d7432e84d314622a0c2c68683121e43d20a6c0910f160a740a6822f04622e0c5c593f7173a0fb2118ccc7061a06dc583422f853a02444fa822f1892331c0db8afc845f052c1a5414d81221e2c14e8003070a2ffc19d8489045e0f541ac82310dca2e0c5c5814d16f508c6118872a84af484c04842318ec6377a117c29d01220e14001828d0c721e2c46a81e3067612241ea920d06b215dcacf8b89150a0fa45c541dd9f724164299906a82d7168c2c785b709e6565c29186070e461c542df8d8702d506864db91868327337497a8e5322a105ae20792db13f216fa08dc7f710721322080c983154102460b5811b0122064c4718100812304040ee80908203000c42581dd034e04044ff8bb71bde2a5a080c00303ba069c513816b023606842c283810e9e228c3f681010326095c12a94c9060e1ac411887cf045e210212bc16b023604040c9800303ba069c51381a10b0a0e043a788a3106e2a5c49083070629040600181dd034e289c0d0858507021d3c45187ed0cee3b240b5811b05560a3412b8a970fce445c1db838f23320cc42e7810084af000c0ee81a7144e095c0d0411b84c619ac131800303ba069c16781a102d621241b98501034e046c50f805910261ffc24080a7036213f43f042cf8006212a131c00310962a5c0d08003034e0774513826304af16141c0825684c72a5c43a8def13fd07760b58003051a07741678a97034e21d410684891aba1efa0eec00303ba197442541dd83ba0b440018263039a06842c2874f113643bc16d886d18d62a543db42db85a2098c00181cd0342161412bc2570e9d0916635882283bb098c00181dd0cba0b441df800304c607340d085850e9e226c12283e685a32a5c167c26300b10a8e25f84b5112d098e00f816a84af226c122c7f1069107760dc8ace839b0e0c1c08ace834305ac00181a1118620620d0c1cd034205ac09c9116839b05ac2448a9702d60cec1c281a700060eac12281390dca230c0e681dd05c20a8c12b87bf0f6e145c420425784ae19144f4425784e60e043cb4245834e256443589410702542c3588975228e098a118c781197107360e68acf13d221043f48984839b191441282728343259c0de896280c342f422e90952166185475a829f00c2401c31792df00ce40cc35390b50c06185c35a81a1141e3f920d0c6030bda398443d918f11164d347a184a71b46466c28087470ea61b3c85c406188ba425414f81cd217a0184859861504aa07e43f2882d080e14b434b88790fc6217475a8eb7034240cc35390b50c061924a8390bb0a663f2473085c10bda17a47f290b907b61d4c8fe905d23360bc41fe86f705a21d8412282db076e1e340f38166839b425403090b30c2a08c40e68fe4846342f422e909521660a7c0d090330d4e42d422e860313823ad49648cdd03c608dc8cd83fd04621db450042319a7e3ad439782d10eda076a0d0ceb506c2095c7f2860b259233746c682a1071a08c47a183c9059e06a47cf81a12426160212bc061216618540e6c5ed039a095a1b0c0612166185412a81f90d2e21e41b08fe50bda39821b0c0612166185412a81f90d2e21e4a1690b50bce398212bc8791cc107368f08697039a188420395db216e108c85985ed24ba34f412a869506c240cc353825904ae42f43b590bb0dde1e4423886471072131a211d5db216e478431084070c46188434b81cd24ba34f412a86950d26498432190b50be21e4437790bb0ed642f21b0c69505421e0485e42f589c2473213ac3b704e9094619f810c83db25e49f941cf80860624206418ba14242e421990888313163c9be410d851e024c12881890b0e15c4025810d0e4a32346d083290c810436147825103da043419b81890096062c2c385710b6e15942dd80e701da03c41928423067a0bcc39486db0da608ec47b81cf06a20d641b08d79229d062e3b187191b420ca433a85d90e250626147833708460cf40f682f303160c745db81890b7609043918de5023106261478337021a108c19e81ed05e602340498251031603b407382f50ab210ec5bc896b11ee2bc4575869503122b5a21dc58f09ee26ec29287230b590bd65db821d863a046608c8b8f173e15ec5d84189976e196c33b848d015a3d42086c33d01260a3c671877f061a0624086871f11921cc444e41898efe1c64464873113450436046818b01260944147877f0b5a52fc2af855d061a07b421d80e701da03c4211833d05e6338c2d281890e524ac437f821d021a0d441ac83610eea0a044ce9261264604645b482f516f9087607380ed16f225ac05293230cee087430685288877473c14741ed802210ec049828f0316168c0c493e5101225e447281ec88770a3c2d181890a8e157451193f284570e3412741ed8312) (ReplayFast.packedGroup 6 0xc4491c8af302b615e41f8821b0ca619f4298842306bd09e605480910b4600cc1508279247616ec120841d061e1c6c0a9854486bf00cc0018bb7177207344cb430f8b7e46f43404279815202444c88011012203c4019800308460b1c5db8ad7099a2eba11ac531024208d475c8bae846b183c44f868315c904862118bb681ff463438d8544815302442d18033054234140a7890b09ce03c407780e9032a16fc9e2815b02520d3c1a98027087215b423c830f04f20a2a03fc2690122000c20a807f01de03ac2dd91cf032a16fc236892300e60a7c39080a90c7e0f7a054c0eb01de000c298829f0c72000c33b828d072a06c485a407f800609a404884150cee00cc150807f01ca03c40498087239e090457988f716f210ec96c80ab0152098421183ed216a295c21f9084815704748e540a98006024407891cf0126021c12080330542039457988f7087616ec20a80a925f2108c00180cf00662edc1f680aa819f4c8c9dc8465276d02ae33b80ab05ca1c5411a40ab8e6e2b5c702889b21de0fd45d98baf1762115c5c740a981264b6401982a101ca02440788af311ee2de407f8087000619dc12a810f0bee04841fb8bb707da2b5c06781b11e8a425c80480a901564b4203fc269082a00cc04882a1000606542df8d15020605b46cd807300e203d4273807f0efe0d7c223844100a64a2499c843d05e655c44e844418e5e1d8c2078440888f16fc390851f08831454211ceb90372108a1afcac9025a4f141a783530516494c45491351c76264a03fc09104d2065468a8033054216fc0818d9b01ea139c0b68071082a01fc2208ac9025a4f145e1835f069e110e1a988a90515110600180910b7e01fc28f8195020605b4039841500660a8422086e30df210f4221844703723ae4a548ace888f19dc53e899f2159110e0dc8ade887b000c33b80330879110600180910b7e147c0ca810302da01cc20a86770066547c1fb830d087b14541f688f9046b434c11a8bb2882b02443c281e30b762efc07880ef010206542df913f082910ee03e83cd039d10be1f983ec88472b3ca548ae4883b024457980e501d6024c04688f712260f3a13cc2790b5626c42eb868e87e706e41f9441b832a16fc3408103134110162e4840508f505c60198003012219dc203817101ca03ac07891cb018606dc019877b0b1206f420d81b111d63dba20dc00300661dec0e68091147251f459d4407837a0fb21f9c41d159d0fb6019800307d311dc5db417187d205f40b88efa87d31a6c7c343d5836e06f459943c9a71a01f407e405781be015a1d2cfa302fe419a1bcc033270d0dce33b8a2720a10d2615e890e8647095454b851085eb451c062890685c306dc2c0421f8bb24ebc70f420185c2087c100826909a629743418c69115a22c487987f506920aa41918a3110422a02170c21f04d2134c52e868309ca00cc100859118d222b487982e1147e29ac4fb86e101922b143ce8e050caa4aba170c2a9043e09a42698a5d0d0631a445690f309ca00cc2c882e105ea1b8406480f90f3a1cec05092af07c22354a4c42f594de29a4a06848314c10b8610f826909a6297434180330dc21a541708a5f12ee4f2c53142e189ca032407c879d01fa02841f082f5089e267c4879098843f0b8446281a7114a087c50d8269228e22e4a69830685c30c1c10f8a1b034e229417088ad21e609a48a3882111710b86635807b1425087e13482e1043e2292170c387119a0b840198373286e23121b9c269228e22e41c180c9006622fc1c38d41115a43cc70286550382093c37d8a1304161a24a148361923e2432190c58d0d61028e70680a314ed0c1e52e82e1954e21a216dcf0323ea4082168d03b059f40848729028855f0d3c93a42a9834e1e146028268817302e44da832111d10a9e4ee90ba853b3de47aa85331ed5098e59984fd1661095e15786d71479094e3bf94d1177108c67b68f6b26a63dca116cf3b21ca3cfa106d5972ac637920e8c09d03a107de3418bb883bf1dfc39841d1893611ea09dc1e70275060696c8a5101f505362cc8348827f55fc07a411b921e430a019c0910f16301408d813f053a000c01981d10d2a095c0748180806702448e1867d093a1224008814d0236235409f8003051a14c401941d18236000c33b809111aa04fc14e8a7d03a21a5448790c301d2353a0e8c687027d053608d80910f1604fc14e8003029a168c00892130b7203a433b8695030229f448141818d0a19dc2988d4e829b04fc06b809111aa243c1d2811b000605344bb842f03be2dbc1868b76829b04fc06b800301222f545b883810cba1e846f78bd709a62f1a08dc003027e024446a8c4d1322078c66d865501020fcc0a6828d02360744343890f01ae077c0c084c70aae4e945b8418181ae0e9442287f903022dc20efc4ed02a2267c3e48dd283a30744600897717f507462178b9682371a1c019c033190e2fc406b890f133e046c1a44033921e2d9c06b83ab041a0de41a48f2d0fe61fdc2ab847108e645240e887931072532411682a9054e13240198ba703be106a0a6c0030122313409f8ba503ee05344bb8cae83ef34bc2178c34829b2dbc5e08bce827f0534048829d027e31345c4413f83ee0a7409f8b8a83ef02443c5838929f64f1209fc231029a024446a829d027e2c344c883f3075e2c240fb8afe8463))))) (q (q (q (ReplayFast.packedGroup 6 0x402084c65d176d04065dc81b915c903a6019800306ea06e40d1858d176d02ae0dc8e05176d0146029807f0066014203fc09109ca2bcc2c880eb012602340ea40538006230a028c2a10122139407a821901b62a7a026c0910012164427292390066013404981af054201443fd80c7023a366c4a64051809a024c04884e50b76164491c805307fa024402694b30ad215ac049859109ca48e40d780330542000c2dd8785073201444a683f7176e01fc40580ab0e4e1d7c0cb40ab87ee00cc04885bb0f0a2edc049829f00e605b4081821d0e6901fe0ca831d066e0462029c45f1542119c03987270329014613782771b360db43d78109031d0136029807f0122139457985bb0b2200cc15088f904321c9c0ca819700a2202c302804d09550146029807f012213942dd8727032a065c08185912472022c1fb80330f0a2edc00182c70e42404c92982a102da036ca8f80f51176129c32e805080ff024427285bb006603940758251011a021c150823f075a1c6c39086050d720f34106405381221644272923901160fdc2dd82410066000c02980e501d6023404382a10e2208fc1d6865516f20f343858de508622e7c3648a25176e1d2c44d90ef04a5014e048859109ca48e404583f70b76404c01980030d020a7c8bb93c314a2065407a831d094e014c150812f0f0a2edc32e8c1318062fcc4d38c1880a70a7c961805183ee046a004c033012209a4028807f0156014c08084e701e203a41508a1707ee0484004813122ee04ba098c343257e08d2004c033054202441f68ce3001210b415c834280130edc0978343081e110c004412fa8464b0c9e1912a8243002c2148343009a0cdc2df4101812216ec5798053015600cc00183370f0a0a841cc83b70202048407280d901b618cc20d4121876e03d447b809316f200b413841018122000c07080eb2afe106c14f81950b7e0f3433d854100ba3712029c0ab012200cc001828d0c7204042dd82a1076e014c07080eb093a0cdc38d8785142e09b40ca85bf106a0e6433b83f7008a050c1f6867b1d9215a4185828b0cfa24ec5dc40538066040415080ab076e024457985bb066e1c6ca75826d106a048407a8a170b7e014c6cd804d154104860728aa880a7000c04885bb0f0a19dc19b83b70e3620d407a8a170b7e24e46cd83f70262014a080c0ab012200cc00184e701e203a447c82a1076e127450b83370376494c0ca826d051607fc4f586410bf636841cc83ed005a3b2418540ab812200cc00183b902020484097913f278a472c055835102520cdc15086771d9a366c50b80f509ce467c0fc412f82021afa090c10101220ee409084e70d020a7c35f814f01ea472c9528129131104860488595033200cc4268681068603bc0749177278a0a841a8834f06a60d5c14592b5258600542d182d92b75040604880e501d603c40468087278a02ac579802706a6029203fc05104d201fc04380f101d60394048800304822bcc0808b790fde08e2080c32f0556029447b835b06a649540c28ee480ff09a4028832f01222b240ca85bf220a05740ac807f024248a489987ef025e000c14f86ad0c5228a413d80a902020c3a090c5bf0006024427393c30d5a078c054830e80ff0cbc048819502ba4414019807f09ce55549e1834311f209d4150407f865e16fc0979105006601fc14f82a1076e46744ed88f880ff0cbc0ca81590b7e04bc0ae9105000601fc55083df082501fe001813e80a70fb4187405180fe0244134805300a2139c07780e90241095632f8dd8824302448e593c506a60dbc1a78003227e19dc64d91bd083e165418e803305423564090872727e656340fcc531061d04860018677051a0c441a1835f07da29f48bb839d051619f41e287c118d10146134809100fe014c20f8ac90b2a00cc00192390b7609042da847f07e21e1439387230e3a0a8433b8681053e223c12a840d082601742f285c722d20144039853121a604843098e6110f221f434b87ab03f2000478041219e4640547f6861f1fa9014e03f809104d2014c12f84e70b761dfc04884e72472164c2bc85a312360c740198003051a02a419e83f50742294c09043f582322eda1cac0330541097e04880531322014c03f809104d200cc086816b072a23e4393815304bd0e56048839502d7168c0b594d709e6061c50e4395806604340018677072a10bc1884395806604340018677081a102c00585c7230e02a411ad0c9022f4274aec8f1880a701fc13483f5022e024420a83951b060fbc001867701e2132c019828d067a29b451283ed00a610743bf823508d62eba20ec439061e147c20e4439831e34542d6441d861a1ca44f1876318cd014e393872500a6278c8d943958006105433b803301e20cf453683ed06221c9cac68394822f0fd404881170573020415c4117812209a403f83f5082a03c420e85930f0a0d0c3928c8d0c82045c3ab441d867a02042a9413f8852294409f4415812216ec12883f10e4e1a0414f866f081d0fd603f82690066024427385bb00060cf43c28a6d176e2b5c5d784cd16d10fc668a89a90e4e1a021efc5c722d24a9409f4395800619dc2178f29215a47d4848435f9816333c32e8c0686233c6484291f721910c3e8de82799e3242148fa909c8153000c217407f812209a40198003054201fc00889910cee02a413c84e7178a) (q (ReplayFast.packedGroup 6 0x16546818d59006600848a280a70072014ca06804c80a730ec6148c39193e0c5201cc595228a4ba4001878900721e3c467851f0e7216ec21380ed0e4a0d0a026c05300660134370802080a700840198d591a4e37bc3708c7c809b2f1c5cb8bd51a862e12010c021176500ce0109147018e000c60284e501f203542ca8d031826328c5db865d003e324c3d2836f1ab233ec1d786670f4233bc090890e8043165468180330996139c2728021009a30a414a950501d2349432a878528910136010803309ca132c2ca8d03009a1414029404d804200cc27284cb0b2a340c026805380a60954a444053852a30e46ec83771195013601984e709ca2134010913f0f0a233c0769449084e19544638342804300cc27284e71ab2165468180031876349c14a865f009a213469784fd204619dc194913f084e03b4010404d9ab200cc2728d270a0a34dc28381bd014e326c18340339ab216546818003006614140488121009a014c693404d809a000c2ca8d03006614140488121037a20bc134831d03cd01362ca8d030066141404881211ab230ec0268c28812316546818d59006604e4282867b0122159426a81bd01c9024669b8c39196620bc18f809107723352019c0030066031c3fd80fd007e02a411f40e5860e29ac4879504815300cc00180c71ab2328c22289290caa024405485852826226c87781bd0af902a60de8aba812306f456240339ab2165468180030b761e14019804d00a719dc61d8461052a134481b404d8b761e142ca8d0311c252a461c40339a4e34943828683112221844cb4003821201340198003176500260de82de800700240b7803300060244075805301ca16442ca85b10cee02a4077c3a32169039600481bd0122168c2da80ef01ca4f141b781ab23e20664273802d01e2132c0018053296619dc0758033051a04fc5db81010c72045c188884d18ce14742e38405002a461a080c6b32192221438d90f309be362c4a740e58122168c2da80532966004408484cb00060024019828d01ca2eda07ac0c30cbe146a075c0910b4634142dc80eb0b26000c33b80a921a903ae9f9809080a7264404840518b2a048a026c05100a6078c0018091009a03ac8f8842f0122014c02680eb23e2000c0f180510cee00240a5852d021e516c69d83a4809b024402684e70006014c0f180510012052c296816f020247c4087848728b6046422f829f0bfa4ce420986e505ca562c07a41198a5a014c004814b03c60144048804d020247c408c810e8203000c0f186770012040408c84071f9d04660b7945b00e6488c48b41018122139c2dd81e3001205bc001845f053e17f402493390e421c9c20982e50272049c087957f02c9013602880530012052c296816f01220404026829f01c2059ca2d82ab023243442dd89170e421c6c91195710c210466028852d0012052c0298101009a0a7c0b780e1090e4bac00181e30cee00cc04891f1090a030a026c053009a01440f18091099603bc8f880090066000c146877b01cb030c07281cd113d043e001867701523f3a080c1e30a6903867e28fc908063be2028c0e10012043c04880530dca046c6cb81e30a5a05bc0018929243a0144966810080a3043c04880530dca046c1fe852d0006078c07089291512139402840e18012043c04880530dca046c1fe8d97003e1394026852d02de03ac331811901c20a7c0b3945b00e243449848418823303ac004816f25862a3c08c411b8122139445d41198f6603960728008821f014c00f804d03c600240a580330ef606f40db83d506962cea080c053003e0134004814b1fa203960de811881c3024427285bb00120384075829f26121c9c153829d097213ba026c0910b4a1dfc2dc805301ca14b4004816f012212740b3804d03c6052c01980030cee04241f68a39036e05c413191bd1f850396048859523e203bca3a4053872a002408081bd029614b4087811b027e014c026800902de000c33b8a89025e1e9406387fb057a45ec072834f06a604dc9a7828a80a702442968009029e014c273822f1f9d014e2dd816f1f9e3c640c1817d20ce3e8c393812500a5053e048852d01d6472c69d8fce827f024432a83ed018e24a2097c091000619dc54484e5018e0af40284121818e0af208dc033171e00cc00481010ef62ec44fa80088233002401981b70a1d043e004816f00661732080c109020200240198232821306f4004410181221e14a7d913e81d3243ca444053951e0a7a028d2cf084e0a7a026c30d012100260268091001201448098a5d00a61394063871100062b246518655051a499ca4488ad121e43cc15e8a4b00ff296c2418a5480a7024402880090066139465185bb018e1c440268655202629745648003051a2a1c1d786830cce44ec1a48aa480a30134004809100a601340198051146e03a45db858d0006299403f82bb150d03a602682a880a306e4028407f80fe0134019800301d229940f1810881d3013403f81b900062b3c32e81e3148501fe0268a2d03c606e4019804d176e381444d90ef0afa0244809800880a7404c52e4051945a0136048800909ca000c14690130b762bcc0268ac900a601fc02880a701c202dc1ca8193067a078c0ca8197021e1fbc0398071053e18e43908de92ae20a2c33e810118d222b445887bd110e03a43578003159e197457141018066) (ReplayFast.packedGroup 6 0x125c42741bb800641443939018821b02bc00189350376001c0088059045e0434122c2551476059c3938faa821b02bc0dd8059045e24d4001810d202d08be50f8a35011a021c3ff80b304c506ee02c80af037609149dc8935045d09162cf80c7034e17e454486730c82192c22d8459095508be1468003207906ee17580af2772000c49a8fdb034e289c33b822d171a414428490230e4e1c8401d9019209e0bbc193417b8006069c26d4135834e299a084c1671476000c12a872702f63eaa057c135021202bc42781bb00061c9c19d916307fe0ed4556822e837702bc08481350b0206ec00c81c5836e21a20dfc1a715360a4450841bb834e21242c0884f0b3a212c1d583390666290428b40af821204d439380af156e000c82240af826a06fc02c85f9072603140dd80ae837f000c02c8393018a09340ddd36d0351042609a81a7109204240df88d9109619740dd41bf826a06fc31181c503771c9c0df800320a2091402c81bb126909166b0833f0b3904260d38849026a06fc18e86391046088463488ad21e61c9c0848623038a24ec70285811ac2097a0e2c1a71092196c14688130bfe09dc3204109826a1c9c41183af044206fc001828501aa194440990e320a61aa414690c704ee4d6438f827b021106fe18e86390006069c32a85f9109206fc4118221127631a445690f31c0a16040dd852f04be539c32694e2837f17e438f8003034e06fc46c8ab12336153c39282b505f906fe00181a7151222f43764135837e195431c8003038a394c07e84cb051204d48db84bb109e0ed4122888310450a26144823700b20ac42474289834e538433b8287803e01620e2c1bf0bf2000c0d38287051219dc5448059038a1902144c059015f069c2978217015d0a1e0d38003026a0e1c00c82f50b3904d600183d9037e195409a41bf800606fc146829d07b20a1c09ac84b026a26ba143c289050d04d60d38849070204d4427849700f61604a6984a8853b06fc146866b053a1c84335828d034e21240018059091e447c0cb8863025a2064366906f0786413a14ec0030b410a360d388490cb619744098289109506fe0df828d000603249968d5a851b06fc9e4801f00b2000c1ec838507a20d643908a3c8517069c13c8a670cba0f9a0dfc1bf0bfe37742df41bf8c72069c42488130cb60a1c3358d91114606fc443848f00b21acc26581b8837f10dc0df8058850f000c00c932d04d20314170427b800633745dd92c9009e1bec19d8771047109de00184e301fa03246dd4275800603ea138c2e51a7624c20b8c1a7125605c4496426f83220a3c0c7415d92f605745e2426d8006189c6e64263867a254c92b41b98006031410180fc800f08e40d3878d0cae001c24782630006069c0dc85810cfe09b432e90510cee2a24a1a87a50ff645ec1a78353023a366c143426d84da1eda131c007091e0a541318007052a123c32b826d86ee069ca5888ad21e6362c0dc85810cfe09b43ff8c9b019909b633f80c710dd098e3db81b90cfe160211cc1a70f1a000c55540078cae000c4da87d7000e16041c1858d047224b40a889770fce1a0ca6985c50aaa265c1f3892101aa195410980c90ef108e600387d7091e195c13189630cae001c2c0858d07061f5c4da8003034e1e3411c868329a61714456899710da248487986550192120c474933f1555098e2c0858d070626d427982630b2e249411c868329a622b44cb886d21e61954144874d0d924b2429042638b0217144904259a59223cc3404007891e098c003850d12c5001e131848f0fae195c00388e90906096444d4263891e1f5c4da8657125a25dc3f3867f0e8a21b413189630b0a0d1425989210d9a007c4744263891e26d43eb89770fce19fc436865711fe0d14490425f8006069c3c689350726031406881bb0ed241ca12cd0ef047109560018a3b1bf1094e2c4861a83f355440f9c003008607e20f8c0d506f60a9417b86f11a820be445681f103e643cc1408a111042286211cd2671565068e0d18ef884674e241268603233508be34a80a8845b1e3449a8372841b22a403a41ff845a3d220fcc04901f9078e00180e71905075681890e5204d07361c6824f0df654d41b241bb818a0e4c15982b71bc206a20d9c21312a20a020d7c0ed035106ae001850281c313bc07084f10806068e0bc8f0682e3258c37388e882b340846c19028829f03f46d18680827f1e043bf8436820b218c40988191092212c43385830d9a041209bc4bd0ba6109a097cb6905222df2092cb6d09fa2dba090d01703063c0a08bd0b5210a10cc84e40e9822e000c076845b0c4646c41268125057e40f409080e701d1048613081211269049608b845b0247188c32092532512044401c40e9a07a08f4074412188b6000c03d811513c1045e001812100ca049404984e7022e18bc73b820500f6048a08bc121024a039c7ba809309ce01940768003207a045c8078259109e167403d91732b71049615f810e8247045c81e412181ce3dd40d98fce8237000c07393a100e9046600180fc822f24d421b81bf222d043e84290c921ca4272084d093216247d4795410193de40ca078c69d21b103ae1a7941481d342147f4909d1eea1cf480740e5a0f63c548fa909481532914829409185b640a2029c5a30a7601346828c8a809b16c46c240398bb61cc46f940338006))) (q (ReplayFast.packedGroup 6 0x69c00988ff264250d406380d10ff6070c08e8019004a03cc6cd89c91be6104449a81e9051a01b2012c7fb023a0344063859f034e2de4012821913924aba00cc02f00261fec08e87a5069e0d4400180c703860344a1a8001126a0064043828f16f214ac10c85dd045e405a012c7fb023a50d404380e700c5006649a8003034e03cc6cd84db00220b9c433899f109e1a1c81740138032004c00089350061006600d80030032069c009867700ea289c0178001126a08b480c8011004a28d41dc8104804b0e3c09c812b0ffe12040d7938d00d9004e00c802f0002000c33f890107260314681820310e606a4079855b004a065400982150561009600183e5004a08e200cc02f0036000c0d380190cfe0e4c0629521133a06e410184e9046618b42314019834e19dc513867d0002000c00c8031203200040d3866b102621241e08b908063069c18e866b102621241d08252803324d4000c02f034e451c1c4826904fa06b400c8a270cee00c408e8001008101b600d8003208e3c148fb9022800300bc8a3826907120cfc61080030fa2069c00c8677144e0efc0cf80930d2a291479381cb0fa61e9c00040418036000c2068311021e021c08d85df040d00c61c480030fa209f4adc80b30062244c13740318712451c00c80032636133c32b402f805e00c402c8581000612543e88823003201ec0d38041153606fc7038a1080831634001931b06de0de400c87d100f6010450c865d1521010600d81a70d621a14635950b127a22b4458886f21e61e6c06683e301ae1822018c02f0b02069c45283070b1a445c1d8807b066a284c35884bb143500be0178031060e08043b080068063160400181a70062010403687d100320ecca658c2106a6219c25488491046000c0d38d41115a22cc87987cd1042043448e81f11ba501b60188581026a1cdc2c681bb0252230c49a88e312c626d4496886d09da0e9c0a8882111361f1440a82a30369010619f833d037500c6018801900b100c62c0800300b21f44020402f806200ba020c1a71092212c4278321104500c62c0803100220882018c6570cba00440038019109500be0088007034e0e7c2c08003114a09a418388c507061634519803114360e1c064802f0082265c6348655115a093c37d820b1b6e0d82020c67d0d0a074c5094031834e534c452402f834e22942c68383060e135c13480c90022001c1c3800303821bec8b283d70976170c511401b805e0104314800300da05741d8807b022a0cd4ad282051bfe207c00d80310212205c0b98695157202a2084c6291bfe569410481090401006e3fe871b00350576036804127d6234c017859c82131c9c2ea406d82ba00bc084854d00da01043148003034e48040b4901d126a445c1c980c5038a03443b481d90ee10716084815d005e1534001806d203a24d488b82b311e609ac1c982131cea39cc0208007061605cc4344169805e04242a6920102ba01b402081a70f1a004491481c5126a219c0ee81691b8201620e2c02f021215340368003202d057601781090a9a01b40018437202d0426020862902124fac6ff87dd047104260178041034e04a449a815d0e421e340088869038a098408441c580da0aac02c838f14790576094893500da00bc02086290006445c72f901d071e287c12b82ab076e554c32c41298006150c0f2800680db00bc02086290e4e46ac036812906621c7c94280070a96079449a8254825301b49ab804080db1c9c001812900da10dc82241298e4e000c49a904480db01b4017804125820acc88b406d805e0d0402081fd0422084c314863f0e860bec1c99116805f00bc19b81c504be01ec06c806d01261cd40ca801302520162036c02f066e057402081c504be48a406c807b00da18a400182450c8205542fe831316f224d4048425f8082559c0e2c041005e0cdc0e2862914920e6a0e2c02f066e07145e28245808200bc19b815d245207f41db807b0c52000c3208111106a0c4c49a83fb10cd07160178337038a01ec001809301e61afc02c41c5808200bc0ae922902aa07f403d86290006190496785fd0626071490281bb101a358c103c4e901f10716001818505162034079402f808218a4017833f10fd043644a8151127900be0868007008209843148db5250a081c49a8071005e00440e2402f82de000c0d380fb01e6031c9ba8a270cee408c8168f051f5e4144017871b21a5071649a8003034e04d4471886d136a24b432e81511f5e128c33b41bb87ee19aa086c007008218a400181a727d602be5388058808302bc0e2826b048a122412280af038a09ac001891f0766043400c80410676097c04a91b1248e278421281bb0401097e05781c504d6091419d8003123e0d64086838d07b21c84171871b076643ac00c928708b602248b9854b14761a5400186dc848b043405781c504d6000c12f82450a12150c11c4245821a000c0038a1f03ca10dc008824484bf02bc566810c838b04340e2825f0032167212fc10d00b2071600181a70726031406889068377291414d410d8376160408681c50f02160412f8221834e2124411822110a5097e05793b90caa0a320e2c003289607120ddc10d0006069c8a38389144e19dca1b81bb063a0f6424b871b21a6097c7fd82f10951097e556884e8377069c08691470cee289c0dd8aad04be1c9c6b0884e84bf) (q (ReplayFast.packedGroup 6 0x42d211fd029206610cc8104239847241ec83a9353210508e611c909521ca42ca11cc433087e426a119cfe508663f82117c0931ae9086610c84f3030a0622055c11b0caa4a4c5db80ab09d61cdca4b412380060572000c123000108b6984800080a7014c000404d809a000201cc0390001088e97e8000844310ec000402180420002019c03300010146028800082d705ac000421f8572000210cd5ab000107b60f680008327064c0004189831200020e7c1cf0001085697c800083bf077c000420fa026000209dc13b0001017602e800084171dbc000415f82be0002104c3cf0001081e97a8000840b37940004203847e0002100c325000107f6370800083cf079c00041f18da200020f4cae900010796181800083bb0c3400041d9a95e00020e9c9cd000107361dd80008397090400041c595e600020e1c4450001070651c8000837f264400041bb898600020dcc4a1000106dea598000836b0f8400041af909a00020d6cd05000106a64dc80008117022c00041a78e2200020d1c9290001067e45d800083232354000417b978600020b9cb9d000105c69fb800082df34440004169a47200020b3d4d70001058e9f7800082bb3114000414da88e00020a5d249000105268e58000827f4a240004139a476000209ac5bd000104ae33d80008253484c000411d8b46000208dc58f000104562d28000821b1e0c000410989ce0002082c4e50001036e3bf800081af16ec00040d18b6e0002066c5b5000103162d88000817b16bc00040b98b2a0002040c5910001017e00080ed011a024c07394b300064bac09180af010240f48178f35203e122c818877f0e36017c1428261076e2d9430240818002024c05781230006094492480ed011a039c1e180b927de0c340408d75176e0d1c12682270b16306434190aa8173000404980af00060944924808d01724ce41138b688173000404980af0246000c1289249011a4bac04380051416093437d857f0c82105c41487a3039a18945759077200a42bc17889c2815f01c496740a78002024c046808b296608fc43882f281470644128818e80ff40848fb8f0280e30ca402589e680db192c16b406b8dbe03ea00fc01f00d601b200fc00104d2139400180c701fa1fec01f80f9228e511c03883bb1252007ca4c90331b3e028a038c071121e007e0008269060e031c3d2836f003e328c8a39447057a24a452786550d06499c03f8a8d15162a4a03fc8ad21e601fa03dc00109ca000c07e80fb053e52cc340806f0b46129c97d807480e3000448782690ede01b610085cc80d716cc00040698002139400180fd08b20eea031c78b00010166000858f11a101063ec8000806352fc000402f800215a42b085b70ae60dac2b784e700990096a338000803301a497d401588c60d0a009c9050345001e4828f06800300640038013070e00041d9807b005e06640629147006256e2000c1a7000e004c00a8019000205bc0db89c50b0254841114015802a069c01287bf008238244ff4025804a01060208012804b004c00a8019000200942c0825d2a4201641be80632a162664407894080c700044de880f12e9016600a80071232382446b4031843e0e2a00ac007003200040b7801507a601640089521037a05c2015c62d003702a48c340158032000c47d800102de00440b38a3b000e006400d8003034e02e400a83411f763eac3508fbd0d1a02ba00ac011000205bc00380b902ce28ec001843706823eaa003c00102de000c0188063005610dc0358015143e001c0088a3b1f55005603580150fba01c4284406b80c600c411c4015803201ac062801505d9001e031800102de001c0088166805701b41988063006210dc015800680db018c018800102de000c0d3878d002204fc1988a3b02ce3eb2035c05900c70cec00181a70912247c1ac90eb00d6018c00a8019071a000400d8e1b014e01b437d89e70ce217640db858105da06a468182dd0aba156c05485470e261cba054c00300d20a62035c33b0006029c03190eb000205bc05480f300d616fa054c001002a019417682e0814f0064062802e80db018c00c838d0006069c126883d0c021aea031c041050d00ae0088031000205bc65c8254802b00540158041a28e00ba015c287002b006410a838d000602d44e7824f033a007400a8031000205bc0d3919b005610dc11c92ff041e058c0088a3b0d0e3ec2015c00300320e3419d83d1002a007400c838d001a0dc4015819d042a154402080d5076a0ea2020c0190006069c05e89f280630c8c0948019805e069c4248019002601ec8a380311ac21e0426740318026000c00c83b300f6247c0188001095229d443140318032004c6b083b30006207c39191471b1e166cad784f301b6029c29083ef006203ec265884b1abe204a018c06900ca288a009c0130cd500be2c08025836e000200cc0190026000401287e702f60044496814b0299009600082e10032000c8a38025005e211c3dc402f9022069c6df8a10804b00641488003034e451c513867720790066009800102de000c4368a1904e6451c1c4886f286e22540a494ec802706f4000c003034e0004009892b0032009450d8295060e1d842484025802609a4068802e8033004c134802f01a2069c00988a5000224ac50d82950cba0c1c3b08003034e1e34454913d20a1004e000802f0006) (ReplayFast.packedGroup 6 0x22e09c83c90d0101de68a816d081a041c0c44033806600dc10f8014806700cc01b8015232601dc2df91bd27a6441411a8531006e06542df81030006093407581d709760fdc21a8bb680ef00cc01b801523260a7c001808b061201dc05e8123011a04c411a89a9081201248cd89e7235619c407986bb0c9a0d3c141873a811b000c184811b1296464c32a824d01c6222402480b50c0e101404680a30a3214741b4835512b90236001865501d6093405a818704ca244ca0d83f703ba2edc454865b0f462bc203bc08b00ee000c01b80150612059c098800f001626a419b816c80ef000c01b801501160c240b181150aca464c14f8655049a03ac0718889009202d430388a9031202943d1818700ee0c14394408b8006057401b8677046a00cc043c3f307d100ce01b8015029a05bc0d78c9b017604b41dc87eb24da00cc0cb8235063a17d41af81dd134e29f201bc0870126017c2b2811d0852008c01b814d0116072433b808d035e04b40e7408d8a62045a01bc05f022a000c04f808d006e05745754037811a094401b8a9900be027c33e811503ee000c2378c20811b029c04f867d04a200dc54c8023010e024c02f811d0852156c2b2808d00060fdc11c8bbb01ba04ec06480b70cc6254c3f7953124aa2454405870729c90376049803704a2021c02f811d0852008c053823917760fdc08a808d10e21044881827108c9029e01b802301ae024c0468087014e2e349369551016e1c840dc40a7800609440a5809f00be04540fb805f023a00dc01180d7010e024c214856704a202341fb85710e42029c06480b70326215a053c0af014e045a04fc02301ae027c049813f121e42da053c3f707e602d41c68944813f094401b8a990046035c043809300be047421481150ace023400180cf025215c40b988a9014e45fc15780dd227a027c1038663082255941fb8b9f15ae2edc5b494d3177103760018251006e2a6402f8173010e029c8bf82af0046024c08e84290192084c4ae8238814f017c0b98251006e2a64065805f022a22a401180d70ae204a401b8087012604742148567011a44f404f834d0822081a04fc40f08460fa408b4037813e000c01180f9006e0364043809300be047421481150ab615940b980a7019e04a443283f715d5033e86590b726a6427a053c09f0006008c07c803701b2035406b805f023a04542ad856504a2052c38d87212ace219410283f7030a0c5c0678bb302a22e7a04fc003004603e401b80d9013e035406b80870126017c08e8429022a023410183c9025215c405380af022e08ec08e800307ee08ac1f940a785a208ec1d08772806f017c0438003004603e406e80d50126047408a8251011a00dc10181fd0d72051c05380cf8aaa2ee2052c3cd031100de043809300be15941108003004603e406e8b79023a10a41288037076e20d41168238806f021c049805f0aca0884001802301f2037408e8429022a09440468037240e254c3f780a5019e4cfc4af8238819f033c33b8117047a0fcc29b40a580960e448eb40378046035c02f811d07ee048c2b8809300be008c043811d085202345db8239000600040578261068e045c57684768047017c05e8251004600dc2fd81110e5900de001809300be02f4082808d00464bac00080af208a0944ad180ed01ce159c2b286410ba6174431486250e5a0294097816f006e5124375412f80060a14097804b0255029607680e704a24af418b80a502aa2de2097c11500060a1408e812f10e20cb4095412f815a2bac5db8bb115e213f432d908e815b0a4c5c58b8115a217145c4402384a2017c05e95a301da023404980e7020a021c08e8429022a15ac2b485670aca000c0568071128645ec168812f03fe08249db93270c3208dc4b589fd004654c2104c0030256012c0a686bb071a0fdc11d41ff820a01c400181e3076e0cac3d18674825f094498740ad84a2017c05e808d01260414043811d0852000c05682d1081e181c39940ad80be02f40468093020a021c08e8429022a000c055840f11522592055c10f0d4e433202fc093010e06dc02f80ab231a02b2095c451025d02b615f8003085601c44b240ab80be06dc0498003015603e49d080ad00ea024c001812a815b4a1c02f40ab815a02ac02f40ad819a161c00181b70126017c0468087250e10ac05685c70ba202d433c8074825701c46e640ad8852244c10440ab8126021c95a405f84a2000c0a5808d012606dc02f8219025603b464d80e7000602ac814822f1ec20fdc0568001052d02b605682d0815704ac0db82510126095c0ff83c3015507fe129906512861a9c83340ab812606dc09580ed000602ac056c94323260952055c2570126017c0db812b01da326c0438003000a07fc0568b6900962edc5d78ad70cb6162423580ab021d02b65d780ad15ad095e049805f025603b40db8251011a000c97580af04a635d41e1834704ab093411e8b6880bf024c12881b700fa094c091805e84a7000c80b905920aa43948328001015e0906834869d20cd017e04981b700fa000c02f82d10482420c35390850d4201c41f5908701b645ea120c093036e01f4001805f04820b4202fc093036e01f409580e70006017c00083dd0d6e09061e18bb109fa2eba095c1b7012604ac1204245a0b2417421990548483000c1e4823901ae04fc48780af0202)))) (q (q (ReplayFast.packedGroup 6 0x1344b285ff14161c9c2b8803904f200dc3aa801f02be08f40fa8acf240a044c7d14039820a14c2008c5c90b8e045400880db00721dd41a780530b0e0512029c01101b600e46de8013000604543ba835b069e273c02981090222041433b805480a717242e381050212000c91e842b2846461cade805280ab01340559044809b46cc4b24011805601346f981050212036c00881df02f607c40888015006e007c1ea808b018613f483a404d822a004c0828109000646cc03e91bd081a003400591bb000a4ad402a804d007202d4174831a80ab0424082840d001e172c00884fe80930774454402b80260424015403189ee02ea00dc0130212006a00bc11d023613cc05d4013821203b40248013023a02f400b958d116d005e00980bd002d004e00980c5023602e402480ed020a042401888b723164d9c0a984208063031400bc04901da042479090cd23ee422a009c017002500b602c90a920f247dc7894017820a4e1400180ed00da01240848017012200a613c869d0125005e10081d10ba204149c2800301da01b404e804902120154213807310121c6c188802d005200c4134897b013e005a018c0ed011900a608480ed0092000c0168195003e1a7455f401381da042401480d10e4e00c49b381950026007a018c0ed006200a406880490212000c04882790d3a04240768049027e024e84f80a1210d011e082804581460534061865b0ef500a6023801f006200a402480ed0212000c188802d002a01149e192c3011b1a743d94045821201240768015020a041c188801f09e614f418d8045027a05040a680131daa14c2023c0310052012407681050212005404684f30a7a065400bc33d002e011a046c04901da0054082810927860dfc0494059811a4394aec8f0e80630414084802301a100a60848003017600a432a810901760d9c0cc835d009203b40718105000603440188063015a00548bb82810d2a0164abf80d880b3000c071835d06ce04248bb828100c60d540cc80ed020a0844060824b00e602dc0ca82d5143a01642a940ad81a2042405d8063006215c41b58367033606641ae819d009203b4071810500061c9c39085bf0a4201149da813d02a6034c3d6809125820a04056823a81b300b400a8c0d025502ee02680d080934dd40848105271a000c06c88890b9207442e3804901da02ec09886a701da04240829375000603649c688890b92074405a801f01c63c5c7628f7321363b1c0be8fa10a3a130408a88a92195036644485c903a2171c9369193271a461c6c1811d02ce13cc026819906aa0d9c125957e817740ec1f78f03023657647258e4d02b240a408e853f034102d608281090065023679291f52119022e4cf800880430084004401d803a02cc0af407f84b60d8a016c07f2075008e2b88655005a02d4062808d0176008c04580d90e4e00cc243813081b315c49e780b50caa000c01480bd004601b402680bb01b2022c27f802d018a02342df851901b9022e05a8655000600a4011802d0ae20314046808b2a6e03764af8014804702d42b88677029a018c01185cc81b302f400e810b285e013205dc02d0ae202d4062808d01b64ecc33b814d0006279c03180bb0046250c13480dd12be036206ec06301b649fc51181e30ecd03661688009133e426c350909e817700b42b880b5018a023405e8655000600a433b814d279e01b40268107017613fc18d80d90a3217e400a40d98636319c00a871b00c60054393819504d224140ba8008817700b42b880b5018a023432a80030052022c2a595370e360052046c655000600a433b814d13ce10ac213918700da022c00580730a7e10840ca818f067a023205bc26908d21eca05ac5710006279c6e680b4814f030c1ea80a70362030a05ac0b7016a08e205bc1f3257d02d62b8895e815346cc205807d081a171c1fc829e814f13f483d409b81ca026c78684331e21029600192d7127203ea051c1bd07d102868fa8f1a8137039420182cb20e9026635581c68117047408d84d880bf047402f40878e4e035a017c1c3013203ea00bc00b081a047402f815b014600cc00b91772a3e05340d6802f0356022c6ce8574805f047402f8087002e056c051803301520694017951f035a053405c8199001610340ca897b01361b0c98c808a81370f1c01883bc81170c440df8530808f00cc08e805f010e011c8c3814d039202ec03881af0a620c42043c0030115011e0238033023a017c4bd8003230e1744038809b02ae14f404380a50236059c05380a101e62dac0e8819d009902864a480f701420132053c003181a03644a480550099011e019811d00be000c023408782ae00cc03980370006021c023d177230e171c03881ef03d6011c07986fb03661cea043c11d230e171c038840b062202940438311035214c2043c1bf010d02960018dca8137026c01980370006028c04f91bd0622461c31881ed011a01146bb824d014a07f439d40a58ae2021a04dc15b0146027ca8f4093813e00dc01980a3032a024c19e84270ba2174c214800b002e000c1738d6f028606940cc80b9029a00bc09b809b022a048c23a409f806e00cc0518195013e0c44001812d026605ac2148d6f05ce0fdcabf804b02ba07941218bb6813f46f40b58d82812700cc01b800301f603f4340806f01320f341e4408d8aa6050c08e81070a91) (q (ReplayFast.packedGroup 6 0x1a52018c0050395005600280b9018e05a400a402d849a4cfc1a34029842e08aa00ac98925490046172801127720ab4161401185c60b941c693b8801b05f40c18f908017001400680110152046c0668115001626ac021840f0002000c10640118016004496c8001001a0014001801524da00a484a8099205100a600080050016004496c801501be08c4006926d005212e48594029800a000c9a990330d4e42d200ac00300020014006800b0086080c0d380f901ae004496c803700c6007c00a808b212a40a4355909a802b002c01b801f000a035c0318571041e004496c8001001a05343fd921d1b3e0b24067400180020052011c009003d00560058011002a34ec0058037003e004400280d700c61c6c393829b0042002c00892d7000a000c15386a307f50056006800b04ce2e3400a8565253e001400dc72101ad0056006800b036e2e32009c4f32ad90046005800d023a00440db807c8023001409c400b800a000c07d800d000a07cc08c801100160a7c97581f90396035c00187270e42063494f801f10360382008c11b01024e32006c0050006003406b81cb0022026c07d8119014a002c08e80810e361c9c2a4881b0b7d004600280d7001a000c00980df039a008c2428015047e004408b86a90452040431191b100c61c9c12682450786303a00ac00504da0032009c005001a00549438012801b001411c8015000600348198f6d21664e84014400d800a1a0400a800d005a037c06b81cd003500b67b9843f1ecd0056002801501ad006e0118098802b00540028239001602e408d8081003600dc00f800500c6029a00ac01b250e0052015c00501ad00560158015097241d200ac005005a46c4015801500b610cc119803b01ae1c8438d87270316428c0428244805b00ac06a86270c460b12015c005005600b43138623212a130485b402d80560014001903320f6006c01b801f002a46c47f2802d212a1cf430e82ff216a035c0e5871b0046018c02080c7011500b60159287003500ae002801b047210ac0028003206642cc31680298d4242da00dc0d50035005e0028086802b001400a8995002a005c21f802922ee4032014c0d5002a4a1c00dc00504e9005e00a91771ffd005600280030472026c11f8037002e00547ff92c10c524d3c7ee92cf007a045c0f08010802b005c002809b006e000c11c843320064b04314934f0c824b3c01e803f0bf6282c25682270029005e002809b006e000c11c907b200e4b04314934f04661904967803d007e24bc2fd8a0b095a0056293812480273d9c7b584331ed900467a18f3b08663cfa006c003207610fc810400b800a000c066811d03010016008811b00260424001800500160b9c9f2805f023a13cc92689f9248d002e002810500162e34001894312ca002c0848105000a010c20780490021002e0028013020a0424001800b004600dc00f800d008e043a006c00b02120054000800c802b001401b80e70022042400180670e4202546bb8526801b0044002800b001a1c9c01b801f017a039c001828503ba05c43908527001f34ec180400d817a13cc38680fe8017000c0058053020a042405780030212002c006800501ce003c87281d50d42424a007c06d21c1003685490b10d4240c2005c00b0022001408280e900e207748bd400b800a039c006800b02120002006c655002214040098003009a3d3c8258f7d211a025c114848b006a17bc0fd80b08017195402a400580260414084800301e60054002800b012222dc01180288017004400981050212000c00d82e7129217444c08016800b005400180050bfa180c4b24005802a000c00881050212319c207800d000a50bc10095750e422592002c01300060424082840f001600146338011002e16fc18d800f066e01da007c1050212319c00880130006103c0058005001e005c0b2831a802b004c00180f300220414084802b0c9e000405a801f002a00b4633840f0016001400b8487122100b6082864f0022046c0848409115237cc6cd8115033600c200ac02b0212000400a4011821200b4000802d02120414057802d006601540168109020a0044205801300b200a401b801f0e4e00a4120817f00e61a7414d80651f4901ce0bc83a51f9e019601f810302be474202cc02d02120414008840b000602443938037202e007c01b800302f205fc7d68f8d00ca00fc90d805123a101560018053a08a03c486a40338026000c943935901e500b6019802d000600ac4b24033805a042408280110816004c001810f00660b4400f80ab008f25940298047009644fc07a4053821a07f434a402d820a01c400d8109020a004420580530046015401690e080ab042408280110816000c026802300e2014c00d81d50d420152029c1052336012c041404d821200e402680e9062101363538109000600ac167403980062592008c003002222a4026803900a6171c084805921c2437c24f801b005b00b485480e700db13047be405980060044454804d0072014c2e3810900b21a84828849f0036075202cc003002222a4026803900a6171c08490e3093e006c02ad09321ca42c2029c0530d321a9c8294053a1c21a748254039809a004c00185f90bf6282c11180390bf2013408480030026282c2ff85fd020a3fd48488f5320a20894092404d802222a42e38013020a042400180230036) (ReplayFast.packedGroup 5 0x3e7a00bc017000a002c22e829f005600cc01181cb008200d40088003005a06442b880210b9a0a9c03a8d3b243e0522016c017001600140304023800a00dc0198017053e0044001814d005e093407580df0396010401681fd04260a041238022805b001400b829f000600dc017824d01be053401d800b08ba00d434a802c805f012c0a6800b000a005c14f845d006a000c301803d01be03248cd802f005b00b403f403d806e0014001803d042621da01ec003029a00ac12483cb0085008e1538022806f00ec019800b000a005c14f802b0112270422e800d006e4b246ca83db0c1633741668051026a00fc01e81db078e010e00885cc807f001406481cb0a4a285201ed2c9059a337430582d3000a000c02786fb095e093c34a816106ca18dc3ca802c8077036c0154039800a3c5201bc00b000a06740cd83971a990036002800d00f2005c14f400d8022007c0c18005006e3edc03c8005000603ec07e881b001900de0bb80358022007a019c71d005500b60058003000a03ec22c80f9005a002c001800501f6569422c8071007100be00281cb0016000c07d8089050a4994123803308ba00bc03a4033a45201742a4402f80060a1401586030ae201c49e7802f1ced00c607a804b008900be14283b70de900b62538074804f1134021801101290056338811f0ce900460918003000a00dc00581c3005a03ec06b802f00221a0414f845500de009c0188015067a0cdc38e803314da055c0f440338246001406b8571176e00b419b833d006e000c07d800b0386004414f868108aa00c400a821c8063002c0018005002200dc01780fb053e01bc0e580d7005a0f343918204805b000c0f3800a801300140944001802209a4004928d00020644002801b01ae1c9c01680b902d2028c8338179030600a47e78d3b1e3100b6002801104d200040c880a301dd00a60bf8003074a3e341e183e880370014379401380260102008c001000a000c04381e6801300040e086950012006c0a68623000218fc3a180050006035c08c80fb0e4e030413f8d9b03ce382c33640098c4606ec3b2800103820014001808f00561c6c390872700521a3c34a82170396000422980df0112000c020800904d603ac0659182801300140008453006e0224134814d0322004469d800904d20e8c15340298c460934016826b00521a4200dc001000a046c018803308b2006c29040338002001431181bb0eca00c4019845f080206440e0800300561c84393820503ce00d4093800500061b2c34a403584d2046c0a6800518da0e8c2784033823600040e080050006188c22593070a42085412c85e10e4203ac10b81d90daa))) (q (ReplayFast.packedGroup 4 0x4c209800108b9004e0058089000a00240e580d7000602cc006814d0632201c10280450e4600a48334003801a001c002800b001202e40b48019000603f407c8149011e074c08a8173000222a46cf841308b900360038009029a031c65181a3243a0732004c0090085001e0068011000a000c00a801f01ae1c9c09080130f66001c3518798800f004400f800d0026001a00ac0090006001400680fd0016004400f8015023a082c0b4813903a61a0422a83a30062129450440158006001400680fb053e4a942e385d100ea01ec00a8020801b002c0c88011002e00342e6800b029a003c0638068801f006c33b400d8022007c005801708a6003400281c508b200ac10383a30172074c0b481150e4e1c8438d819f003a0e5c15a89690ca60d4c10d800f0049005e00d802d0046002c04491690ba2171c00281c5004e000c00b8074805b0044002811d03a600242e64023805a008c00684b7001a000c355903e805b008c006869f213d008e0068003004640ac35190a68047003425b90ca80330014001801900d500860028003029d005e33881b50ce5004e002800301f6015c07e400d800a00347e48005006a005c0bc905c801b005c01a8005001a004c010905c8027002c047808900220014911811d03a60b04009400d801a00e2010c00502fe) (q (ReplayFast.packedGroup 1 0x40068009029a003a000c00b032200340038005001202e40b480190006000414f4003800e0014004800b03a604544548003017e003405c81690032) (ReplayFast.packedGroup 0 0x11003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38043 : (runProg 6 (evenMask 217) (s38043,get4 s38043 0) p38043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h44 h56 h64 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7593,(R u1 Z3 1)⟩,⟨(R Z983 u84 84),Z4618,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,Z5442,Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3823,(R Z7747 u64 64),(R Z165 u20 20)⟩,⟨Z1195,Z4977,Z1195,Z1195⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨(R u56 Z2792 56),(R (R Z6542 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4134,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1393,Z5104,Z1393,Z1393⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z6813,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z579,Z4367,Z579,Z579⟩,⟨(R u29 Z1509 29),(R (R Z5331 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3297 124),(R Z7166 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7645 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨Z1799,Z5468,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R (R Z7779 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5002,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1963,Z5612,Z1963,Z1963⟩,⟨(R u56 Z2847 56),(R (R Z6576 u44 44) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,Z4171,Z489,Z489⟩,⟨Z1416,Z5126,Z1416,Z1416⟩,⟨(R Z2183 u108 108),Z5800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4443,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5353 u20 20) u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2365 109),Z6132,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3341,(R (R Z7272 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R (R Z7670 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1136,Z4916,Z1136,Z1136⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨(R (R Z2677 u84 84) u120 120),Z6456,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4058 u20 20) u84 84),Z7804,(R u72 Z285 72)⟩,⟨Z1321,Z5041,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z5661,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z6616,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z509,(R (R Z4270 u20 20) u84 84),Z509,Z509⟩,⟨(R Z1460 u84 84),Z5152,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7004,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4511,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u16 Z1618 16),(R (R Z5377 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2492 49),Z6192,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,(R (R Z7355 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7708,(R u1 Z104 1)⟩,⟨Z1165,Z4953,Z1165,Z1165⟩,⟨Z1867,Z5540,Z1867,Z1867⟩,⟨Z2754,Z6494,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z382 72),Z4095,(R Z7839 u64 64),(R u72 Z382 72)⟩,⟨Z1355,(R (R Z5083 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2067,Z5715,Z2067,Z2067⟩,⟨(R u124 Z2986 124),Z6658,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6034,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z7111 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),Z4547,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6260,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R (R Z7532 u44 44) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7607,(R u1 Z18 1)⟩,⟨Z988,Z4652,Z988,Z988⟩,⟨Z1758,Z5449,Z1758,Z1758⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3830,(R (R Z7751 u44 44) u108 108),(R u72 Z174 72)⟩,⟨Z1199,Z4981,Z1199,Z1199⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨(R u39 Z2807 39),Z6548,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨Z2156,Z5759,Z2156,Z2156⟩,⟨(R u124 Z3035 124),Z6835,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z599,Z4386,Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,(R Z7187 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z7653 u44 44) u108 108),Z35⟩,⟨Z1111,Z4731,Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5475,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3880,(R Z7786 u64 64),Z256⟩,⟨(R u29 Z1261 29),Z5007,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5620,Z1971,Z1971⟩,⟨(R u56 Z2856 56),Z6584,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z496,Z4186,Z496,Z496⟩,⟨(R (R Z1438 u20 20) u60 60),Z5133,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6877 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4451,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6140,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7674,(R u65 Z68 65)⟩,⟨Z1142,(R (R Z4938 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1845,Z5520,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z6464,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4070,(R (R Z7818 u44 44) u108 108),(R u72 Z289 72)⟩,⟨Z1330,Z5049,Z1330,Z1330⟩,⟨(R (R u39 Z2002 39) u47 47),Z5673,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2946,(R (R Z6634 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4278 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1477 29),Z5159,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2238 u108 108),Z5994,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3179 u64 64),(R (R Z7016 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4518,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1641,(R (R Z5385 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u113 Z2507 113),(R (R Z6206 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R (R Z7370 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7714 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1172,Z4959,Z1172,Z1172⟩,⟨Z1871,Z5546,Z1871,Z1871⟩,⟨Z2777,(R (R Z6508 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z389 72),Z4103,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1359,Z5089,Z1359,Z1359⟩,⟨(R (R Z2077 u103 103) u120 120),Z5720,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2992,Z6676,Z2992,Z2992⟩⟩,⟨⟨Z562,Z4326,Z562,Z562⟩,⟨(R u93 Z1497 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3237 u47 47),Z7133,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z930 u84 84),Z4552,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6270,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R (R Z7547 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7614 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),Z4671,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,Z3854,(R Z7762 u64 64),Z182⟩,⟨(R u56 Z1205 56),Z4986,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1947,Z5601,Z1947,Z1947⟩,⟨(R Z2835 u120 120),Z6556,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,⟨Z1407,Z5115,Z1407,Z1407⟩,⟨(R Z2160 u44 44),Z5773,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3044,(R (R Z6849 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4422,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6106,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7240,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R Z7659 u64 64),(R u1 Z40 1)⟩,⟨Z1122,Z4907,Z1122,Z1122⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3884,(R Z7793 u64 64),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),Z5016,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5633,Z1975,Z1975⟩,⟨(R (R u56 Z2864 56) u64 64),Z6596,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4256 u20 20) u84 84),Z500,Z500⟩,⟨(R u124 Z1443 124),Z5139,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2205,Z5845,Z2205,Z2205⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6950,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z722,Z4467,Z722,Z722⟩,⟨(R u93 Z1580 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,Z6148,Z2475,Z2475⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7681 u64 64),Z88⟩,⟨Z1146,(R (R Z4942 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨(R u113 Z2726 113),Z6472,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,Z4079,(R (R Z7824 u44 44) u108 108),Z293⟩,⟨Z1342,(R (R Z5074 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5679,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2970 u60 60),(R (R Z6642 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4295 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1485 93),Z5173,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7027,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4528,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1653 u80 80),(R (R Z5398 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3470,(R (R Z7379 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7726 u64 64),(R u65 Z128 65)⟩,⟨Z1179,Z4965,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5553,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2781 u120 120),Z6528,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z398 72),Z4116,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1369,Z5093,Z1369,Z1369⟩,⟨(R u45 Z2090 45),Z5733,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3018,(R (R Z6757 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z566 16),Z4335,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,Z7148,Z3259,Z3259⟩⟩,⟨⟨Z936,Z4595,Z936,Z936⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,Z7557,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z7638,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4687,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1771 39),Z5463,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2587 49),Z6410,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7772,(R u65 Z221 65)⟩,⟨Z1229,Z4993,Z1229,Z1229⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨(R u56 Z2841 56),Z6570,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z478,Z4163,Z478,Z478⟩,⟨Z1411,Z5120,Z1411,Z1411⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨(R u124 Z3082 124),(R (R Z6864 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4430,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,(R (R Z5347 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u109 Z2361 109),Z6122,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z7253,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7663,(R u1 Z44 1)⟩,⟨Z1131,Z4911,Z1131,Z1131⟩,⟨Z1824,Z5497,Z1824,Z1824⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨Z281,Z3970,(R (R Z7800 u44 44) u108 108),Z281⟩,⟨Z1307,Z5028,Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z5653,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2907 49),Z6606,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z504,(R (R Z4263 u20 20) u84 84),Z504,Z504⟩,⟨Z1451,Z5146,Z1451,Z1451⟩,⟨(R (R Z2212 u44 44) u47 47),Z5868,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6975 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4487,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6164,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3427,(R (R Z7346 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R Z7698 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z4947 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1860,Z5533,Z1860,Z1860⟩,⟨(R u56 Z2746 56),Z6480,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4086,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u72 Z329 72)⟩,⟨Z1349,(R (R Z5078 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2041,Z5708,Z2041,Z2041⟩,⟨Z2979,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z546,(R (R Z4310 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1489 93),Z5181,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6008,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3206,Z7083,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4534,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z5410 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6240,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7503,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7740 u64 64),Z141⟩,⟨Z1183,Z4970,Z1183,Z1183⟩,⟨(R u109 Z1917 109),Z5567,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,Z6535,Z2785,Z2785⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4128 u20 20) u84 84),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1386,Z5100,Z1386,Z1386⟩,⟨(R u109 Z2121 109),Z5741,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),(R (R Z6772 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4351,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z6074 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u124 Z3291 124),(R (R Z7156 u44 44) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4603,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6360,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3543,Z7570,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z7598 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z984 u84 84),Z4619,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3826,(R (R Z7748 u44 44) u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨Z1196,Z4978,Z1196,Z1196⟩,⟨Z1934,Z5586,Z1934,Z1934⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6543 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5105,Z1394,Z1394⟩,⟨Z2144,Z5754,Z2144,Z2144⟩,⟨(R u124 Z3032 124),(R (R Z6822 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4368,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1510 29),(R (R Z5333 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3300,Z7177,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7647,(R u65 Z31 65)⟩,⟨Z1101,Z4703,Z1101,Z1101⟩,⟨Z1800,Z5471,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R (R Z7780 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨Z1966,Z5616,Z1966,Z1966⟩,⟨(R u56 Z2850 56),Z6578,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z491,Z4172,Z491,Z491⟩,⟨Z1419,Z5127,Z1419,Z1419⟩,⟨(R Z2184 u108 108),Z5801,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3091 124),Z6869,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4446,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1557 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R (R Z7273 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R (R Z7671 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1137,Z4919,Z1137,Z1137⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨Z2681,Z6458,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4060 u20 20) u84 84),Z7808,(R u72 Z286 72)⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨(R (R u39 Z1998 39) u47 47),Z5663,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2934 113),Z6618,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,(R (R Z4272 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1469 29),Z5155,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7009 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z789 16),Z4514,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1623 16),(R (R Z5380 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2497 49),Z6194,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,Z7357,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7711 u64 64),(R u65 Z115 65)⟩,⟨Z1167,Z4954,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5541,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,Z6498,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z383 72),Z4099,(R Z7845 u64 64),(R u72 Z383 72)⟩,⟨Z1356,(R (R Z5086 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u72 Z2069 72),Z5716,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2987 124),Z6660,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4319,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1494 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6038,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7113,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4548,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6262,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,Z7534,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,Z7608,(R u65 Z19 65)⟩,⟨Z1042,Z4655,Z1042,Z1042⟩,⟨Z1759,Z5452,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3843,(R (R (R Z7753 u44 44) u64 64) u108 108),Z176⟩,⟨Z1200,Z4982,Z1200,Z1200⟩,⟨Z1943,Z5597,Z1943,Z1943⟩,⟨Z2828,Z6550,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5110,Z1403,Z1403⟩,⟨(R Z2157 u44 44),Z5760,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3037,(R Z6838 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R u93 Z1530 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3309 124),Z7203,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7654,(R u1 Z36 1)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z5476,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3881,Z7787,Z265⟩,⟨(R u93 Z1281 93),Z5010,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨(R u56 Z2859 56),Z6586,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z497,Z4187,Z497,Z497⟩,⟨(R (R Z1439 u20 20) u60 60),Z5136,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2188 u108 108),Z5810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3100 124),(R Z6880 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4462,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5361 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,(R (R Z6142 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7677 u64 64),(R u65 Z69 65)⟩,⟨Z1143,(R (R Z4939 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z4074,(R (R Z7819 u44 44) u108 108),Z290⟩,⟨Z1332,Z5050,Z1332,Z1332⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨Z2952,(R (R Z6636 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4280 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1481 29),Z5160,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2239 u108 108),Z5996,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3180 u64 64),(R (R Z7017 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4519,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1645,(R (R Z5388 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7372,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R Z7716 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1173,Z4960,Z1173,Z1173⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5549,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,Z6516,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z391 72),Z4104,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1360,Z5090,Z1360,Z1360⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R Z563 u79 79),Z4327,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6054,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,(R (R Z7138 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R Z931 u84 84),Z4556,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6278,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3530,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4672,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z6398 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3855,(R Z7765 u64 64),(R u72 Z185 72)⟩,⟨(R u56 Z1210 56),Z4989,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1948,Z5602,Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),Z6558,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,⟨Z1408,Z5116,Z1408,Z1408⟩,⟨Z2161,Z5777,Z2161,Z2161⟩,⟨Z3051,(R Z6855 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z615 u108 108),Z4426,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3323,(R (R Z7241 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7660 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1124,Z4908,Z1124,Z1124⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3885,(R (R Z7797 u44 44) u108 108),(R u72 Z275 72)⟩,⟨(R u93 Z1293 93),Z5022,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5641,Z1976,Z1976⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6600 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z501,(R (R Z4258 u20 20) u84 84),Z501,Z501⟩,⟨Z1445,Z5141,Z1445,Z1445⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6952 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4470,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u108 108),Z6150,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3376,Z7341,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7684 u64 64),(R u1 Z89 1)⟩,⟨Z1147,(R (R Z4943 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨Z2731,Z6474,Z2731,Z2731⟩⟩,⟨⟨Z298,Z4080,(R (R Z7825 u44 44) u108 108),Z298⟩,⟨Z1344,(R (R Z5075 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u39 Z2035 39),Z5693,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2973 124),(R (R Z6644 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z536,(R (R Z4296 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1486 93),Z5176,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R (R Z6003 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,(R Z7030 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4530,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1654,(R (R Z5403 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u113 Z2512 113),Z6226,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3471,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z7729 u64 64),(R u65 Z129 65)⟩,⟨Z1180,Z4966,Z1180,Z1180⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5554,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2782 u120 120),(R Z6530 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4118,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1370,Z5095,Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z5736,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3019,Z6759,Z3019,Z3019⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨(R u29 Z1502 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R (R Z7152 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z953,Z4599,Z953,Z953⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,Z7558,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,Z7641,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4688,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1782 39),Z5464,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2588 49),Z6414,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R (R Z7776 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u72 Z1230 72),Z4997,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨(R u56 Z2843 56),Z6572,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z480,Z4166,Z480,Z480⟩,⟨Z1412,Z5121,Z1412,Z1412⟩,⟨Z2179,Z5788,Z2179,Z2179⟩,⟨(R u124 Z3083 124),(R (R Z6865 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5350 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z6124,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R (R Z7258 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R (R Z7667 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1132,Z4912,Z1132,Z1132⟩,⟨Z1825,Z5498,Z1825,Z1825⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6446 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z282,Z4050,(R (R Z7801 u44 44) u108 108),Z282⟩,⟨Z1309,Z5036,Z1309,Z1309⟩,⟨(R u39 Z1987 39),Z5654,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),Z6608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,(R (R Z4266 u20 20) u84 84),Z506,Z506⟩,⟨(R u124 Z1452 124),Z5147,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2229,Z5899,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6994 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4494,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1594 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6178,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3451,Z7347,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7704 u64 64),(R u1 Z100 1)⟩,⟨Z1155,(R (R Z4950 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1863,Z5535,Z1863,Z1863⟩,⟨(R u56 Z2748 56),Z6484,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4087,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u72 Z332 72)⟩,⟨Z1350,(R (R Z5079 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u56 Z2042 56),Z5710,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2983 124),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z547,(R (R Z4312 u20 20) u84 84),Z547,Z547⟩,⟨(R u93 Z1490 93),Z5182,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,Z7091,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4535,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1658 u80 80),(R (R Z5411 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R (R Z7505 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3794,(R (R Z7741 u44 44) u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨Z1187,Z4972,Z1187,Z1187⟩,⟨(R Z1920 u103 103),Z5575,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2786 u120 120),Z6536,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4130,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5742,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),Z6774,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z573,Z4352,Z573,Z573⟩,⟨(R u29 Z1506 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3293,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z960 u20 20),Z4614,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,Z5437,Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,Z7573,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,Z7601,(R u1 Z8 1)⟩,⟨(R Z985 u84 84),Z4620,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6378,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3827,(R (R Z7749 u44 44) u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨Z1197,Z4979,Z1197,Z1197⟩,⟨Z1936,Z5589,Z1936,Z1936⟩,⟨(R u56 Z2796 56),(R (R Z6544 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5106,Z1395,Z1395⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨(R u124 Z3033 124),Z6824,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z593,Z4370,Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3302 124),(R (R Z7181 u44 44) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7648,(R u65 Z32 65)⟩,⟨Z1107,Z4706,Z1107,Z1107⟩,⟨Z1811,Z5472,Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3878,(R (R (R Z7781 u44 44) u64 64) u108 108),Z244⟩,⟨(R u29 Z1255 29),Z5005,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5618,Z1967,Z1967⟩,⟨(R u56 Z2852 56),Z6580,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z492,Z4183,Z492,Z492⟩,⟨Z1425,Z5128,Z1425,Z1425⟩,⟨(R Z2185 u108 108),Z5805,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),(R Z6873 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z714,Z4447,Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5356 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6136,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,(R (R Z7274 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u65 Z66 65)⟩,⟨Z1139,Z4920,Z1139,Z1139⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨(R u49 Z2687 49),Z6460,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4062,(R Z7811 u64 64),(R u72 Z287 72)⟩,⟨Z1323,Z5045,Z1323,Z1323⟩,⟨(R (R u39 Z1999 39) u47 47),Z5667,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2939 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z511,(R (R Z4274 u20 20) u84 84),Z511,Z511⟩,⟨(R u29 Z1473 29),Z5156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u108 108),Z5990,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7011,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z790 16),Z4515,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1628 u64 64),(R (R Z5381 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),Z6198,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R (R Z7363 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R Z7712 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1170,Z4955,Z1170,Z1170⟩,⟨(R Z1869 u108 108),Z5542,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z385 72),Z4100,(R Z7847 u64 64),(R u72 Z385 72)⟩,⟨Z1357,(R (R Z5087 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u72 Z2071 72),Z5718,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2988 124),Z6666,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4323,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1495 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6046,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7114,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z6266 u44 44) u108 108),Z2522,Z2522⟩,⟨Z3505,(R (R Z7539 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R (R Z7612 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5454,Z1760,Z1760⟩,⟨Z2574,Z6388,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z178 72),Z3848,(R Z7758 u64 64),(R u72 Z178 72)⟩,⟨Z1201,Z4984,Z1201,Z1201⟩,⟨Z1945,Z5598,Z1945,Z1945⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨Z1405,Z5113,Z1405,Z1405⟩,⟨(R Z2158 u44 44),Z5768,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3041,(R (R Z6841 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z612 u80 80),Z4414,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R Z6098 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3314 u120 120),(R (R Z7231 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7655,(R u1 Z38 1)⟩,⟨Z1117,(R (R Z4905 u20 20) u84 84),Z1117,Z1117⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3882,(R Z7790 u64 64),Z267⟩,⟨(R u93 Z1286 93),Z5011,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5624,Z1973,Z1973⟩,⟨(R (R u56 Z2861 56) u64 64),Z6588,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z498,Z4188,Z498,Z498⟩,⟨Z1440,Z5137,Z1440,Z1440⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6896,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4463,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6144 u44 44) u108 108),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3359,(R (R Z7336 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7678,(R u65 Z70 65)⟩,⟨Z1144,(R (R Z4940 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1848,Z5522,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,Z4075,(R (R (R Z7822 u44 44) u64 64) u108 108),Z291⟩,⟨Z1335,Z5056,Z1335,Z1335⟩,⟨(R u39 Z2031 39),Z5675,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2965,(R (R Z6638 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z522,(R (R Z4293 u20 20) u84 84),Z522,Z522⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5163,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2240 u108 108),Z5998,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3181 u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1647,(R (R Z5389 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R (R Z7377 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u65 Z126 65)⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨(R u45 Z1879 45),Z5550,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,Z6520,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z392 72),Z4114,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1362,Z5091,Z1362,Z1362⟩,⟨(R u45 Z2084 45),Z5724,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6694,Z2999,Z2999⟩⟩,⟨⟨(R Z564 u79 79),Z4328,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1499 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,(R (R Z7145 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z932 u84 84),Z4583,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3531,Z7552,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z7618,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4675,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6402,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,(R (R Z7769 u44 44) u108 108),(R Z191 u84 84)⟩,⟨(R u56 Z1216 56),Z4990,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨(R (R Z2837 u103 103) u120 120),Z6560,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨Z1409,Z5117,Z1409,Z1409⟩,⟨(R Z2162 u44 44),Z5778,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3079 124),(R (R Z6856 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4427,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,(R Z7247 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,Z7661,(R u1 Z42 1)⟩,⟨Z1125,Z4909,Z1125,Z1125⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3886,(R (R Z7798 u44 44) u108 108),(R u72 Z276 72)⟩,⟨(R u93 Z1299 93),Z5023,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1981 39),Z5645,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2893,(R (R Z6602 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z502,(R (R Z4260 u20 20) u84 84),Z502,Z502⟩,⟨(R u124 Z1446 124),Z5142,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5852,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3105,Z6973,Z3105,Z3105⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4471,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1583 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6154,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3403,(R Z7342 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,(R (R Z7690 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1148,(R (R Z4945 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1856,Z5530,Z1856,Z1856⟩,⟨Z2734,Z6476,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4082,(R (R (R Z7826 u44 44) u64 64) u108 108),Z300⟩,⟨Z1347,(R (R Z5076 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5696,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2975 124),(R (R Z6646 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z541,(R (R Z4306 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1487 93),Z5177,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R (R Z6004 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3198,(R (R Z7061 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4531,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5406 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6228,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7383,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7734 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1181,Z4967,Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z5557,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z6532 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4119,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1380,Z5096,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5737,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3020 u60 60),(R Z6763 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z568,Z4347,Z568,Z568⟩,⟨(R u29 Z1503 29),(R (R Z5325 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6068,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R (R Z7153 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z954,Z4600,Z954,Z954⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨(R u49 Z2531 49),Z6356,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,(R Z7560 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z4691,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1783 39),Z5466,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2589 49),Z6416,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7777 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u72 Z1235 72),Z5000,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨(R u56 Z2844 56),(R (R Z6574 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,⟨Z1413,Z5122,Z1413,Z1413⟩,⟨Z2180,Z5796,Z2180,Z2180⟩,⟨(R u124 Z3085 124),(R (R Z6866 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4435,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z7260,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R (R Z7668 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1133,Z4914,Z1133,Z1133⟩,⟨Z1828,Z5501,Z1828,Z1828⟩,⟨(R u124 Z2662 124),Z6452,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z283,Z4051,(R (R (R Z7802 u44 44) u64 64) u108 108),Z283⟩,⟨Z1311,Z5037,Z1311,Z1311⟩,⟨(R u39 Z1990 39),Z5656,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2927 113),Z6612,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z507,(R (R Z4267 u20 20) u84 84),Z507,Z507⟩,⟨(R u124 Z1455 124),Z5148,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2230,Z5915,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6997,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4506,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1604 u79 79),(R (R Z5375 u20 20) u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6180,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3452,Z7349,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R (R Z7705 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z4951 u20 20) u84 84),Z1158,Z1158⟩,⟨(R Z1865 u108 108),Z5536,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2749 56),Z6486,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4088,Z7833,(R (R Z352 u79 79) u103 103)⟩,⟨Z1353,(R (R Z5081 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u56 Z2044 56),Z5711,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2984 124),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨(R u93 Z1491 93),Z5185,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,Z7099,Z3208,Z3208⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨Z1659,(R (R Z5417 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6246,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7524 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3799,Z7743,(R Z163 u8 8)⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨Z2787,Z6538,Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4131,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1390,Z5102,Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z5745,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3029 124),Z6775,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4362,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6078,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R Z7162 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z979,Z4615,Z979,Z979⟩,⟨Z1749,Z5438,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6366,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z7576,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R Z7605 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R Z986 u84 84),Z4651,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5445,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6382,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3829,(R (R Z7750 u44 44) u108 108),(R u72 Z172 72)⟩,⟨Z1198,Z4980,Z1198,Z1198⟩,⟨Z1937,Z5592,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6546,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5108,Z1400,Z1400⟩,⟨Z2146,Z5756,Z2146,Z2146⟩,⟨(R u124 Z3034 124),(R (R Z6832 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z594,Z4379,Z594,Z594⟩,⟨(R u93 Z1528 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z6088,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3303 124),Z7183,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7651 u64 64),(R u65 Z34 65)⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5474,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3879,Z7783,Z247⟩,⟨(R u29 Z1260 29),Z5006,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨(R u56 Z2853 56),Z6582,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z495,Z4184,Z495,Z495⟩,⟨(R (R Z1437 u20 20) u60 60),Z5129,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2186 u108 108),Z5806,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3096 124),Z6874,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z715,Z4450,Z715,Z715⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5357 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2420 109),Z6138,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,Z7284,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7673,(R u65 Z67 65)⟩,⟨Z1140,(R (R Z4937 u20 20) u84 84),Z1140,Z1140⟩,⟨(R Z1840 u44 44),Z5516,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2705,Z6462,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z288 72),Z4066,(R Z7814 u64 64),(R u72 Z288 72)⟩,⟨Z1327,Z5046,Z1327,Z1327⟩,⟨(R (R u39 Z2001 39) u47 47),Z5671,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,(R (R Z6632 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z512,(R (R Z4276 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1474 29),Z5158,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u108 108),Z5992,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z793 16),Z4516,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1639,(R (R Z5384 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7368,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7713 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1171,Z4957,Z1171,Z1171⟩,⟨(R Z1870 u108 108),Z5544,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,(R (R Z6506 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z386 72),Z4102,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1358,Z5088,Z1358,Z1358⟩,⟨(R u72 Z2074 72),Z5719,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2990,Z6674,Z2990,Z2990⟩⟩,⟨⟨(R Z561 u79 79),Z4325,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1496 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6048,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7130 u44 44) u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z927,Z4551,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,(R (R Z7546 u44 44) u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R (R Z7613 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u29 Z1056 29),Z4670,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨Z2575,Z6392,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z180 72),Z3852,Z7759,(R u72 Z180 72)⟩,⟨Z1203,Z4985,Z1203,Z1203⟩,⟨Z1946,Z5599,Z1946,Z1946⟩,⟨(R (R Z2834 u103 103) u120 120),Z6554,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,⟨Z1406,Z5114,Z1406,Z1406⟩,⟨(R Z2159 u44 44),Z5769,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3042,(R Z6847 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4419,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6102,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z7233,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7656,(R u1 Z39 1)⟩,⟨Z1119,Z4906,Z1119,Z1119⟩,⟨(R Z1817 u103 103),Z5480,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3883,Z7792,(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5632,Z1974,Z1974⟩,⟨(R (R u56 Z2862 56) u64 64),Z6594,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4254 u20 20) u84 84),Z499,Z499⟩,⟨Z1442,Z5138,Z1442,Z1442⟩,⟨Z2203,Z5842,Z2203,Z2203⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6905,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4466,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5364 u20 20) u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2469,Z6146,Z2469,Z2469⟩,⟨Z3373,Z7338,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z7679,(R u65 Z71 65)⟩,⟨Z1145,(R (R Z4941 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1850,Z5523,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6470,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4078,(R (R Z7823 u44 44) u108 108),Z292⟩,⟨Z1341,(R (R Z5073 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z5678,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2967 u60 60),(R (R Z6640 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4294 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1484 93),Z5164,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨(R Z3182 u64 64),(R Z7026 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1650,(R (R Z5397 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,(R (R Z7378 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7724,(R u65 Z127 65)⟩,⟨Z1177,Z4964,Z1177,Z1177⟩,⟨(R u45 Z1880 45),Z5552,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2780,Z6524,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z395 72),Z4115,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1368,Z5092,Z1368,Z1368⟩,⟨(R u45 Z2089 45),Z5732,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3015,Z6753,Z3015,Z3015⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨Z1500,(R (R Z5320 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6058,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7147,Z3258,Z3258⟩⟩,⟨⟨(R Z933 u84 84),Z4587,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6288,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,Z7553,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7636 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4676,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1770 39),Z5462,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6404,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7771,(R u1 Z195 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4991,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6566 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4162,Z475,Z475⟩,⟨Z1410,Z5118,Z1410,Z1410⟩,⟨Z2170,Z5781,Z2170,Z2170⟩,⟨(R u124 Z3080 124),(R (R Z6863 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4428,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1536 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),Z6120,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3326,(R (R Z7250 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z7662,(R u1 Z43 1)⟩,⟨Z1128,Z4910,Z1128,Z1128⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2626,Z6442,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z277 72),Z3950,(R (R Z7799 u44 44) u108 108),(R u72 Z277 72)⟩,⟨Z1304,Z5027,Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z5646,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R (R Z4262 u20 20) u84 84),Z503,Z503⟩,⟨(R u124 Z1449 124),Z5143,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5862,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6974,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4479,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6156,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3413,Z7345,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7693,(R u1 Z91 1)⟩,⟨Z1149,(R (R Z4946 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1857,Z5532,Z1857,Z1857⟩,⟨(R u56 Z2736 56),Z6478,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4083,(R (R Z7828 u44 44) u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1348,(R (R Z5077 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5701,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2976 124),(R (R Z6648 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z542,(R (R Z4308 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1488 93),Z5178,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2309 45),Z6006,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3205,Z7064,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4532,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5407 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6238,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7391 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7737,Z139⟩,⟨Z1182,Z4968,Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z5558,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),Z6534,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4126 u20 20) u84 84),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1383,Z5097,Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z5738,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3021 u60 60),Z6768,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4350,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1504 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R (R Z7154 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3542,Z7567,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z7643,(R u65 Z29 65)⟩,⟨Z1091,Z4692,Z1091,Z1091⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6418,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7778 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u72 Z1241 72),Z5001,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1962,Z5611,Z1962,Z1962⟩,⟨(R u56 Z2846 56),(R (R Z6575 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,Z4170,Z488,Z488⟩,⟨Z1414,Z5125,Z1414,Z1414⟩,⟨Z2182,Z5797,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z6867 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z6131,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,(R (R Z7265 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R (R Z7669 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1134,Z4915,Z1134,Z1134⟩,⟨Z1830,Z5502,Z1830,Z1830⟩,⟨(R u124 Z2668 124),Z6454,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4052,Z7803,(R u72 Z284 72)⟩,⟨Z1316,Z5040,Z1316,Z1316⟩,⟨(R u39 Z1993 39),Z5658,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2928 113),Z6614,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z508,(R (R Z4269 u20 20) u84 84),Z508,Z508⟩,⟨(R u124 Z1458 124),Z5150,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2232,Z5939,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7002 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4507,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1606,(R (R Z5376 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6186,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z7352 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7707,(R u1 Z102 1)⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨(R Z1866 u108 108),Z5537,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2750 56),(R Z6490 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4094,(R Z7836 u64 64),(R u72 Z380 72)⟩,⟨Z1354,(R (R Z5082 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u56 Z2047 56),Z5712,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2985 124),Z6656,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨(R u93 Z1492 93),Z5186,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨Z901,Z4546,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6258,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7527,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3808,Z7744,(R (R Z164 u8 8) u20 20)⟩,⟨Z1194,Z4974,Z1194,Z1194⟩,⟨Z1930,Z5579,Z1930,Z1930⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6540,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨(R u124 Z3030 124),(R Z6778 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4364,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1508 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3296 124),Z7163,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z980,Z4616,Z980,Z980⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6368,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,(R (R Z7590 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38043 ok38043)
