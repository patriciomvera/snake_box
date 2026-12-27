import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 1130533258775068692) (lf 57349)) (node (lf 90673421238059478307651620) (lf 131953609588771) (lf 1153051258119880742) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 7896071241543333707806) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 117659824472142) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797112474035109892) (lf 98966986522652) (lf 108862053597232) (lf 9887797112474035109892)) (node (lf 65424633258007) (lf 139651063988302) (lf 65424633258007) (lf 65424633258007)) (node (lf 680011) (lf 7379517376979811090472) (lf 680011) (lf 680011)) (node (lf 17114783959) (lf 918839882334961728) (lf 17114783959) (lf 17114783959))) (node (node (lf 237595) (lf 878296496611885096) (lf 1099005862830047336) (lf 237595)) (node (lf 8523341871) (lf 810742501396021276) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 7896026213243641315372) (lf 1990887) (lf 1990887)) (node (lf 17249067249) (lf 138554572243022) (lf 17249067249) (lf 17249067249))) (node (node (lf 88858040197222780681601030) (lf 98967723819043) (lf 14495907852) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 9298122869240100470812) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 7527136368864564609070) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 17181138952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3506539) (lf 1044920335768289302) (lf 1204363)) (node (lf 61026184060943) (lf 107215269249088) (lf 140753461166128) (lf 61026184060943)) (node (lf 121510599237781) (lf 954849988058923038) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 138554572701820) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 1008892084880957468) (lf 1130512371275055172) (lf 14161191059)) (node (lf 499739) (lf 1144031966183538774) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 9371846801737359360040) (lf 1663131) (lf 1663131)) (node (lf 16577798361) (lf 9371900858127027437632) (lf 16577798361) (lf 16577798361))) (node (node (lf 34636696838159) (lf 107213658636328) (lf 1130538762373087342) (lf 34636696838159)) (node (lf 140750441922748) (lf 7895990175650529263644) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 7896107278036934131756) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1144046261780856928) (lf 3227907) (lf 3227907))) (node (node (lf 8486285992611741450374) (lf 963877534318641198) (lf 140753461166094) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 1080956280149180446) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 9298077843139431333934) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 14496784396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3309943) (lf 118758262923300) (lf 11074183301)) (node (lf 35737416605737) (lf 918844288233209928) (lf 1108004268877463622) (lf 35737416605737)) (node (lf 65426780905495) (lf 9371954882630858309662) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463279188) (lf 9371846809433940754486) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 954848892909928580) (lf 878297595452440606) (lf 140750642700356) (lf 954848892909928580)) (node (lf 2056371) (lf 139654084452478) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1080987067146305576) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 9371900862525073948744) (lf 2089211) (lf 2089211))) (node (node (lf 1843393) (lf 783720904101576748) (lf 90163174998024) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 7527091322972686172188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8265096202707324796972) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 10401988616) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128485) (lf 112162266251299) (lf 118757322522646) (lf 57727649128485)) (node (lf 130305886871749) (lf 6715398556030482104350) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 1144046258425413678) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342663) (lf 137999849668622) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 118758397141030) (lf 11208417415)) (node (lf 134702859460773) (lf 1008918479804039244) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068439) (lf 6715398561528040243240) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664330421) (lf 9298113876334496874550) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 954870333990141982) (lf 127557845606504) (lf 118209782145171)) (node (lf 12685058221) (lf 9297870667660967264284) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 9371729710346070769708) (lf 17248821465) (lf 17248821465)) (node (lf 69826975227967) (lf 8265105227498765598796) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 95119098552453) (lf 107213927071788) (lf 1044943972181000200) (lf 95119098552453)) (node (lf 47834057990151) (lf 900805692616146972) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 918833291707645998) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 108862053597192) (lf 3473695) (lf 3473695))) (node (node (lf 3154485291) (lf 138550546030716) (lf 1062968270321975332) (lf 3154485291)) (node (lf 1843405) (lf 1008905283181477918) (lf 1843405) (lf 1843405)) (node (lf 1957999) (lf 963875885453852736) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 17181925390) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 286727) (lf 3539297) (lf 140754333892628) (lf 286727)) (node (lf 130304812884133) (lf 1135007169977434147) (lf 1044942872669356080) (lf 130304812884133)) (node (lf 1744981) (lf 9371810767442782191646) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 139650057355342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750407) (lf 819740898585133084) (lf 127553751547952) (lf 25840603750407)) (node (lf 1107989974220161190) (lf 131955623747668) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 8264961092519480180776) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 1080976073640476736) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286299) (lf 878297596123529256) (lf 140753058881640) (lf 1286299)) (node (lf 12953575583) (lf 774704903049543708) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 9371765739143089799212) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 9298167936022699835476) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059377319) (lf 878301994572759086) (lf 747680004065902606) (lf 100617059377319)) (node (lf 119310502125765) (lf 9371954881531346681884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145129) (lf 8265006131814288850990) (lf 16175145129) (lf 16175145129)) (node (lf 3178801) (lf 85222083428364) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 1071941933532561430) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 963875879145463872) (lf 9076689904751377694788) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 1144001175227056158) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 7527136373262611120182) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 131954482839580) (lf 1044942876092203076) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 131956429316192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 9298077839840896450600) (lf 15101304989) (lf 15101304989)) (node (lf 17248887001) (lf 9371909865326282195008) (lf 17248887001) (lf 17248887001))) (node (node (lf 10551816850382935736334) (lf 1008898681950724136) (lf 91262015340552) (lf 10551816850382935736334)) (node (lf 614467) (lf 9371729701549977747484) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 918828887218683948) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 10402881544) (lf 3326211) (lf 3326211))) (node (node (lf 26940786663461) (lf 131953073610798) (lf 1153003977911222292) (lf 26940786663461)) (node (lf 1053954476615417994) (lf 810742501530239006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 1135002771931119662) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 129752774836236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1062939682415673380) (lf 1105927)) (node (lf 1369129474381414440) (lf 1008916280780783688) (lf 1062977069904658536) (lf 1369129474381414440)) (node (lf 1540295949585793046) (lf 6420241649148895789096) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16443662517) (lf 8265060179407863906358) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 107214464598046) (lf 1044943975603830854) (lf 1237015)) (node (lf 9224227824150015983770) (lf 6346391615862070296604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2883681) (lf 1144046258022760488) (lf 2883681) (lf 2883681)) (node (lf 68727329366077) (lf 1135039060915486792) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 107214464712748) (lf 882796790993436680) (lf 352291)) (node (lf 112713432342661) (lf 1080963976596471836) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1080981569856520236) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 85222217662472) (lf 3244303) (lf 3244303))) (node (node (lf 3288670217) (lf 116560313475156) (lf 972886381230080022) (lf 3288670217)) (node (lf 1062970472097464516) (lf 783713201815928862) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 918834391621926966) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162443) (lf 138001863180302) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751537159) (lf 16107724835) (lf 1062940781927301158) (lf 2751537159)) (node (lf 1098981675319574676) (lf 1144026466477916236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571222) (lf 8264925063722461151272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 9371909859828724056118) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782145159) (lf 1008913529518686238) (lf 130856380489838) (lf 118209782145159)) (node (lf 16980091053) (lf 810740302372732956) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 918833291573428268) (lf 827459) (lf 827459)) (node (lf 14093884496544902529086) (lf 1080987069562224716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905424130181) (lf 1008900885470511148) (lf 129756868476936) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 918820091125661724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 131953476354094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 14496522248) (lf 3195173) (lf 3195173))) (node (node (lf 15772000427) (lf 139650057658494) (lf 118758396264486) (lf 15772000427)) (node (lf 1974497) (lf 7084369466302363254814) (lf 1974497) (lf 1974497)) (node (lf 69826438291503) (lf 1144019870549000256) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359063) (lf 1130494775867523092) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 85222217875478) (lf 1138821)) (node (lf 129754989961386) (lf 1144014371850010678) (lf 140750776483888) (lf 129754989961386)) (node (lf 1531287650685304900) (lf 9371846796239801221150) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16175194345) (lf 1144030865665278036) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961448981879698046982) (lf 900827138327379996) (lf 130852286480432) (lf 9961448981879698046982)) (node (lf 9076653868811560468630) (lf 1144030862041055299) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 7379562412976084877352) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 963875879145553984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 819747502097350696) (lf 1099008061853302892) (lf 1286173)) (node (lf 17114325175) (lf 9297933718055750565916) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 7822284272944942678060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 9372081013107238862932) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005875314855) (lf 900815587817930787) (lf 118758396182542) (lf 127005875314855)) (node (lf 128107668906183) (lf 6346436652957855711262) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 900815588220796974) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 90170355646476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 140747891458070) (lf 2483101701)) (node (lf 1071961176664260774) (lf 131954280759331) (lf 1108004268743245892) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 9298113863140357341214) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 8265006136212335362102) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 1144003926019784732) (lf 1071964473856475204) (lf 99516339626131)) (node (lf 1548443) (lf 1144037463741677664) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1134999473396236328) (lf 16980353229) (lf 16980353229)) (node (lf 135256306680024) (lf 1135039060378615872) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302685) (lf 131954482937896) (lf 129749619933192) (lf 1302685)) (node (lf 1663171) (lf 918833290499686428) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9298077842039919706156) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 138001863180315) (lf 3547567) (lf 3547567))) (node (node (lf 3288670247) (lf 1135002771931029550) (lf 972886381095862292) (lf 3288670247)) (node (lf 59928551710733) (lf 774706002561171486) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930162339885) (lf 8265105211006091182126) (lf 59930162339885) (lf 59930162339885)) (node (lf 3195205) (lf 135250333057036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 140748495478820) (lf 4764803079)) (node (lf 12148170899) (lf 1144024269602144328) (lf 140753864687732) (lf 12148170899)) (node (lf 122610110881991) (lf 7527046293573482151976) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 954863182198456374) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691241495) (lf 864777994370547742) (lf 1071965573368102982) (lf 3691241495)) (node (lf 8389140541) (lf 7084261378811794538524) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 7084333445201925619756) (lf 15101321433) (lf 15101321433)) (node (lf 14020088513050675347516) (lf 131955086180428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 878307491996762156) (lf 108856349163528) (lf 1400995)) (node (lf 8412670172896167502018) (lf 7527136358968959959068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 9298167914032467279916) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 91269867290632) (lf 3391773) (lf 3391773))) (node (node (lf 128104447402149) (lf 117659825102934) (lf 9076861016248450646038) (lf 128104447402149)) (node (lf 61028197523471) (lf 9297942726354516951070) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 1008906384169500726) (lf 130307497500845) (lf 130307497500845)) (node (lf 3457357) (lf 138004279394318) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 756690501989851164) (lf 1098969578946330662) (lf 5033271307)) (node (lf 1499191) (lf 116561319460942) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 819754099502661672) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390102) (lf 1135039059707527222) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870385950048390) (lf 131954482855966) (lf 138005219836022) (lf 963870385950048390)) (node (lf 4362592311) (lf 7527028272577902870556) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 1008905284121002028) (lf 942147) (lf 942147)) (node (lf 9445881521099734106302) (lf 1144046260438679628) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855906) (lf 131952939393068) (lf 17181638664) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 9298077833243826683932) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282128667113555558440) (lf 7379517380278345973806) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162407) (lf 129752774836232) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 864791194952532022) (lf 972885282792177702) (lf 1417261)) (node (lf 7718215763) (lf 7896026205547059920926) (lf 7718215763) (lf 7718215763)) (node (lf 132507192090799) (lf 112162266267724) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359067) (lf 1130511268542185492) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 891797948437413910) (lf 1138823)) (node (lf 26941189349391) (lf 918839882200645667) (lf 17181638704) (lf 26941189349391)) (node (lf 119311307530437) (lf 8265060166213724373022) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248952557) (lf 1144031965176905814) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 954870333855924252) (lf 17181138992) (lf 5570207763)) (node (lf 532521) (lf 131955758227542) (lf 532521) (lf 532521)) (node (lf 1728715) (lf 9298023796645367906344) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 1144019866924728384) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478020865789331144716) (lf 900827139132686376) (lf 140754334613612) (lf 10478020865789331144716)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 9298023798844391161900) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 1135039061855010902) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 918829986595848227) (lf 140750642249742) (lf 127005338427527)) (node (lf 15638143177) (lf 7527028273677414498334) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 7822338317239982850094) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359035) (lf 16844718092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3162487) (lf 137999715532836) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1135012667535679552) (lf 1153051260133146692) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 9298122870339612098590) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415253) (lf 900819986267308086) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525670533) (lf 756694358199435294) (lf 1107993270875504708) (lf 117108525670533)) (node (lf 1564827) (lf 138554572824700) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 8265105207707556298792) (lf 15101321431) (lf 15101321431)) (node (lf 1024123) (lf 1008916274136858696) (lf 1024123) (lf 1024123))) (node (node (lf 1843359) (lf 1144006672784883747) (lf 127550328258568) (lf 1843359)) (node (lf 46734143692805) (lf 131953476206620) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 1008900880974069804) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 138005084799003) (lf 3227913) (lf 3227913))) (node (node (lf 7046766631) (lf 105565196386339) (lf 1153051256911921172) (lf 7046766631)) (node (lf 1495254455082893324) (lf 1080958479172468766) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139104396091627) (lf 1080987067548958766) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 85222083428366) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 882796796832153638) (lf 2617434119)) (node (lf 16308920467) (lf 963882476215304259) (lf 9076897092324469669996) (lf 16308920467)) (node (lf 135804250415255) (lf 1080958479843557416) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 1135007169977630774) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836371475) (lf 918841536971112478) (lf 1107994370387132486) (lf 47830836371475)) (node (lf 12953559221) (lf 7822131141761518780444) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 7895990184446622285868) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345000124) (lf 8265096220299510841420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274378863047984037892) (lf 918828892922937388) (lf 118760409694216) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 8265006121918684200988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 9372080991117006307372) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 107756703145992) (lf 3522845) (lf 3522845))) (node (node (lf 127554691580068) (lf 16107601955) (lf 1044925280483147812) (lf 127554691580068)) (node (lf 12322920480632667160590) (lf 918833290633904158) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8855504637150434525356) (lf 900825490670551104) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457359) (lf 138004682096654) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42333143932933) (lf 878296495806578716) (lf 140748629696550) (lf 42333143932933)) (node (lf 7986405415) (lf 16106766403) (lf 7986405415) (lf 7986405415)) (node (lf 14564384969) (lf 1008905283852566568) (lf 14564384969) (lf 14564384969)) (node (lf 17114783987) (lf 900825483825446976) (lf 17114783987) (lf 17114783987))) (node (node (lf 188425) (lf 1144001175226966046) (lf 1062977065811017832) (lf 188425)) (node (lf 4228309039) (lf 1080956280014962716) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 7084369473998944649260) (lf 1990885) (lf 1990885)) (node (lf 17249067261) (lf 131955757334606) (lf 17249067261) (lf 17249067261))) (node (node (lf 1368103) (lf 1144008871808172067) (lf 140753326931976) (lf 1368103)) (node (lf 1646665) (lf 131951864954908) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 8264961095818015064110) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 134150821412872) (lf 3309863) (lf 3309863))) (node (node (lf 59926672416805) (lf 107214598160438) (lf 1071975469710950438) (lf 59926672416805)) (node (lf 102158438002440724053245970) (lf 9371765731446508404766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773485231) (lf 131955087016012) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539291) (lf 138003206012948) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 1071941933398343700) (lf 155653)) (node (lf 90673421238059478307651596) (lf 131953610481718) (lf 1153052357631524902) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 8265006123018195828766) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 123157382692942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887797121270128132100) (lf 98966516031516) (lf 138001997414448) (lf 9887797121270128132100)) (node (lf 65424633159703) (lf 963886874261880899) (lf 65424633159703) (lf 65424633159703)) (node (lf 614427) (lf 7527091329569755938856) (lf 614427) (lf 614427)) (node (lf 17114783927) (lf 7822338327135587500096) (lf 17114783927) (lf 17114783927))) (node (node (lf 253979) (lf 783718697226534947) (lf 1130537662458789992) (lf 253979)) (node (lf 8523341855) (lf 6715389547731715719196) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 8264961094718503436332) (lf 1892547) (lf 1892547)) (node (lf 17249067233) (lf 139654083887182) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811084653856798556166) (lf 98967724777518) (lf 129756868476940) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 9371909845535072895004) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638241481) (lf 864786791201767470) (lf 15638241481) (lf 15638241481)) (node (lf 3359023) (lf 17181925384) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3195245) (lf 1130531059885998102) (lf 1597579)) (node (lf 61026049810447) (lf 954868679756505152) (lf 140753998102576) (lf 61026049810447)) (node (lf 134704738771141) (lf 1008893184392675358) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679251) (lf 139654084329598) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 118760409694235) (lf 12013723795)) (node (lf 1007677) (lf 131956428505123) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 918826688195428392) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248985321) (lf 8265105220901695832128) (lf 17248985321) (lf 17248985321))) (node (node (lf 1288046537603203086) (lf 963862690173468712) (lf 140754334629998) (lf 1288046537603203086)) (node (lf 1597507) (lf 8264925057125391384604) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 8265042159511796252716) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 9372081019704308629600) (lf 3260675) (lf 3260675))) (node (node (lf 8486322021408760414342) (lf 1008901980485607470) (lf 6124994653782087483412) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 9297915704756752678942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 9371864819434403758126) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 16846094348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3342711) (lf 138003206144036) (lf 13221666949)) (node (lf 1369121227842879528) (lf 109964249645128) (lf 140751985492038) (lf 1369121227842879528)) (node (lf 1540295949585891398) (lf 1135039058096914462) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 13724936101522781798484) (lf 918834384776822838) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 954862087519248530) (lf 98966649987102) (lf 140754334285892) (lf 954862087519248530)) (node (lf 1400987) (lf 1144052854756982908) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 9298167911833444024360) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2056435) (lf 9371909869724328706120) (lf 2056435) (lf 2056435))) (node (node (lf 123158188507292) (lf 878297596391964716) (lf 1044925280483049480) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 819740899323330588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1080980470344876076) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 16844439560) (lf 3244301) (lf 3244301))) (node (node (lf 2751766537) (lf 112162266251331) (lf 1071939182068629526) (lf 2751766537)) (node (lf 14832738501) (lf 7084333437505344225310) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 9372080992216517935150) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375433) (lf 10402267150) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 107214061027363) (lf 138003206160422) (lf 13355901063)) (node (lf 134702322458773) (lf 131955087138892) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 7379481348182792060968) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 8265105215404137693238) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488007) (lf 963857187447791646) (lf 138004280311912) (lf 100615985488007)) (node (lf 12685058205) (lf 9371657643955939688476) (lf 12685058205) (lf 12685058205)) (node (lf 2105569) (lf 819754099771097132) (lf 2105569) (lf 2105569)) (node (lf 1720444884832141422) (lf 1080981572004003916) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125905692598437) (lf 954870334929666092) (lf 1071965570347876360) (lf 125905692598437)) (node (lf 56630687883271) (lf 7896107269240841109532) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 954862088726675502) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 138001997414408) (lf 3490079) (lf 3490079))) (node (node (lf 90068884478223274941366282) (lf 138550545711171) (lf 140751985213476) (lf 90068884478223274941366282)) (node (lf 1974477) (lf 131953476223006) (lf 1974477) (lf 1974477)) (node (lf 69826438324303) (lf 1008911881727639616) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391829) (lf 698140415546802196) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548871) (lf 3162467) (lf 738675561106538518) (lf 548871)) (node (lf 103365704237220) (lf 1135007172595253302) (lf 140750642249776) (lf 103365704237220)) (node (lf 64327135158341) (lf 8265042151815214858270) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363565) (lf 963886880570130516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 43432789794823) (lf 878301993364799516) (lf 138004279394352) (lf 43432789794823)) (node (lf 1107989974220161174) (lf 131955623100483) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 1080963977401778216) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 9298077853035035983936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 98967322124328) (lf 140754334580840) (lf 1302683)) (node (lf 17114341567) (lf 7895981168451274506268) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 7379562415175108132908) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 9371954912317672259668) (lf 17249050849) (lf 17249050849))) (node (node (lf 96218610196615) (lf 864786790262095907) (lf 82466593488910) (lf 96218610196615)) (node (lf 128106595147973) (lf 1135039057962696732) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1080969475362652206) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211569) (lf 137998641561612) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3260783) (lf 1130534358420930582) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 963877535526600768) (lf 1153030369411907652) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 7896161313535881281566) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 864791189248278582) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 1134996726765027356) (lf 1130531062973005892) (lf 1946329107)) (node (lf 1564861) (lf 1135030259721961539) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 9371864816135868874792) (lf 14832804045) (lf 14832804045)) (node (lf 1153056760913527000) (lf 1080987068756918336) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12819095703) (lf 1008913530189774888) (lf 107756703023112) (lf 12819095703)) (node (lf 680003) (lf 819754098697355292) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7896125292435443646508) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 137998641618964) (lf 3449251) (lf 3449251))) (node (node (lf 2751782949) (lf 131953072824366) (lf 140747420860436) (lf 2751782949)) (node (lf 1679437) (lf 6715389548831227346974) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 8265096203806836424750) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 138004547862540) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1130533259848810532) (lf 1006706695)) (node (lf 1466419) (lf 131954817695811) (lf 140753059381352) (lf 1466419)) (node (lf 12618104419007622332438) (lf 810742502201327656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664576213) (lf 1080976072969388086) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563219) (lf 819744752982736926) (lf 1130531063107223622) (lf 2080563219)) (node (lf 1548349) (lf 6420178592157042720796) (lf 1548349) (lf 1548349)) (node (lf 2883681) (lf 9372080988917983051816) (lf 2883681) (lf 2883681)) (node (lf 1711436586065756268) (lf 1144046260170244168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 417827) (lf 819749701120606252) (lf 1044926379994693640) (lf 417827)) (node (lf 125908377247941) (lf 9297978754052024352796) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 9298122878036193493036) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 137998775795720) (lf 3293455) (lf 3293455))) (node (node (lf 7046832169) (lf 116560312827971) (lf 1153030366324899862) (lf 7046832169)) (node (lf 61028197556295) (lf 7822203200455068467230) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057627309) (lf 100067638362166) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293515) (lf 108862053597198) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4899282953) (lf 734173611149213724) (lf 1130533259983028262) (lf 4899282953)) (node (lf 1098977826827436180) (lf 1144026463994478659) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1080959579355201576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162455) (lf 1080987068085829686) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 819742003734659206) (lf 131951998820382) (lf 138004682965102) (lf 819742003734659206)) (node (lf 16980091037) (lf 6715371533333206204444) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 98967589863468) (lf 827427) (lf 827427)) (node (lf 141304358953199) (lf 9298167931624653324364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 130856380121096) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 7896125283639350624284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1135006073821823022) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 16846094344) (lf 3227941) (lf 3227941))) (node (node (lf 11745452171) (lf 139650057355331) (lf 1044926379994775590) (lf 11745452171)) (node (lf 131956429390024) (lf 7379517371482252951582) (lf 131956429390024) (lf 131956429390024)) (node (lf 69826438094895) (lf 1008916279774150728) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424599) (lf 85222083657748) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 137998776008726) (lf 1204357)) (node (lf 1062952877763674276) (lf 1144014369366499382) (lf 127557845188656) (lf 1062952877763674276)) (node (lf 1531270608053633044) (lf 918821190637289502) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248952559) (lf 1008923976355545174) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593105863866925062) (lf 918841536836894748) (lf 138004682096688) (lf 9961593105863866925062)) (node (lf 4362526761) (lf 1008923970718318659) (lf 4362526761) (lf 4362526761)) (node (lf 1827019) (lf 7527136365566029725736) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 1008911876090347584) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279038238836817932) (lf 864783498371137576) (lf 1130537662727225452) (lf 1279038238836817932)) (node (lf 12819226783) (lf 9371720694350722990108) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 7896071249239915102252) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 1080987070233313366) (lf 17248952513) (lf 17248952513))) (node (node (lf 127004935774343) (lf 900815593925050414) (lf 140748628738062) (lf 127004935774343)) (node (lf 14564270277) (lf 6420223629252828135454) (lf 14564270277) (lf 14564270277)) (node (lf 7449976939) (lf 8265042160611307880494) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 137999715434508) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 140754333909014) (lf 4630585349)) (node (lf 130853629149350) (lf 131954281570368) (lf 140751985475652) (lf 130853629149350)) (node (lf 9003002018649834406036) (lf 9371900839435329765406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1080969475899523126) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1144000075715338268) (lf 1130534361507938372) (lf 117108525670547)) (node (lf 2056381) (lf 138554572242979) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1144006672785195048) (lf 14832738461) (lf 14832738461)) (node (lf 140753999036632) (lf 1144046259633373248) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12953313437) (lf 1134999473395925027) (lf 17179967496) (lf 12953313437)) (node (lf 1728707) (lf 98966516121628) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 9371864818334892130348) (lf 15906676933) (lf 15906676933)) (node (lf 3358983) (lf 16846094363) (lf 3358983) (lf 3358983))) (node (node (lf 26940786663433) (lf 1135014320159031342) (lf 1071975468502990868) (lf 26940786663433)) (node (lf 59928551661581) (lf 7822194193255813709854) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1080981569990737966) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 138005219033100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 140754334023716) (lf 1543626759)) (node (lf 16308936883) (lf 112163272900684) (lf 140753998905462) (lf 16308936883)) (node (lf 122610110881943) (lf 774711500119310376) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549845) (lf 963870381587415094) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 878307491057238046) (lf 1130534361642156102) (lf 5838725143)) (node (lf 4094009373) (lf 7379409283991684235292) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 7527055302971760164908) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719085) (lf 1135019264605536332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 900814494413422636) (lf 14495907848) (lf 1466531)) (node (lf 7822338331541218279556) (lf 864776895597117468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 9371954890327439704108) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 137999849668616) (lf 3440925) (lf 3440925))) (node (node (lf 11342758052) (lf 123157383241824) (lf 8560036937906308562980) (lf 11342758052)) (node (lf 1504262753983479878) (lf 9371729702649489375262) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104127393965) (lf 131953610620982) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490125) (lf 129752774836238) (lf 3490125) (lf 3490125)))) (node (node (node (lf 111062084173963) (lf 756694358065217564) (lf 1130537658029604902) (lf 111062084173963)) (node (lf 7986405427) (lf 117660831105102) (lf 7986405427) (lf 7986405427)) (node (lf 119311441764553) (lf 864790095776448552) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386390070) (lf 1144046258962284598) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 963870386419851398) (lf 1134996726899245086) (lf 17181638811) (lf 963870386419851398)) (node (lf 4362592303) (lf 756690504540028956) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 131953476337708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099733975230) (lf 9372081008709192351820) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 131954482970668) (lf 1071984262045827080) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 9371864809538799108124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 7527091332868290822190) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211559) (lf 138004547862536) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416811) (lf 878307492667850806) (lf 1153029267886997542) (lf 59926672416811)) (node (lf 5704933395) (lf 8264961087021922041886) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735783) (lf 954875283268862028) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391835) (lf 891797948303196180) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1130512368188047382) (lf 1204359)) (node (lf 61026184060971) (lf 918841539252813888) (lf 140753058463792) (lf 61026184060971)) (node (lf 119311307530389) (lf 1080976071358775326) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952553) (lf 131956429193312) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422740499) (lf 963856087936163868) (lf 17181925424) (lf 3422740499)) (node (lf 171528109342760) (lf 1135024762163740739) (lf 171528109342760) (lf 171528109342760)) (node (lf 2056403) (lf 7896107275837910876200) (lf 2056403) (lf 2056403)) (node (lf 16577896665) (lf 8265096213702441074752) (lf 16577896665) (lf 16577896665))) (node (node (lf 14832607389) (lf 918826693899681832) (lf 1099009161364930670) (lf 14832607389)) (node (lf 1441187619047702576) (lf 7379481341585722294300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 9371810775139363586092) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1144046261109768278) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 918841538044854318) (lf 130856380121102) (lf 127005875298439)) (node (lf 1044953874296258756) (lf 7822176178857304195102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 7896125293534955274286) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 107762541953036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3211639) (lf 882795697320525860) (lf 2483200005)) (node (lf 26941189365801) (lf 1135014321366990912) (lf 1044953874094161990) (lf 26941189365801)) (node (lf 1761367) (lf 9371909846634584522782) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 7896107283534492270646) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136348821) (lf 774708756708950046) (lf 1130538759554515012) (lf 117110136348821)) (node (lf 2056383) (lf 139654083887139) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1080981569588084776) (lf 17114603743) (lf 17114603743)) (node (lf 1040507) (lf 131954817744968) (lf 1040507) (lf 1040507))) (node (node (lf 1581213) (lf 1144006675268616232) (lf 118757188075528) (lf 1581213)) (node (lf 55531042086981) (lf 1144013271868620828) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 131952938696748) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 138005219033115) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 105565197197376) (lf 747680004737122326) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 9297933719155262193694) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873069) (lf 9298167915131978907694) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 85222217662478) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 1130511269750145062) (lf 4764917767)) (node (lf 99517816152213) (lf 963882483530252364) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 9297933724652820332584) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 1144014369366589494) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832447049751) (lf 107212987547678) (lf 1130538759688732742) (lf 47832447049751)) (node (lf 12953559213) (lf 7895918118056491204636) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 8264925065921484406828) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 1080980472492359756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348921001831055364) (lf 918841537910636588) (lf 1071964470836232200) (lf 10773348921001831055364)) (node (lf 1630279) (lf 1080969474154692636) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 819754099905314862) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 107762541953032) (lf 3359007) (lf 3359007))) (node (node (lf 15570641062) (lf 16107602083) (lf 140748494602276) (lf 15570641062)) (node (lf 16174915785) (lf 98966650339358) (lf 16174915785) (lf 16174915785)) (node (lf 9298240007368015970476) (lf 918839889180065856) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162451) (lf 134150821412878) (lf 3162451) (lf 3162451)))) (node (node (node (lf 42334217674757) (lf 783712101566103580) (lf 140754334040102) (lf 42334217674757)) (node (lf 7986405399) (lf 16107724878) (lf 7986405399) (lf 7986405399)) (node (lf 15101272277) (lf 131953476304936) (lf 15101272277) (lf 15101272277)) (node (lf 16577880279) (lf 8265042170506912530496) (lf 16577880279) (lf 16577880279))) (node (node (lf 172041) (lf 1144021518340046878) (lf 1130533264412213352) (lf 172041)) (node (lf 4228309023) (lf 9297915703657241051164) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 7527091331768779194412) (lf 1876163) (lf 1876163)) (node (lf 141304359002353) (lf 131956428505166) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 30239724216359) (lf 1144008874291871788) (lf 118757322309644) (lf 30239724216359)) (node (lf 57729259987013) (lf 1134992876326469660) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 1080963977804431406) (lf 15638257865) (lf 15638257865)) (node (lf 3326247) (lf 138005084798984) (lf 3326247) (lf 3326247))) (node (node (lf 59926672416781) (lf 954863182198366262) (lf 140751985229862) (lf 59926672416781)) (node (lf 14430150867) (lf 7527136360068471586846) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 1135019268364009548) (lf 140203773452463) (lf 140203773452463)) (node (lf 3318163) (lf 1044920335634071572) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 1130534358286712852) (lf 286725)) (node (lf 90673421238057828838834188) (lf 131953609695286) (lf 891820483057057840) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 1080969474288910366) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788341934) (lf 16107601998) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603750411) (lf 107214464581660) (lf 14496784432) (lf 25840603750411)) (node (lf 135801968320663) (lf 1008922871206674499) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558312546783019034) (lf 819747496393097256) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 16577781975) (lf 7896125303430559924288) (lf 16577781975) (lf 16577781975))) (node (node (lf 221203) (lf 783718705078321192) (lf 1108013062084804712) (lf 221203)) (node (lf 12953575607) (lf 7084324429206577840156) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1080963977670213676) (lf 1892515) (lf 1892515)) (node (lf 17249067201) (lf 1144052852273938510) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120682653817520134) (lf 107214464729134) (lf 17181638668) (lf 88859811120682653817520134)) (node (lf 1477237857281671176) (lf 1080987066340999196) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638241449) (lf 7822284274044454305838) (lf 15638241449) (lf 15638241449)) (node (lf 3457327) (lf 10401988620) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1062934734277804054) (lf 1335443)) (node (lf 61026049777679) (lf 954870336271843392) (lf 972886384317087812) (lf 61026049777679)) (node (lf 119311307415701) (lf 131951999172638) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679219) (lf 1144052855897833596) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 131952335355932) (lf 118760410406980) (lf 14161207443)) (node (lf 516123) (lf 131956429054048) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 8265060171711282511912) (lf 15101305045) (lf 15101305045)) (node (lf 17248985305) (lf 1080981571198697536) (lf 17248985305) (lf 17248985305))) (node (node (lf 1288063580369010710) (lf 1008898681950502947) (lf 140754334679156) (lf 1288063580369010710)) (node (lf 565315) (lf 1080959578549895196) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1080973873275011116) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1144052859924365436) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707295297670) (lf 1008913530592428078) (lf 675621311187435540) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 9371702681051725103134) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1008901980485697582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 127553751547916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1044925283906158628) (lf 13221798021)) (node (lf 1369129474381430828) (lf 954873085252239432) (lf 1153049061244076102) (lf 1369129474381430828)) (node (lf 1540278906820018198) (lf 1144046257351671838) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549875) (lf 7822338321638029361206) (lf 16980549875) (lf 16980549875))) (node (node (lf 954862087049461892) (lf 98966986539038) (lf 118760544624710) (lf 954862087049461892)) (node (lf 2056363) (lf 1144052852273938499) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 9371954888128416448552) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 1080987069293789256) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 98967590559788) (lf 140748494503944) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7896026204447548293148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 9371900847131911159852) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 85222083428360) (lf 3326221) (lf 3326221))) (node (node (lf 7046766629) (lf 112163273736268) (lf 140747555078166) (lf 7046766629)) (node (lf 15906480325) (lf 7379481342685233922078) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 864791196093382710) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424585) (lf 16844718094) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 107214597963811) (lf 1044926383417786406) (lf 13356032135)) (node (lf 846776247694688404) (lf 1135019267223158860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 7527055300772736909352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 1080981570527608886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532423) (lf 963877533244899358) (lf 129756868862060) (lf 118208171532423)) (node (lf 16980091061) (lf 6346436651858344083484) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 864790096044884012) (lf 843877) (lf 843877)) (node (lf 1720444884832141374) (lf 9298122895628379537484) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 99517145063557) (lf 963864889196724268) (lf 140750776483848) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 8265042150715703230492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 963869287981432878) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 14495735816) (lf 3522847) (lf 3522847))) (node (node (lf 11745468587) (lf 138551552802940) (lf 1153049058962374692) (lf 11745468587)) (node (lf 1843401) (lf 1135006072748081182) (lf 1843401) (lf 1843401)) (node (lf 69826438324271) (lf 131954281709632) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424597) (lf 1130485979774369812) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 747682760361295894) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 1135007169977540662) (lf 118760543928368) (lf 1062952877763674276)) (node (lf 64327135158293) (lf 1080973872335487006) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194349) (lf 1008922876843917396) (lf 16175194349) (lf 16175194349))) (node (node (lf 43433863536647) (lf 864776894858919964) (lf 129752774836272) (lf 43433863536647)) (node (lf 1107986125593821334) (lf 131955624009812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 9297978760649094119464) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 9371864829330008408128) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 107214464679976) (lf 1071986464089030764) (lf 1269907)) (node (lf 12819292335) (lf 8264916049926136627228) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 7527136367765052981292) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 1135039061720793172) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005338443943) (lf 864786790463569966) (lf 118757322309646) (lf 127005338443943)) (node (lf 14564270279) (lf 1144046257217454108) (lf 14564270279) (lf 14564270279)) (node (lf 15638012073) (lf 9298023799943902789678) (lf 15638012073) (lf 15638012073)) (node (lf 3244337) (lf 85222217662476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1130538756467507222) (lf 872488965)) (node (lf 131403384971431) (lf 1008911876090257472) (lf 1044953873959944260) (lf 131403384971431)) (node (lf 134704470204565) (lf 8265096195010743402526) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 7822284278442500816950) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329093) (lf 1134992876326379548) (lf 1062957274601717828) (lf 1946329093)) (node (lf 1548467) (lf 1135030264486920288) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1008898681950814248) (lf 16980353237) (lf 16980353237)) (node (lf 140753999134952) (lf 9298167925027583557696) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14966579351) (lf 131952669949987) (lf 108856348868616) (lf 14966579351)) (node (lf 1614019) (lf 864790094971142172) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8265060173910305767468) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 137998775836694) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 131954482987054) (lf 972885281584218132) (lf 22542605918217)) (node (lf 59928551710789) (lf 7084324430306089467934) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 1080980470479093806) (lf 68726792429645) (lf 68726792429645)) (node (lf 3547567) (lf 130852286480396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1071946881670430756) (lf 1543577607)) (node (lf 11289920813158002606098) (lf 131954818703432) (lf 1108015265201700972) (lf 11289920813158002606098)) (node (lf 119311441748167) (lf 6715389554328785485864) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 9298077847537477845046) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691175955) (lf 819741998096760862) (lf 1062958374113345606) (lf 3691175955)) (node (lf 4362575917) (lf 810734804814512156) (lf 4362575917) (lf 4362575917)) (node (lf 2883681) (lf 810743601981407276) (lf 2883681) (lf 2883681)) (node (lf 1711436586065756220) (lf 9372081006510169096264) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1351843) (lf 864785690750451747) (lf 140748628738056) (lf 1351843)) (node (lf 117111747289221) (lf 9371765730346996776988) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 9371909854331165917228) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 90170355646472) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128457) (lf 116561320247380) (lf 1071975468637208598) (lf 57727649128457)) (node (lf 43435743043599) (lf 7895990176750040891422) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590605) (lf 954863188640956470) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391821) (lf 14496784398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152082650513412) (lf 711654507528044572) (lf 1071947981182058534) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 1144026468625399884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 9297942731852075089960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162423) (lf 9298167919530025418806) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963857191810515078) (lf 131952335372318) (lf 138005085618292) (lf 963857191810515078)) (node (lf 9298023808193998979228) (lf 7084306414808068325404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843843) (lf 954862088592457772) (lf 843843) (lf 843843)) (node (lf 141304358887647) (lf 9371954907919625748556) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 1008913530458210348) (lf 134154915053576) (lf 125906229502117)) (node (lf 127008023060679) (lf 8265060165114212745244) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 1144013273076580398) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3260709) (lf 127553751547912) (lf 3260709) (lf 3260709))) (node (node (lf 15772016811) (lf 139651064430718) (lf 140748628820006) (lf 15772016811)) (node (lf 1728595) (lf 7527091324072197799966) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 131954818580552) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473751) (lf 882786895388696596) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 882787994900324374) (lf 1335429)) (node (lf 129754989961380) (lf 1144021519950659638) (lf 129756868476976) (lf 129754989961380)) (node (lf 1531287650685304852) (lf 7822338308443889827870) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303419347177) (lf 131955758104662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 85767142006812) (lf 138005084799024) (lf 1543675923)) (node (lf 532535) (lf 131955757965398) (lf 532535) (lf 532535)) (node (lf 2056415) (lf 8265006128515753967656) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 131954280874048) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1279055281468424212) (lf 900812289282998307) (lf 1108015261108060268) (lf 1279055281468424212)) (node (lf 17114325167) (lf 810743600907665436) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 8265006130714777223212) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 9298167937122211463254) (lf 17248821441) (lf 17248821441))) (node (node (lf 100617059360903) (lf 900815587818102830) (lf 14495907854) (lf 100617059360903)) (node (lf 15638012101) (lf 6715371534432717832222) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 1080973873409228846) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 91269867290636) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 747687708499165220) (lf 1409392645)) (node (lf 130854635823274) (lf 131954280783936) (lf 1153049061109858372) (lf 130854635823274)) (node (lf 9002984002601856041108) (lf 8265105202209998159902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 9298023804341949300790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 1098986071620747332) (lf 117110136283283)) (node (lf 1564851) (lf 138554572562556) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 8265096200508301541416) (lf 16980353181) (lf 16980353181)) (node (lf 140753864818904) (lf 9372081002112122585152) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 15100797085) (lf 1134999476013858856) (lf 107756703039496) (lf 15100797085)) (node (lf 1613893) (lf 963869286773473308) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 954857684640317484) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 138004279394331) (lf 3178761) (lf 3178761))) (node (node (lf 57727649128487) (lf 1144021519413788718) (lf 140751985082388) (lf 57727649128487)) (node (lf 1495254455082893380) (lf 7895981169550786134046) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 13429788191944845590604) (lf 9298122879135705120814) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293509) (lf 17181138956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 91269867372582) (lf 2617368583)) (node (lf 12282388627) (lf 954875276826345539) (lf 9076861061328427384936) (lf 12282388627)) (node (lf 135804250415303) (lf 7895981175048344272936) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 1008906378532208694) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 900806791724818462) (lf 1098987171132375110) (lf 5838921751)) (node (lf 8389107757) (lf 7526983236581629083676) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 783720898397323308) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 1144026463994495052) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 900827139401121836) (lf 127550328537096) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7822284264148849655836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1135039059036438572) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 10402267144) (lf 3473693) (lf 3473693))) (node (node (lf 127554691580068) (lf 123157382692931) (lf 1153012775078117412) (lf 127554691580068)) (node (lf 1504245711217672206) (lf 819754098831573022) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 9298240007368016167116) (lf 1135007173736103990) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359055) (lf 138004547862542) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42333143932939) (lf 878294296783290396) (lf 1107976778201088038) (lf 42333143932939)) (node (lf 4228309031) (lf 123151745400899) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 900818892795478056) (lf 14564384981) (lf 14564384981)) (node (lf 13798700558169410289718) (lf 9372080996614564446262) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675913) (lf 1134993975838007326) (lf 17181638779) (lf 1543675913)) (node (lf 4362592287) (lf 7895963154052764991516) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1135006073687605292) (lf 1892581) (lf 1892581)) (node (lf 9445881521099197104318) (lf 1008922871206674510) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526037914533249156) (lf 1135001675037114412) (lf 140753058463752) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 963856087936253980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059530792) (lf 7822239238048180518958) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3227943) (lf 130852286480392) (lf 3227943) (lf 3227943))) (node (node (lf 59926403964941) (lf 900827140072210486) (lf 972886382303821862) (lf 59926403964941)) (node (lf 7718232147) (lf 1080963976730689566) (lf 7718232147) (lf 7718232147)) (node (lf 132507192058031) (lf 963882482523619404) (lf 132507192058031) (lf 132507192058031)) (node (lf 3440987) (lf 1130512368053829652) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 118757658902550) (lf 1335431)) (node (lf 26941189316623) (lf 105558351282211) (lf 1108015258624950320) (lf 26941189316623)) (node (lf 134704470319301) (lf 9298077834343338311710) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731837160) (lf 1135030263480287328) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 891820483057057819) (lf 5570224147)) (node (lf 516157) (lf 1135024766928781398) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8265042157312772997160) (lf 1728667) (lf 1728667)) (node (lf 17249001705) (lf 1080980471687053376) (lf 17249001705) (lf 17249001705))) (node (node (lf 990895282651873428) (lf 918841537642201128) (lf 1130537662861443182) (lf 990895282651873428)) (node (lf 17248559295) (lf 7527055294175667142684) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 7527172396562072010796) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 9372081014206750490710) (lf 3195139) (lf 3195139))) (node (node (lf 6715398561535624495238) (lf 107214061289518) (lf 17181638670) (lf 6715398561535624495238)) (node (lf 5302231115) (lf 7895963155152276619294) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 8265060175009817395246) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 108862053597196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 891802896575283236) (lf 4630683653)) (node (lf 35737416622125) (lf 1144019866924638272) (lf 1062968272603676742) (lf 35737416622125)) (node (lf 65426781003847) (lf 1080987066475216926) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798484) (lf 8265042165009354391606) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136283269) (lf 878296495940796446) (lf 140750642249755) (lf 117110136283269)) (node (lf 1466539) (lf 139654084190334) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 9298122875837170237480) (lf 17114587351) (lf 17114587351)) (node (lf 1007723) (lf 7896161336625625464904) (lf 1007723) (lf 1007723))) (node (node (lf 1843357) (lf 1144021519011135528) (lf 118757322309640) (lf 1843357)) (node (lf 46734412128261) (lf 7084369465202851627036) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 1135001672419491884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326217) (lf 10401972232) (lf 3326217) (lf 3326217))) (node (node (lf 3288670245) (lf 107215270084672) (lf 972868789043773462) (lf 3288670245)) (node (lf 1495254455082844172) (lf 9371720695450234617886) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 139104127639757) (lf 9371954891426951331886) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227975) (lf 90170355646478) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 891803996086911014) (lf 4765048839)) (node (lf 134702322573477) (lf 1008918477656555596) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 9371720700947792756776) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 8265096208204882935862) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488019) (lf 954849988058570782) (lf 140750777180230) (lf 100615985488019)) (node (lf 12953559197) (lf 8264852999531353325596) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 1080959579623637036) (lf 17248821465) (lf 17248821465)) (node (lf 9335178535360133824700) (lf 9298113888429124780108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923200854310916) (lf 94563234840611) (lf 140750642249736) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 9298023790048298139676) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 864790096179101742) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 138001863180296) (lf 3408159) (lf 3408159))) (node (node (lf 15570641060) (lf 16107601987) (lf 972885282657959972) (lf 15570641060)) (node (lf 1679561) (lf 954862087652933662) (lf 1679561) (lf 1679561)) (node (lf 9298226494919463764140) (lf 105565196501056) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195219) (lf 138005084798990) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42334217805837) (lf 878297595318222876) (lf 107762541953072) (lf 42334217805837)) (node (lf 30239992635415) (lf 138546787237955) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 1135006073419169832) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 1080973874617188416) (lf 16577880247) (lf 16577880247))) (node (node (lf 153933104447496) (lf 774711505823563816) (lf 1071984265065775208) (lf 153933104447496)) (node (lf 8523341879) (lf 9371702679952213475356) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 819749695416352812) (lf 1876131) (lf 1876131)) (node (lf 141304359002337) (lf 1135030259721961550) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 56627600613383) (lf 1144008871808360492) (lf 118758261948428) (lf 56627600613383)) (node (lf 40136939708425) (lf 1144000075715428380) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 9297978763947629002798) (lf 15638257833) (lf 15638257833)) (node (lf 3326251) (lf 135250333057032) (lf 3326251) (lf 3326251))) (node (node (lf 59926403915789) (lf 1008906378532118582) (lf 1153049059096592422) (lf 59926403915789)) (node (lf 16309199059) (lf 864777995108745246) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 1144026467618766924) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3375457) (lf 1130531059751780372) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 140747891441684) (lf 90119)) (node (lf 130303739125925) (lf 131954483052598) (lf 118760409694256) (lf 130303739125925)) (node (lf 8929188018558074372242) (lf 9298023791147809767454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 138550545711182) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 819744752848519196) (lf 16846094384) (lf 43432789794827)) (node (lf 855784546461073558) (lf 1008922877850550356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 7896026211044618059816) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 8265060184905422045248) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 783718698635870248) (lf 1130538761970434152) (lf 221195)) (node (lf 12953575599) (lf 7527046286976412385308) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 9297978762848117375020) (lf 1990891) (lf 1990891)) (node (lf 141304358904001) (lf 1080987070099095636) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 1108015258624950284) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 9298167905236374257692) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 7896071250339426730030) (lf 16175145161) (lf 16175145161)) (node (lf 3506479) (lf 16844439564) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3309933) (lf 1130533258909286422) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 963875879145439267) (lf 8560181070686570725444) (lf 91277957943850287122169894)) (node (lf 134704738771093) (lf 1134993975838097438) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896979) (lf 7379562420672666271798) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 131951864864796) (lf 138003206406212) (lf 7748434236364146507923)) (node (lf 1007679) (lf 131956428505155) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1080976072029863976) (lf 16980386013) (lf 16980386013)) (node (lf 16443580633) (lf 9298122889031309770816) (lf 16443580633) (lf 16443580633))) (node (node (lf 1288063580369010702) (lf 1008898686447255592) (lf 140754334695542) (lf 1288063580369010702)) (node (lf 581699) (lf 9297942725255005323292) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 9371846803936382615596) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 16844546056) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 131953072652323) (lf 972859992816402452) (lf 1384489)) (node (lf 13758980235) (lf 6420241643651337650206) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 131953072914478) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 138004279394316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 107763146588293) (lf 3187075) (lf 1130531060825522212) (lf 107763146588293)) (node (lf 1369129474381430824) (lf 963880284506996808) (lf 9076861042636729712710) (lf 1369129474381430824)) (node (lf 1540295949585891350) (lf 9372080983420424912926) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443662549) (lf 7896125297933001785398) (lf 16443662549) (lf 16443662549))) (node (node (lf 954862087519248516) (lf 98966650249246) (lf 138003206422598) (lf 954862087519248516)) (node (lf 2056347) (lf 1144052856904466556) (lf 2056347) (lf 2056347)) (node (lf 2883681) (lf 1135039058768003112) (lf 2883681) (lf 2883681)) (node (lf 2072701) (lf 9371954905720602493000) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 98967589773356) (lf 91262686642184) (lf 319523)) (node (lf 117111747322053) (lf 8264961085922410414108) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8265105209906579554348) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 137998641561608) (lf 3162383) (lf 3162383))) (node (node (lf 57727112224777) (lf 13087703118) (lf 972885281718435862) (lf 57727112224777)) (node (lf 130306960629957) (lf 7527055295275178770462) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 900819993112412214) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 107762541953038) (lf 3457353) (lf 3457353)))) (node (node (node (lf 108862792450183) (lf 109964249595939) (lf 1130531060959739942) (lf 108862792450183)) (node (lf 1098981675319574692) (lf 1135019269370642508) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191327264458147414166) (lf 7895990182247599030312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 9298122883533751631926) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 138004548747372) (lf 118209782210711)) (node (lf 12684992669) (lf 6420223628153316507676) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 900818893063913516) (lf 942181) (lf 942181)) (node (lf 1720444884832075838) (lf 9371909871923351961676) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125906229469349) (lf 1008900880973791267) (lf 127557845188616) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 9371846795140289593372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1008905284255219758) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 14496784392) (lf 3178789) (lf 3178789))) (node (node (lf 11611234443) (lf 139650057355299) (lf 9076861023945032040484) (lf 11611234443)) (node (lf 1974473) (lf 1144013272002838558) (lf 1974473) (lf 1974473)) (node (lf 69826438291535) (lf 1135012671294242880) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473749) (lf 738675560972320788) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1130494776001740822) (lf 1106053)) (node (lf 129753983303844) (lf 1135014320695902262) (lf 1044943972181000240) (lf 129753983303844)) (node (lf 64327135043605) (lf 9298059819944828796958) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 131955623886932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43433863667727) (lf 878307490923020316) (lf 138004547862576) (lf 43433863667727)) (node (lf 1107989974220062870) (lf 1135023667417153620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810587) (lf 9371765736944066543656) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 954868679756595264) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 819747494782369827) (lf 1130534364192292972) (lf 1269899)) (node (lf 12819292319) (lf 1080958479038251036) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 864785691690139692) (lf 1990819) (lf 1990819)) (node (lf 141304224686273) (lf 1144046260975550548) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 100616656707719) (lf 878307492130979886) (lf 1071939182068416526) (lf 100616656707719)) (node (lf 15638012103) (lf 9372080982320913285148) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 9371810776238875213870) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309873) (lf 137998775795724) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 140747554906134) (lf 1409359877)) (node (lf 104465350082726) (lf 1008913531800387648) (lf 1098997069488488516) (lf 104465350082726)) (node (lf 9003002018649834406084) (lf 1080980469405351966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 7896071254737473241142) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 1135014318951071772) (lf 1130533261996294212) (lf 5704491029)) (node (lf 1548459) (lf 1144037459110920259) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 131952670261288) (lf 14832803997) (lf 14832803997)) (node (lf 140753999134936) (lf 9371954901322555981888) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 999903581552459926) (lf 131952670957608) (lf 127550328242184) (lf 999903581552459926)) (node (lf 1630403) (lf 900818891990171676) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1080976072298299436) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 137999849668635) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 1135002771930857507) (lf 1153029266679037972) (lf 57727112241189)) (node (lf 42336231399437) (lf 7527046288075924013086) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429613) (lf 9298113871936450363438) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178821) (lf 138004682096652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1098968479434702884) (lf 2617319431)) (node (lf 12282405043) (lf 1135017070347386952) (lf 140753327816812) (lf 12282405043)) (node (lf 119311441748119) (lf 7379472340983537303592) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 9371864823832450269238) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 1130533262130511942) (lf 2080563207)) (node (lf 4362575901) (lf 6715326497336932417564) (lf 4362575901) (lf 4362575901)) (node (lf 2883681) (lf 6715398563727063498796) (lf 2883681) (lf 2883681)) (node (lf 1711436586065690684) (lf 1008918473160114252) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1368227) (lf 864785697394393132) (lf 107756703318024) (lf 1368227)) (node (lf 125907840311429) (lf 7379562406379015110684) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 1080987067414741036) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 137999715434504) (lf 3375389) (lf 3375389))) (node (node (lf 7046766601) (lf 117659824472099) (lf 140751985098774) (lf 7046766601)) (node (lf 61028197556239) (lf 1080959578684112926) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 963870387895713846) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440973) (lf 127553751547918) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006739467) (lf 878288799225069596) (lf 1130534359494672422) (lf 1006739467)) (node (lf 1098981675319459988) (lf 116553870327875) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 9371729708147047514152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 9371954895824997842998) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 131951999082526) (lf 135254427000950) (lf 963870386419851410)) (node (lf 1564735) (lf 7379454319987958022172) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 963869287847215148) (lf 843811) (lf 843811)) (node (lf 9445881521099734106334) (lf 1135039061183922252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 131952938418211) (lf 135254426697736) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 1080976071224557596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621353597059760168) (lf 7084369475098456277038) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3309861) (lf 138004279394312) (lf 3309861) (lf 3309861))) (node (node (lf 8633859947400709554314) (lf 864791188308672547) (lf 7305793449980110340134) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 7822239229252087496734) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 1144024268595511368) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539287) (lf 882790749048438804) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1130511268676403222) (lf 1597573)) (node (lf 1433647) (lf 900827140743299136) (lf 130856380121136) (lf 1433647)) (node (lf 1531287650685190164) (lf 7896125284738862252062) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16175177961) (lf 1135024765922148438) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 107212853329948) (lf 138005219033136) (lf 3422724115)) (node (lf 450601) (lf 131955757334595) (lf 450601) (lf 450601)) (node (lf 1826971) (lf 1080969474959999016) (lf 1826971) (lf 1826971)) (node (lf 17249001717) (lf 1135012667535769664) (lf 17249001717) (lf 17249001717))) (node (node (lf 1279055281468424204) (lf 900812295390167080) (lf 1130538762238869612) (lf 1279055281468424204)) (node (lf 17114325151) (lf 6715398554930970476572) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1080969475228434476) (lf 7852597349) (lf 7852597349)) (node (lf 9482770506746634698944) (lf 9371954913417183887446) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 127005875364007) (lf 900827139535339566) (lf 17180262414) (lf 127005875364007)) (node (lf 128107668906181) (lf 7379454321087469649950) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 9371846805035894243374) (lf 7449960523) (lf 7449960523)) (node (lf 3277113) (lf 10402267148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 90170355744804) (lf 2483134469)) (node (lf 130854635823270) (lf 131954483134528) (lf 9076861041537218084932) (lf 130854635823270)) (node (lf 9003002017000365523092) (lf 1080981568916996126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9371810780636921724982) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 756691601501478942) (lf 1130537660042870852) (lf 99516339626117)) (node (lf 1564843) (lf 138554572243011) (lf 1564843) (lf 1564843)) (node (lf 9298167940976408625308) (lf 1080980470076440616) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 9371864833728054919240) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 1135014319756378152) (lf 14495629320) (lf 1581215)) (node (lf 46734412161093) (lf 1008905283047260188) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 963864884029276204) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 138004547862555) (lf 3211529) (lf 3211529))) (node (node (lf 2751782921) (lf 100067639058486) (lf 9076861015148939018260) (lf 2751782921)) (node (lf 1495237412451287052) (lf 8264916051025648255006) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13429720636300764741676) (lf 9371909855430677545006) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342661) (lf 17181925388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 137999849750566) (lf 4764852231)) (node (lf 16308953267) (lf 954875284275494988) (lf 9076870070726705397868) (lf 16308953267)) (node (lf 119311441649815) (lf 8264916056523206393896) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 131953609785398) (lf 16443547861) (lf 16443547861))) (node (node (lf 30238650327059) (lf 900827138461597726) (lf 1130537660177088582) (lf 30238650327059)) (node (lf 8389107741) (lf 711654508266242076) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 7822203208151649861676) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345131196) (lf 7896161338824648720460) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773096719422698307588) (lf 918828887084204067) (lf 17180262408) (lf 10773096719422698307588)) (node (lf 8412670170696942895236) (lf 7896071240443822080028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1144046258291195948) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 16844718088) (lf 3490077) (lf 3490077))) (node (node (lf 127554691580068) (lf 123158390014048) (lf 118758262046756) (lf 127554691580068)) (node (lf 1504262753983479822) (lf 864790095105359902) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9298240007368016167084) (lf 1144014372990861366) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408207) (lf 130852286480398) (lf 3408207) (lf 3408207)))) (node (node (node (lf 42334217674763) (lf 774708756574732316) (lf 1130538757541249062) (lf 42334217674763)) (node (lf 3691307031) (lf 123158389325902) (lf 3691307031) (lf 3691307031)) (node (lf 15101272279) (lf 918833291304992808) (lf 15101272279) (lf 15101272279)) (node (lf 113039213249465437307715638) (lf 7527172407557188288576) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 188437) (lf 1135014319085289502) (lf 17181925592) (lf 188437)) (node (lf 8523358271) (lf 8264898035527627112476) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1144013272942362668) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 131955623100494) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 1135014320024813612) (lf 1108015258624950280) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1008892084881047580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353596925313064) (lf 7896026214343152943150) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3260711) (lf 138004682096648) (lf 3260711) (lf 3260711))) (node (node (lf 26941055082509) (lf 918834384642424867) (lf 8560181054193896308774) (lf 26941055082509)) (node (lf 5839151123) (lf 9297978755151535980574) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735727) (lf 1008918478797406284) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473755) (lf 118757658886164) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 138003206029334) (lf 1597575)) (node (lf 61026184060967) (lf 105558351306816) (lf 140753326932016) (lf 61026184060967)) (node (lf 117112149942421) (lf 9371864810638310735902) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 1144037462735044704) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 891820488761327684) (lf 10134659219)) (node (lf 499755) (lf 1144031961552699459) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1080973873006575656) (lf 2056395) (lf 2056395)) (node (lf 17249001689) (lf 9298113881832055013440) (lf 17249001689) (lf 17249001689))) (node (node (lf 1302559) (lf 92369916117032) (lf 1108016360619688046) (lf 1302559)) (node (lf 17248559293) (lf 783712102304301084) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 900814488709169196) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1135039062526099552) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 954858784151855150) (lf 1108015258624950286) (lf 8486322024707362447522)) (node (lf 7181295691) (lf 8264898036627138740254) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 1080976072432517166) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 138001997414412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 1130512369127571492) (lf 4630814725)) (node (lf 35737416622121) (lf 1144021520621748288) (lf 1098997069622706246) (lf 35737416622121)) (node (lf 47834326425623) (lf 9298167906335885885470) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407238955417700) (lf 1080973873946099766) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 810733704834072708) (lf 783713201077731358) (lf 140750642962500) (lf 810733704834072708)) (node (lf 1466523) (lf 139654083887171) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9371909852132142661672) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 9298113886230101524552) (lf 2072827) (lf 2072827))) (node (node (lf 15101075613) (lf 783720896249823267) (lf 747687700647411720) (lf 15101075613)) (node (lf 97926681115943860034904130) (lf 7379517370382741323804) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1144008871808450604) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 16844423176) (lf 3178765) (lf 3178765))) (node (node (lf 26940786647049) (lf 109964250480712) (lf 8781397859094644441110) (lf 26940786647049)) (node (lf 13758980293) (lf 810743601041883166) (lf 13758980293) (lf 13758980293)) (node (lf 139104127639725) (lf 1135039059170656302) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 91269867290638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79187223900077411688054791) (lf 3506559) (lf 1130512369261789222) (lf 79187223900077411688054791)) (node (lf 103915996881045) (lf 1008918473160097859) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 810743601712971816) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 1080980471015964726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 954849988058832926) (lf 140754334302278) (lf 118208171532435)) (node (lf 16980123837) (lf 1080950782456741916) (lf 16980123837) (lf 16980123837)) (node (lf 1843417) (lf 9297942734051098345516) (lf 1843417) (lf 1843417)) (node (lf 2089087) (lf 9371900864724097204300) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 94568939372588) (lf 118760543928328) (lf 99517413531813)) (node (lf 56630687948871) (lf 9371810766343270563868) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 900818893198131246) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 108856348991496) (lf 3440927) (lf 3440927))) (node (node (lf 1400875) (lf 16107724980) (lf 972886382169604132) (lf 1400875)) (node (lf 16175079629) (lf 963869286907691038) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007367613317292) (lf 954868686199095360) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277139) (lf 17181138958) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9887652997285959254020) (lf 98966515769372) (lf 138001863180336) (lf 9887652997285959254020)) (node (lf 65424633258023) (lf 138551552344142) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905638600) (lf 1144013272673927208) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17114783975) (lf 9371846814931498893376) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 774711499381112872) (lf 1130534363923857512) (lf 1269787)) (node (lf 4228243487) (lf 6420241642551826022428) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 7822239236948668891180) (lf 1925351) (lf 1925351)) (node (lf 141304359002305) (lf 1144037459110920270) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 56628003266567) (lf 1144021519279570988) (lf 1062939679260966924) (lf 56628003266567)) (node (lf 57729259986953) (lf 1080981568782778396) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145189) (lf 9371765740242601426990) (lf 16175145189) (lf 16175145189)) (node (lf 3391789) (lf 138005219033096) (lf 3391789) (lf 3391789))) (node (node (lf 90671650296583557193433100) (lf 1008913531129298998) (lf 9076861025044543668262) (lf 90671650296583557193433100)) (node (lf 14295916691) (lf 7822284265248361283614) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 116560312827982) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3408225) (lf 1062934734143586324) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p36778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec28f83b327411dc63b88242848f051c12343978a5a10941cb479990b21e6415453b98b0a14429c5c14703664e2a9dbc5290b3618242ec53b58a960f441b353b3811e1ee2283c5070c014a9e0a792a6907b20f4049480da69a188433a880d0ef54b46344828c8873053c9684435886a122421c53b185b6082a9d7c68908d50d5e1968356a75b0d9c9d5c0930e921ef29d4c4f70c014e9e24c849308c94ce615e822e848f060c1238771a6721dc29d2c2af045d4e8e13b8184a69b051c9a653a18b2616da9bac559065e0e449ba539f8a061414014445b88b6128a97cc32f0aae0e4497c539d8bfa210633c8510901b1e8442147b59092203427946778a9e0c9c9bd84410f7e19dc3fd88408347053c0d147278e4e1ed29cdc675106220e64238838a733051c027934d8aa24d329cbc59b0bb14e56192803306854e4e2cd8600a72318242aa8600872f0cb41cb538f8ea21d729a0c1ed05911ec69a087b0872f010c1cb538d828e154c0c24397872e0d5a9c5c21d0305114e3df845303054e26007801f0a6e108c1ab5387801e006c9c2c4250181114e3fd8778889f114c22784a2a70715cc1b39333102911b610f818288d711ac248846ca703019495e537f87f611a29bec62b0a6e1442405c32d10154dbe141936ea6f7153c2208368851f1fec39d428d851a0ad4147403b828a00ea9b7c14726dd4de630086070e021bca9bbc091107b1dd43a4c83d0e914dd622b8374a6e7004c00780eaa6e3003c076536f8a8e01640c2436f865e0dba9b6c6810d0603ba137c165017a09ae13782ad04d54dae08186bb06061b949338124a54f019495340f3891a121c18886f281df03cc00d80eea6d31a0c97d536785ea4c5a2efc09f017d176e2ef84f70bb51e064178780a6cb15142b953638a7605da9b0c41f09454d7e1868286a6bb027c076535b8f42207a0acc145006e07f40ac5359813e03129abc0bb04d14d560a781a58aca06929a9c30725751e7e15487ad0f3d4d461fe863490672124419534f82a2079c01447b980a21ee29a6c2790309190e00e851086cf0c9c1b3415d8a4a0574321934b8eda20d64168834a693093c164534785620b0c1055345829e158428851f7809e01448fb53438c0a1cd23b4c06d0ed24d0642487368f1b20f43c6533f8ae24cf60c1933b8c0a205299cc8470f111ee6193836700da1ee44238734a66f079411747e5908a1f92318c5110d8618c425153358ffe132a1a0c32506814cce42387b8a66309e4640532f828a0562996c22f0c0118b6361862ca6571d0c3b5462d8c5a128a01dc51b0076056a994c6610db14c9e04f80c0a64b0e741db532389820c5c37a53218d8212f434986f2a63f040c17d80d102494c7608182ff011e049a976c2f325d94c6e32e864b0a214c6616a85b30d9d4c5e266831b262b201440387a8a6271afc25686530db94c4618586f4a61f111c395875e8db712c436d40c78d7e1b6436d862b0a621442061c0c30026031a38fc04306a51c76006871f0e394c362d083a886ef018c1bb530b8d8219e437984910c694c2626686e7260f215c3fe474d908a1d321bbc32f08c6158c1bb5305862a1bda981c52d06a14c0629781d10b1d4bfe2a08574a5fb146c0ac52d5865e4b5297dc3110de14be622a8374a5ef107421484a2a5a3156c0d144e78cea139c2b940018016000496852f584ae0b22979c65b0d614bc61278288a5df010c06252ed85a20c6a975c02101d94ba604f80f08def1b0437b4797905a1e5a1b8c32f06e14b9e196814d008a00a2972c3fb094520de0f2820a8e4f1c9c41b52e39fb23f5c25152e1a5b6205a96fc53b008a0d5296ec7fb0f694b6e424876886e3115c1c68370a5b30e3c96bc55925854b5622b838d06e94b4e04f804104c60312039c10f00e54b4628c857325320d0a967c32f06e14b0e1978372a57b0cbc961425d84ba14e431786648eb74af43ad52cd8bc208d2965c3d525931cb43b0526f8a6a1762365c6b90d951f6693787d8a58f166c2fe52c58d8206942b085650ded4b0e2b38372a58315940d152bf829e069295ec8590ff902ce05c80b300514aee0f28234a57312ac21852b7865e0dda95ad2a109994ace197856706ed4ac60a7856703494abe0f285c904214ab63d98743907a1d0a3eac8590fa9209641e8824a5571afc36d52a990921ec2953c56703454a963fe87e990b21fa2951c7510ffd1cb639687d88eff213c3bf52a1909a1ffa395c72b0fd54a7e3da87fb0edd4a7625883c8a5370b6c94146f18d821bc294cc7b11092205a94bc59b0bad4a562ae85fca527079411852918a02141c2fe528f89ea13dc2fe528d8e5e214a945c5a725054a2642b884aa50f0a4415e8238a50b05440a982c8a507079410852818d7e0ba42e986dc8d9b1ae4366527f8f4a1d464278750a4fb057c170820aa4f70cc419984a2a4f30fbc2235277815218dc2195275849e49ce0f282e1059104560808114a4e321343d2480b8a6e0d5a3d5c7670c0b211c3b846038c0613fc30247318e621eaa38dc71b101613ca937c82f10b91e1641787848f0721643c1526d87f610ca426c84f109949ae3d1926990b21d6a933c85f0ec7201c3b1485790b2215a932c2ad0511498e170820ca4c30c6c3abc85710b21e8a397c72f0ead497e08082cf0229497608182f50249496e2d282c30945) (ReplayFast.packedGroup 6 0x461c8bb921d24ae08840259433005a01bca2887350e8e024c1e89441289d51468bb806d01f203ec92691d1236e4dd41cb924706fa48daa27d17724ae0f4407c924723a2513603192d6a87b1534016943ca89714940ad5449872a163aa23c3a50b495116127828aa8871edc39e806ca8830e3c923543f81f646daa1ec22500da50ee9a18182a8730184a0c543781f245daa1ac567034150ce8bb81c9243950c601b81f7265d0dae21d836a80b3016413b93d4a85f1f943ed542d8a7e15baa15c03f06f64b860ad92e126c950a6127830d0515509e29c86b0a84b13d4961542385c24a0aa10c52f02e5507e96d88170ae1507640e8576a837015410e8547048d50662ad852f282f068c0d0817524ea05caa0ac53b02e9504e15b82108e4301fc3a18720a82314ec0b9540f8a8e06ec0c14421861e0a2a20dc4210835503608f8142a8170c1419054098996501e3ce87fea757015c9da8221275550162b281a0903719d43f0881aa807095c9a8540183da1442216c42d06b14e0e2a2851927054ffe27f85d4a7fb4a642b653fb8cb610ba9fcc0cb0e394ab628f806f007207ec04192ad06814df63a3937ca7ef13140a153f586220b229f9d2910d294fc625386d4a7df1d4492f53dd8a2a15b29d1c05927454f6625284308fef166c3fb40a7816a029a9e8c5170ae54e2e2918342a6fb032c048537b843a060a41ec553043a20f299ed33d01254cfe069836aa67b1d2439045778aee13942ba5329902a15b298cc42d10154c16260812e874f0e9c039503fa07a40fc2515287861a4a1a97ec0ab0e394b163538436a4cb15141b3525b80aa08742a38182a3a714642b84859a4ca0c82315c6b50c561aca427cde3052a3742424c5170aed211e2998354908b161435086a70c6a144241fd1d90362474a41ec83d030d20be13880ee86eb159c1ba4407a4f6101a0aec14502b920b62a39304904314549ee48138a8e4cf2408c54727b1114e2a584528cef016c33b480f829e4b12406c6c524b5201e030933e900b012c9e847fb84f220323fcc04f27151fde196937c8feb0c9c9bd47f3828a4bf23f8c6b926311eb635f9328824f040c09346d18d721b420abc14502ad056e0a2815a822f040408b411982020462089c10102250cfe192833e868b0c941a24129820604a2092c1030249048e0818122830f051c0c34181828e06021b4c32706d1060e0a381828dd31aec37446e58d761b92371c6bb0dc50d96193836486d70c9c1b546cf8d721b3a373c6bb0dcd1d963d687648eb31eb43ac47d3900e20123d0c8070fa5078e3d081e28e531e8439447458f421d1239ec7a10e791e563fd87948f231fec3c847258ff61c923dfc7fb0f7d1d2e3fd874a8fa320bc3e847c7905e1f1a3e2c8450f891e76427879c8efb213c3be47cd909e1f323e4c8590f91017e42c805e8f2720b43c94723905a1c8a3f0c82d107d0fe642483f8849b2124126474190921d023cdc8470f350e8e42383a28e67211c3994719908e1c622ccc8210b3113ce40984f28fbf204427947dd901e13ca242c7f909091f6e3fa84848f971fdc24247c98fe212123cec7f309090fe63ee83f88f371f6c1fc47958fc20fe23c9c7df07f10e8e3e483a28f231f2c1d142a98f3a0aa23bec79b055109363c9824c8e671e4412647238f2a09320f1c77d03c5017e399805e801b1c8c00647218e42003238cc71900191c96392800c8e531ca400653ed8abe0dba9dac05727694e3602e938ca6c705349b153518d864d420acc52102b14c36198930c8db71afc36d403b838a00ea38fc32d0e3d4c46360931086e3018c1b85303865a4c0a96ac06325a94c062ad9300814f043405346358d8618d20f7c15103dd1bbe36086ee8de71b0437946f58d821bd20d0c14f0341067e0a7819e87530cc41d4411d821204720bbc14d02ed05d60a6817482e305340b84173829a05ca0cec14f03390d4e196835286b30cb41ac45a58d8a169236cc6bf0db11b5e35f86d68dab1afc36a4375865e0dd2097c10b025d1b7635f86dca7d70b5c3664355865a0d521a8c32d06a14b0603092c088c7158c231532186224c82991c6c126454ac603292b0a5bf0cb496f528189624a029f4c2bd056e0a229f3c0290a0606829f2c3fb08c908563298716830b151c0a3933b0309083e10782af04294c160da9304a7c7157c96153e18b36175293ac30d24e94f7e40b856ea67f027c99f477b8f421dea9eec1cb0ae14e8e0dc93a2a7b710ec078533f850a03c299ec1b5028e4bfc10f933ca60b051c10f933e8fd712f49824447890a1fac22353d983724d3499dd33b0ae54b060a7828525814f5e3ff87e3909e1f8a203c62d09460294203536188564d82273c54309cd0d0e1928342a7ab051c0c253a3828e151c9d14453828e4ed41128452834b01840a782850349139e40f884309cd11b60a3846ca7a712143f5c7eb108a1fd29e8c54727154f3e28c93cd8a8215c29e5c51726c94f262cd86eb0bf916762ce84a2a78f207439dc7fb0e7601b2959c06525654f1636985d4a6b71cf49ad857088bf4d6c39e445b88be116a9e1c73b04861fec3c7537580c64dd220dc41b09454f062ac8373865e0dca231c32f00c6118c1ba53bf895610ca1b9c37906e520360db804f0aa22032415c83f105a20aa411c84910454ef6291840f0c811d1e4238746a777)) (q (ReplayFast.packedGroup 6 0xe42a9805d2a7a41240fb852703524cbca9c8766aa7b41a419790cd00ba154c19690ad007213ec0b981a71ee20df4a9dc06d0e6a54e63029537a6f63f4aa9ac56b03b5507e086810f029e00a4196832f09f6507c7d490ad219a00e4a9a904902e6069c0e88f7121f20e04a34c05128d154d6a9981bf1ee154ce19690ad0a4e00e419790cd1ee20df4a99553180a201b2a0fc48f09420cb41e4832f128607e4290895b2a623e6c7ce803f2a6a3e942a2837b0382507c3f9553583f254d2a98c3b32a6154d63088972aa6701443b4553183f20cb44b98613217d250e27d832f065a250c0fd895b076640ec84f817303a23d6c854837f2a5f25541f38972928704340848f9b1f3a3e4428f8173034e074479e8fa500660e042a28571102e4aa41a1840901f603047c4482d9f5a3ea428a82b1058608447cb810d0572043c7ca8231043e25040fc8f91029a4b9c0148f9b065e3e7402e837b10592506086810f12862504014552d83f23e4239dc81d0066014439d552b80823cf407d8f88aa53034c09147ad895a0b943d6552780fa045aa92c58b03ae053401481690a21548e03e9479022d54862998531085d534e38494d2aa3f12fc34480e708d1547638482eb096a540c95586452a21168636285a10945546e0a8814f045d546605e865b0869545e06f80e50051545635d81010f39544e0f58234aa23170c2dc85108c9b193432f8510aa1f4c1c26547ed8e5a1fb2a86d2a30999542e24c849308d15426093875b8eb6132a9cbc60d272d541e257870b0ca6540aa82c1890465540e17586d8aa030fbc20a54ff896a534aa7ac2cd047a53d2a7ec2af0556062c11754fb8a7205daa7cc315046f1a0425e86f2846708dc15b8232a9ef4ad43f854f583c2080aa3cc39d28f153ce1f787c8a9e3062414654ef8bee53a2a76d3e9046153ae25d870329d30c5437a47578eae1b92a73c565033d539616f92aa8f0f0c0c3378786a9c7118c1ba8288a9c30c0c37354df897a4c42a6ec53502e5536e054949a8f0f036c3749267025108a63c38228a9b31a0c37954d78d761ae476647878ec61e1aa6ac5390a6a1b72a69c2eb2555534638085f726d1533e2c481dca99b0e741dc54cb8e16532632a86d8a98f199c14654c5832a4d7aa61c5c50b761442a60c2f70dc952fe1ad8464a97b079418a8234a977057c0e954b9849e09a2a57c653295d52de2998356a96b199c064828ca967063c14354b1a4e21b3aa57c2e90e1652b625386d8a9571e841da54a9873a0ed2a53c561033d529610594a38a6a05d20d2c1a503b5528616b85a70d9d527e0af8266a93b0fec233549b8c6e09a2a4cc39d07ad525e2e492aaa92b172c1085493a5920f5a9f9c55d27e552462b1836e8fb31f641e9548f8bd61b9aa46c39d1c09522e06d835d259604a2a44c26d290f0af410654858b4e0ed2a41c5b3171552061838234a8ff19bc372547da51e15542c7547b8ab6067aa3cc3b90fa21d52a3bc6670dc91e863d08852a8eb16cc3f8807d10a21f441dc5473841607a42ea547188665176217945b8086211aa2cc0c90cce0a2aa28c189045d50fe66e85eb1aad44c603e85b3226145fe0478d3aa26344c40e1917ea87314bc0b854379a763b4403e8b78a86732bc0478c6aa59f018c96752558a4e50c2926c1bd2861491e0508028a46f154c0c147698ed250c290ec03300d947fea2d82c8a3cf00c43b49462a3a312ec379519f8c22163a8c3c40f271545de39d8778a22f1cb43e5444da86611348ff9437222e154c2a3924724aa018c96c5117a30e45dc8cf804b222e48dc019806d0e6a181422691ff26f648728c3d1e70e6a1d1c302873722ee445c91b838124aa49341be924726ea47440198325089a47fc0a3919f009648748c3821d263301bc0c092598122035c38e51e7a22e48dc8bb838124aa00cc8cf804b28a1445e8c39117249946de9ad8574a22f46dc92a9117008650fc98c92590a2e11348ff854722ee06ec8cf842506ae14ec8f394590ee650e2a2cd177005a4b6c0ad543f86f250fa283c5010a0d50fe22691ff22ee467c8db92550a8e06ec2ba87350c0a50e63fc921ca36f445c1cb924ca22f50fc8bb51158a765162226d177243a072488a91e70062113492a919f0096514439b92db01f649348db8397246e149ca189186a22b45dc2269255222e44540e8943728ba50e2a37c00f02e951b60e88174a8d7068493a81a2a8cb010429c826302e91136226856128ca491c03292c3071a4932a32d177243a07348cf924d28d6519491b546ba2ee0dfc90e81cd233e012c01994698a32519e036828f103a4d92a32d177009651548f380450a7651941c98356a8cb45dc212943ea8c7146ca1854618a7601141ac545f871a4b0aa2ec041287d5076147941ca8ab15141bf80310a365152a2dc5a303dd50dea1b91d0a883146c2a0941f286115d6016804b00d911362ba9177089a012c8cf525788ae0e241ba444d889a45dc8c3802d286601b22bac44d24ae510492a854128660a3c40e8574a8b301141ab5457805a1504a2ad35b00d9114694c8340889b114422691d088a3510492a917706fe491c1b8924c889b0de4a20925522ee0dfc923924d070248dc88b911501ea46dc21284df0e3e11fc1df83c308a21134251545387264c62a27c043263150660e8941888db15342365441a33e) (q (ReplayFast.packedGroup 6 0x104a1c83c91fe709a462886a3076642fa124cfbd00de09227d8c1d1010a07ec0d6802b1f7a01bc3088fb10e6e1d0404183b320760e547f94fb1809607240158fb100d93fce1d583eb09c64142124c1c903f600ac97c87370e82020c1d9824891ff0ecc9564827904e4b741a048bba5b61e2a406cf5b008a3d32042c2c3057208d4042473981f63fca124d03b008603ec7f34085917609244068f4d05620b0c10881ad010a257c47f81dd25f21ce43c680891f794be601584a1092e123c24e8fb100da0144026903f20164dd48204fb181f603e47f390412016010c9ba903b06fa40f247fcc4904423ef2406cf4d034e44440e681a10ab64112124c8bb0492069c88881bf038206842ad8f6c8493203415882c3042206b445d80850b26257c29081590ed620942db878d0112090c124821f1f7e0eac4af82b10586084447f83190212042c4a3c3e9028523fe0848497057250dca1f86f70d06203a406c2b1058608440d688bb010a257c247849709421274406802b1f223cf429081bf265e1d9c30288ff128e3e547c2c04f08d9251e2c98f910a4200ac0df932f25b6205c3b38145002a005c15882bf1f0a3e942ad92bf128e3e6c1928fb10e36187c288852b0b02400e1338cf29f6315242a58fb11f3a4be47d049479f22051400a801705620afc021852d04ca144430f8947199a1c6c2a485e91f621a3467b4f858a8215c41c0837f1f363e747d0804324ae3e2407a8f8c91ff0ac416182111f0a3122044c221048502164af904d1eea02140a28fad00561284084848f021606fc0ac88ff18922b945c8876f0112400c02183c921620ecc62840899f5a3f5c037808901561c92042cfad034e05643b58743010a010c7ba8cd381f6400a042cfad00561284247810b079242c41d98cd3175e128424b848f093a020c04292e2917706b415882c304221284086848f021e4b9c1e488bb21623eb47ba83b303f651240b28ce8a89331440d981cd20da43f47f7c55b034122ee24784a1021e043497383c9035a0ac41618211117654ac0fd8fef0766334c4ac8cd3092e0ae40d085650dee34cc2f58d289fdf07ec7ad894320b206842b3855b213e42a4028837f0a2a0734a2b4943843e06cc62448bb8082043c08692e702ca54ac45d8f5b01f63fba4a0c455051522ee0fd882d876633a20d6c2b105860844250810d0572123c08788bb035a05340aa92e712ca549401483c9065e2504a2481fb12863eb47cd8f9d1f2a20b4118821f1f4a26b42c58f3d06fa265aa24c32f091e12841e482c302120ae47d4910d215a4334a24823120d2087c4cd807d10f951262a58039034e07447b890f906fa0144a0fc06d08be474a4a0c2b1058608440d6952511760ae4a0f910d289208d44a0544984423f4aa0fc2b10586084424784a1021e04340d692e707920534014952502aa22ec15c8943046254b20d6c8bb05620b0c10882b9035a507c11a895f021a043c4a094492a5a4434824821f20d2053c01485030342069ca99552d928204340878959029e00a41969536a89325047d68f8584423e124afc95f2a5a3ea2a0fc1ad11760ac416182110942043415c848f021e0f241968029029e08c44ac894112be507c7d4495f83ee07ec824495992b2088410e906c92b3128424b848f093a3efc10f92e2835b22ec15882c30422128408682b9091e043c8468f97212240dc0d681fd07920cb4014814f046241544a08953844a3f0a45dc2b105860844250810d091e043c0858953211a3e5ca92903703fa06b41e4832d0052053c28288bb20aa25640d3953f02b242043b3855300ba18140c1895f011e3f0a4acc14f20aa141427e88fd035e42243089448835b40dc0fe810d021e25641d9907d065a00a40a784fd20aa0d541ca8f5503ae06b447e55259f2e423415882c304220434087814d25ce2594014907d034e0cbc1d9851f00724204a9283410f6e3d5439e9530aa4b0df47aa541f9f2a3e147c8821d03f225024b2c10d021e54924a9c95305620b0c108941f021a043c4b281f903f63e440a6802903f6043c08681f91f224b9c24784a107923e5416182b9045e3e14a9e821d0b66266aa9ec5090a063e5416182b10572123c1178f850c02087430992ab136554960b9814d09f600a24b2c2b105860844a0f895312ca123c25083c92a492566086810f12b2256c01455258586043415c810f021608bc4a095370052257c45d952512b154de085896112b622f4a92c08f1f8e0ecc7c2496585620b0c108941f021a043c19692e700522594888952511f9444688881a9037e3d42888d03503663d324b2c2b105860844087810d065a00a4a0f91112a6e2592a9cc47508c954de28284fd034e07040d4919f20c94446087810d25ce40d4087810d065a00a497382b92a363ef410e894092cb043c086832d005223f497381d70a16141416182b90c224cb24a9c2b105860844a0f810d092e0ae40878fa920d254e4014814d0a0a142c82481f7035223f4a9e90ad2a7e43344af954112a60d74a9b89650ee64b6ca31943121f2149430891110bfa1a0435186f2aa830ac416182112a4b142c282850f021a043ca928970aa7f4b0c1c581d6aa7b0ac4161821120d2053482481a91f5207dc47e92550ece1814a9b90cd25b2075aa9bc55300ba54daa9cc2b105860844a0f90691f520cb419790ad219a) (ReplayFast.packedGroup 6 0xb4a3450519f4241442ca504f8a6650fa22fd0030b2a0d240e6856b010a117c016904f2a5654c4a339040aa630e3464f952da57a075a827c54500a251540369041051e20742b891d30a26145c81d904f07260f14a0fc42306a1117e2ca81cd1f423e4428d80312a4a16540e68d1d1f5a15042b8845f283d54ae0e684a1092e123c24e903f23ce012c7e55467839a479c0258fcca83f01b4026941ea0a30734828832f021a043c0a68029008251067c480f5283f50b47c65051821a043c7ce95250a8a01449738f9b0066507a801c34928ce021430c860d0b2a07342508497091e1274801952520a240fca2090d0a0a30734a2a9050aa4b3e447ce945580a25152801c0850c1a16540e6810d021e4b9c8018f9b1f5a3e7401993cf00a24f1a801c10f021a4b9c0e69525216243442a29002aa4b043c08692e7039a1504801909f25f23f1a801c02d23a620741478575200601b2a33c0850c1a16541a481cd0ad6043408794671f4243a42a0944120824b9c85291d3103a0a3c2ba8fcca8cf02143068595071a0b0c15c92c32132159c118895918c6075c9e2c1651abd0d260428349275718647c04349a7560d242ca8f67071a3dd416182b91e8208d41108d94a75716541a48f751e7a3d847a092f980de0f449d543498b2a072c0428f8106923d6c7b38f3d0b2a182c2cd8d1d1ec21514a248f7d278a4be4086810b0fea0da47a49457887603b29e2c0390a321eec3df92a925b620741a08d2527960eac7a68f790a6a4f12a24c60b0aba4f229d6c0572759510e37985fc9a4b0704a3143499e7a165404282c3021a0ac408792e704163d340fb81c128823dd42cd83490c163e021a4c533065a043408785d91a4a25c41a480288bbf010c2ef543f878a4e5a83ad43f0ac2157483a543fa23e1594836543780a20da29e0c10d0212010406050379efa4f247c049178b364d12406d07d0f6f14cc9e04595901a42242ca81cf1ea9165640690890f6e245c842808505860ac4247903706f23d541c0837f20fa42040228043078a082c7f583510846165427f85dd0bb2186436c542d821a042c22b80eca06f203484487b7005642147aa942d00da0a3c40e873725b640dc83e85190ae615042a290911a3a420281bc045008640dc01d8feaa85b0144027804d21024154808856725a9245e3db802b210a203484480850a2613d4299853520fa245c8448f55070240dca16876f02b550b6147806d00a2013484092d52021245e0e290368f6f043c0869085122e00a41979081101a4224042941d20fa0dec7aa80510a323e5c01c942d08120d0c3db873d039e01b296ec10d0212030248bc085283a41f440690891f2e0b0c158814d0416245c1c08f54922f42240a69037029e41540d7810903ae245c47e92dd10e550b608681091eaa03ec0608feaa83b14cc1c993c1878a0d529cfc27913e909263538248a5bb01f41ee891aa1330434087939e9f6b0f742c7480d901a4212794c6090b3621142c74c518562123c30b83c50d4e176c124c6a90db106b613c8c7082b3194c2194085835a0214124907d008a40dc7aa81c3035a02148468f97049241f4842804500863fac015880d211240dc0ac876f051e3d546288595210201441bf806c8b2b4b542ca4c51a11240dc0ac92db102e1484a16480d8d5242622cac0f5202109260428f97211a06b412481fd0b2a40da124c085035a09242cac0411eaa03ec7f54249891e128419a83c9010a3e5c84681ad00560ac416182111eaa40dc1d9851f03860564628876f03ba4b741a0837906fa4b5c8404085810a3dc404281ad0b2a42b40158fa9101a412402082489a3b0e349f1480d837e49543b7828f101a43e468e90cd00a20df4036480d837e49543b7828f0702203268ec1bf24aa1dbc14793c1101b15d47e9459580863dc4124c0fb1ffd021604282491ecd0e8e3b587431e8203fe0378082810b092415882c3042206b40428f291e7a07ec01584a101fe123c4068335064a147c1d983c912ae137c6968f41099201bc47f87fd01060de439f874327c61ecc7b0834525f21c641f987c90b2a0f341d1480d835a02141248f3d03f600ac4068f5b028a010c7da839327c63d8419392f91e8201bc68e52f980ae3d027dac52124993476a1b8f44849302141248d1d1f3a157c961838d1f41347612481ad005650747d28fa10d523ed2124c085035a00ac15882c30422092468e92f91f9e50760288515039a0dfca3352f980a20c9c0fd802b00de4be4a0e90a9008a010c8228ffb028a06fc0ac94378ece1dac38c8743015601faa0ec37d11fd4be628a81cd06fe15148db4d1da5f207ec8648d1d00861ce268ec4a1091e0f2484f83b3070234bc1f38d1ca6eb0ecc1c08340a5f31284247855f25860de41c383c925f207ec7e383b307ce34ba97cc8ff25f14d0e9a18574a5f342a40e68fb1a83a15d2124c2491f620212801c0511f953ec61588fb103f60b0c10890029fef03ec7fb50038c220ac40aa82bf20054ab635490dc9f631a8c35390f2849302140fd81ad05620b0c10882491f62074c0b2861119e53fcea2183409f6309240fd808505620b0c1088fb1222241443078c589f6306b415882c304221284086848f021e4b9c0209439079207ec15882bf03923fca124c1fb035a0ac416182110942043424782bf021e07247d8824925ce)))) (q (q (ReplayFast.packedGroup 6 0xb40198f9a808f0d2416182b9046a0e8c1a4808502b205742ca92d90b2207244ac80468b230434158849705720afc24e810b0ab64afc190869d0d52207a023c08502b2057402383dd25b21eac2c88ff303a6318a3d5c10d021e05342c88ff3132e318c9e280288b230ac415c86a906410e8e023810902160f840a14047810a185c2ed87ab021e043429485d90a12142c01483490b2a0b0c15c80470b220e8c0b2823112b235a268ed0d522364ed47ed404785620afc3d58267010a0564087810d0c2e14a42ec85090a1600a402385db091e042424e8249085e030a628d04d207a152c3dc47ab85721eac04286170bb61b4c158810902160f9419081428f57021430b85db0da6043c08685290bb214242858029005613fc0ac81090b1e1a9c0d386990caa194c3d585910186011a3d5c08502b205741a4859518a2447c8368fd70aa21eaa628d0790a9a3f7c3d5c04b0ff21de414792d91fe601b20acc6170a52123c24e83c5072a516c1a885db18a205620aec5950692021429486171e7a05742eb84ff021e0434285850900521eac3518f80900b4cac04147ab9eea0b0c15c87ab1e8208d411082b1057e06840e88f4d04ce07dc66647ab9eb63de42918f7505860ac415c848f057e12747a88231043e3d0402a87ab00823d1421b82691a391eae7a88f4d222250c43d5846c82bb3d6c7ba82c3057205742c882310b223d4410f8f810da605347ad848f093a3de41d18805008205947a284371a3b103c6b148058c2e043408789ad00510e8e15882bf28720e8c4b2459185620afc0e8943912ca19541d1c04104d105767ba8f4d037a185c2948f4d07460eac2ec85910a4e07dc0a286c700720c9415882bf24aa1d9c7c086d3100a3de4133871b0a9605747b08337071e339a402c6d31ef2188434e8f7c8747149c92681f700720e8a1a4c0850b3618344028d1d06913fce862837d21490926158848f04913ee6018802d1f21347629485d70aaa0ac424b82b9091e17f437c86d90d321bca669c1bf24a90d260428805209e02242ca8fa51eda42a401681c90692411492a876f051e334c2ba8fce99a70de41be93e321910d267b681c90692347429f855f0ac247dc832806d19a61cd268ecd1d00963f3a68ec535272e0eac2cd860d0bae072482790a9092e0ae4036873725520d0429191010da643842fe8fb90de5334e30287f91f9d201604280890b2a0b0c158820b100a334c7d2834921c2043c08692e7215214d468e90c9005a3fcc88281c90a9e0144086810b00da1cd499987f5286e515c8104ff39a3a4324028802d0c1a166c7dc4fe78c1a4e4a7dcc2b1091e1a7c34d91010db2148c2ea81c907563fca7dac5550bf9334e2aa8089010a166c30682b10586082c1a484970572334ca21849d0aaa0ac4161820b010a14d40a6860d0b360afc35186350a2217f400b8555010a0ac4161820b0a6a18342cd86f91f6a1752669c555011202142cd860d05620b0c10585350692043c086814d091e1a7434c86d90baa334c0148fb59f7249f47da4fb982ea16344df4cd38aaa053400b939c917719e42fe48058112021415882c304160d247b688051ecd207e23280ed051520162aa8535029a18342cd82b9057e12741cc86a10b1e4c047be8289108a4e7c7a84349821e0434973837927c60d247b687399ece1aa47c0434986920df486492ad21890d2685490a50d5242fa044c08505860434158810f0692022439c92e70416413a39cc37927c6117c1c0837f287d117e7b0837b1eb502261a483790b2a021416182b108be082c39c838106fe02247d08f9b1f3a0f14a2d944081131dac04490b1078a516c6694089839a207c402904101123f3240fd03b01123f1a402c1cd05620afc299941d078a010c1a8842304da20147f38fb9011307dca3188bb0111201616182b9046a07342b58109100a07dc7de8221103e01f46b0481faa5a2b9a402c1cd100a4b6c6928fbd04423332402c78b01ea02241218fbb24ae25623b5c1cd0942125c247849d207e434428d94630a824b6c9ef473988be165479e8f751e9a07dc0e094630ed61e340448f4088bf0d242ca80850586043415c810f25ce1ce47ba8f5b06f63d847a082350442117c0d381b5286a3d4222fc10f021a053419780292756117a39cc10f021a4b9c0a68595010a07341c0837f213e0cbc01487390c3242fa39cd0b105860ae411a8fc70442117e63581651ad10d262ca810d021e0d240e6845f25ce41440168805103e1ce42a2805100da1cd41479333103a3fdc8e990b09fef4f3c9da8fc6903f20141a4859508be4144087810d25ce400c0e690d9216a207c39e8ff6a1b3165416182b9071a4b0c2b3823112b2365285ad0e9279e42927fbc02d0aea01b47e6804d285a3eea39cc02d021e043497381cd21a2427c9e78519102e4aa41a1840927821ce2402c10f021a117c97390b5287e0d242ca9051005a021480181cd21ba3fdc68e90d90ac24174027806d1f961cd43028804a1b314649e490d90a864d6c2ba8fca9fef0d2422f90b5021e04340a690c5065e00a40208ff6a1bb166c29a814d092e0ae486e90c5065e157c28892b70bfa1a2c37950dd9a3a4372a1fd0a51a3a427a85ac3490b2a117c828802d021e043497381cd00a201b4147881d287e42949b28517216a1a9485f543f8692165422f9051039a) (ReplayFast.packedGroup 6 0x1d2e3c087a68e930434084938489d70ac416182110b960ae40238065045e018c02481090216183430c84eb12b200b41218b9315ce240c4838c650f1601d438e80cb20611cfea928fa48cef137c0a144eb808e01247ca81571f59117e07c9024810302047a04247a792031a0abc21f0ee211b204ac529003a007c15f849d0aaa3ca2040cf55008e02047b0806500c60ae4161822f1ea2087404a8f491ea20ae415f8287036209dc630409581023d8404a838f012a02047b0804700c6156424b849d06de3e0434e86a908d1025602380811ec201940ed4093a5be02161e282108103091c0408f55012608847ba8561042e3d9c1938f3d00de011c00782c305620afc04281d11eda025429d941d07260d5c9c48211084a09a40bb409586b63d6c275845f0edd021602380611e923cf47aa804909420b0c158848f057e082c7a681f7012a3d140ee83971eb61a9c04282671ee20f244164095806e07dc0a281a7012a1c643b38156848f3d540498f3d05860ac4085824704163d340fb81bd0c3f2e440478c5286d70ebc3e4424781023d5404982211eea085ca5382471eda09c42b0804700c23d247b3835b1e7a007c1b58f5b08be13ac47f8f710b3614d42ff93450dbe187c34686771ef9091e0238061001e007c16182b1284233a410840938126011c040818b1ece3cf41b58f5b0072091a1b5cf3d1eaa011c00782c30562042415f941d07264e1c9c482111ee207eca088f4d04da06f46254247808e3d5479e8f67010201847a4809303160b0c15c82350092066400e800f003e091c1ee836a848f0d6c2758f5b09be0fac1bc839911fe3db47b885190b361cfc3b387af1a4a091c7a684090a6a4b742ea81751e8a19348c38f788e7f4ccc3fa903689d73d6c30686111ee23db422f88fe86d73d6c0238f551e7a0d6c7b3808100c23d24049818b05860ae411a80490e920c9c037800f0942123c1d583e307921d2c3c680ff0e7e1c64275814506820dac7a6478d83e2207a3a5c7af0f661c643a1814501063d340f894dc8e93137c0378049001e042400180951e8a4b749c3842708123d6c7bc8523048e4df43d7436ba602117c7b642458f321ff2049cf6709be011c04080611e923cf403780490212042c0a1831906d6024c3a487bd048a3dd42a5933f1791091602380491e7a01bc049874b0f1e02047aa8561048a4e4c7aa8f3d05860ac41088f7103f633521b5cf6709be042c08481430632011c04080611e920d6c79e8f5507a23dd42b0836b01ee3d121b5c4df001e042496e9387084e10247ad8f790072148c12387b30e861e3412293931ee207ec1d980fe848b183412281fb1ee1091e7ad8343068a0de422f83ab1eda18441f540819ece0d6c1938f3d00de3d540238049001e0b0c08482b902163d441178067028e154c10e80c909be050c18c836b07a23dd412386031f3603bc13881870ee64aa46d8835d01023d1496e9387084e10247ad8f7900724e2a040c741006a1c74055807f010207c40fd81f707563dc47a68535272d36c65908db1099220043a680fd006a4bf27cdc10b0212137c0a184970572116441ec7050de5091e3088247036a3db21b5c21d0aa620f404982710e9203bc3de836a99d3166c15c82bf0a524d1433e828a928714a42c7481f83ee53747a647ab8d0211923b7d39311fe3dc239cc4e30db116561bd854523a50e8e7d281f7208905760ae8f9a86e7128424b848f093a3e740fb903e8693166c9c842498df21b620aec1f7207502260e9858e810b14a42cd86090492175a025c6450c69011e04485950692011c7d290fd1eda0214025837320ca06cc027846d0ee61de496d828f1f9e057484c8043008242a4669904486e70cbc086810f029e159c0148043008242a482281bf24aa1dbc1478fcf02bb0dcc2ba404b810a02240238f6d0b2a3e941a490fd0586043415882b9021e057411a8fcf04420e8c02592e7041641140fb952d1891012e2ca8089008e3db404282c306920ae40ae823507463e947e790fd1ff642a402592bd20c9012e192806f009600b40a3846d0ee6438438e8371012a40821d1c1a7036650d4832415d871a4382042c089008e0d2416182b9219208d404480471eda0d2487e8fa50b2a05740a7808521520df43d540858b2a3e9404282c3021a0ac4087832d0a664b9c1e280290416010c1d1873921c11eae97c8fce8e730e4ca0f43a39ff641140fb81bf028a0144193802d0562042415f910104da1494a188ce9160202ac3b380750e3105761a48089008e43f42a58f6d00a216547d2802d05860434158810f20ca06cc10f81830ef20a3c036837d21524b9c105904503ae07dc4a140478e7205742ca82c306920ae411a80850c2e011c2ad855912b224243d581b318d5011e0ae859505860d2415c8235021e043415880470416053404286170a520e8c3d581a112b2207c014816b121206cc62f49099f2a41b482e92f91f7d207e4ac8909133a06cc836905d07a23efa3d5c34902ba165416182b9046a043c08682b1008e082c0a6816103a200a44ac85918b1a265a1d1c14d021a043c197838f005205842c7415d8692165415882c3008e082c042861706f24c044ac82b9046a14a40ae858f213205ac0e48c5e82bb021430b82b10586011c10583490b2a4c044ac82b9046a0534086810f02c2057c4c2802882b3)) (q (ReplayFast.packedGroup 6 0x35c2ba80cd210a0e4404a9091287a3e5a0a2c00f008d036607c902881af057406c80d721923e747e580cd028a0de41c087af213d05162ba8fb081af033406c853502ba011c024800f0aea091c1bf854501ae0184272802d00da1ee439b8735051e1d04999881d09d63f340a28fd7283a3fda0a2c0611f7617840a244eb808e01840668535003a003c00f82bf093a01bc1e881452052166c2b0860d268a18042fe818b02ea05cc0f8808307561754818864d0dd618d20a2c04902f2033429a801d003e0ac424787f520ea13ac2ff90e9214a43bc2cd860d078a05122ffc17920ea003c066941d216242e430693c9217d13ae2a2857523a5139607c8f8c81af011c00780cd01ae0564016941d1f41035e02380670a8a0dfc0248575021601b439a860526660da421d80d709ca3efa06bc37f0a8a011c024857500da1cd4999836908760a3c40e86050e6e4aa415c82c3045e019c007810b01ae4154272c82f2719035e2ba837f019a125c15c925b1212166c306860301ae1bcc9e5907120c21b4ca0e85d520b20e8e1d583738a320d02123c0470092003c2ba80cd21123e947e7802d0f4e01b439a8605048e408403090650aa61fe2123c0cd21123f3c7d28047001e1e9c97c90fd009215d4016806d0e6a4ccc06c815d01921fd403391050ac2091c10b91090b361bac30585fe848f033400787a725f243f42b0859b009214d412381f102e618340c58600848f00b42ba93c300d9051612385d481b3057402380490aea033416182b902164d1c7dc84eb00da1cdc39a92db26660dcc19383a3042e08bc0ca80610316187c84490451f4a3f3c81081450ed207dc037871d09ca2e4406c83688c3f0c9c02380490aea3ee403687350e8e4ccc2a283690c3e3ef47c8900b00de024406c80db121e1c6230fc57528a90dce864908106e61fcc81e43a3808e0e8c0eb8193009215d47dc80cd02ba13ac03687352666187c39f945510591cfe7f380cc8c3f011c0eb819300c201242ba8fb9019a0574275806d0e6a4ccc39b92db003a42248228fa51f9e408492a876925f21fd4854852521fa44143fb910089d74d1c023800f0ee21e9c8648f9d0702427c827876a87473ee49a3815d008e003c2ba80cd02160e8c275873f0f4e0dcc7e5861f18911e9e1bf837d21c25074854473f8aea05747dc83a309d6128424b9347008e0124084848f093a01b439a93330f4e235439f882d207d23565738c4918c60f74169952318c91cfe7dc84eb268e011c024810b0e7e479c0fb861f1f9d20b67de93b520991e9e7dc8c5318a207dc39f44eb8ee242047e19089212215041e887b8874705747dc9347008e01242ba80cd0b36183482783a30ee2422483e806d0a321cdc95483410c020eac27a939687470574066860d0aea4d1c085873f18b22e840fb94331f790576023806509d6075c15c82c3045e01240078575019a1d243d3815d20ca40d482a8f95074641623d3c3870f6d0576023804902ba424487e904d1f5a42c41d1c38123cd05767dc9347008e01242a68779051e01b43d38225189220b40ae8381074520b6844838120f915362a6846d12a6060a275c04700ca076c275481f870e1eba3d3cfcf07023f1a275c4eb21123e5c0238fc300ca41540248575019a207ca1e87a72121207e1bc83810f5e41f2275c047001e033429a817303e20ae41618065045e15d43d3895909d631aa3d7c3c525bd1e9e15c80470586019411780cd0e93166c2af860d0c0115d60408575039203e480845758102011c03085748e4f242482a4575836e072482a44ef8d260a4222fc72727790d961e893ac81af157430040cd819a035c87c839921c9035e7b880cd01ae43341c690e481af20b42a280d7215a146406683791f5246dc7e940d7819a0e4c87240cd9fa6035c83480cd08be42b4023800f05860ac415c82bf06ca40940318f71219a0dfc87c90e5072e4e24277821304da4234117821d12be3332277c39705860ac415f821104d24d8a1b2cf7108be42b4023800f01ea3ffc3a490e481af033422f90ad008e019403090cd1ee240941bf90f90f5e4392066c45f215a011c024800f05860ac4085881f1ee21e9c03280611fa643348128327211a08447d4802d0aea01bc39b873526660d940c780d711aa2fac066871c86cb313ca08895e81af0c9c024818f0316035c38e84ef2766264206bc0d701b235c404783648f4f3f4c8348f71103e011c3d3902500c643342a9908d1f524d0c3fc47a7a0d23dc440f8047009242347d4821d005a15d403787a70e69207e7b8882d103e43e2416c1cd2119207e023800f034e0b0c158908d042206fca10904888bf42347b881c9008e207c7b88033211a3f4c03290cd08be012403687370e6a4b6c99993b5221a20b4272854521f21844980904912be4cba416c047103e01948668fd308be3dc4019804900da1cd499993b5221a0a3c40e83350942123c87284df105a0f241f5482d8c22474c87c481fa11a117c023804920d23dc401981b3103e43342a9953a903f42348348f71036600cc22f80470092018c7e99025043a01b439a87a700de3ea222fcf7106fa4334023806308bd1ef61be83668f670434087814f00ca00a23d7c39701ea3ffa3d3c1470e8e18140c18181012213b406b87188f1f01044b2478d85ae1b3a3b8d08906fe42023b7c0652869) (q (ReplayFast.packedGroup 6 0x3192856d10b039e3e0a854c76310be1d22852c5eb1df5427e12d82c8a1331b943a3885aa1230b840b580b704c942368e780f922e142261278683051142160b683c0a103529ca7386f0a0fb038ca594f71862a3dc283cc68308a541d6189927292cb17144b25071853224aa836c68901ce0a2a628c4af18a141a638d9328a0cb003c0ce503f849e3f6c93a86c3207d418618681e505c2057c0c4820d252618240ea505d85320a546445059a6961902407c4c1062e203a82ac2d10d99414634986f6a09b1954824c7090f6d411616782cd161941062e48709078d40fe1279275061a1b145f5503d82be083a7b8c5fb0bf23dc281dc6f90d0603cc36c50378cb2059c1354185a64617bc0c25035a4f6031a818c5a70da608040aa8266a053171c36d50258bc2199c7a0502181920a1a80ec7492033499c09250118e925164092500d891212641e44f7982a63de2805c1e520070c547ffc5f704693fee0cb92929fef4b34a704feb909a1b3c7f3c5a728453f7e36281e905913f6e170816d0cb2099a7ebc90703413f4e3d2831a9f9f1c049b44fcd82be169c31b83c09f9716240af81d49f8f043412892729f7f0b5c7df81149f8702dc08e4fbfa51a4faa7ded4f51f771e043aa4fb98e8e1d727d8c06103413eb605880b700513ea6188824f0b0e1c047be93690d063dd499085ef0be6114c144828b09ca4d1401380ec9f4b121c08e4fa1a4fe0c6a7cec2e326ad3e6e2cd820c9f2f1634a104f9589ea4ea2407c80f00c204ba7c8c2bd055e0b0c7b34f8d857a0abc1334e639cc6034c5f94f8984a618d222fc45f10193e061338269008205ca4b4c96912da1442552caa5155214427bec2530c924c2a3f5c6810fd53de612880289eeb19643564f7185c249cc94282530a2108a698e82ff04511a46259811c8d1b1a443464f6d831608ca7b3d28528020b227b0c25305913d6e06d81289eab0b2494281e90a213d460b6820e9e9b00840784f45906219027a0c4c1062e1bda79ec5fb0a211a3634685109e5307a4a234c4988fa31226d8d3eb015218dc21a4d2585ce084268ec5f9288d33a618782c8885b1d942164cd381b60492632c2e118a302ec08e4c4f82ce0772624c34708692fae2888991032e0a224cac24f120d264e31c87b4932319f434385108843093c210496585c205b40f2820c8be317c42fa851092bf0beca4549598d764c223b8c4af0ee1149e293942a92a706d4a0d490f86f64e0a3b4c65b0ed124262a093dc8f7b01443de490785c2527a481c1c728a91e6e02a937a8f2b0cac3ca479386561e6a399c32b0f250fe619583f88d7b052c39945998d7a1662391c14b0e4509360a5824c83c705240f1479186521e4246ac2d32a4d22ee17e947e878f0b941e3484185ae045a417c05d246d20b625a94d2901b00f48c347f98086514a3fbc1b524b51fd602d87f481b314dc06c47f3808a50423dbc4b52a050dd603283748f6701149b147af860649a442b8749024a199c06484688f4f4b7c10547718a6a05d43b5c0b902391da612793568e930c0c372474785ae1d44426811529b64faa39fc0af0e6f0b5c08a472783124d7a38ec4bb06221bca33bd26910ae049413d86e48c8716240c1461f81a249722ffc5f70aeb1c04991454d9f463e84251454ba61e0492275c0d30249128626593070dc91276186945088a7130418b86f2885b0e7424243c78caa1b5a1e0c2e1290e099a1cbc2e102be521ca4f438f8ba61b6a15fc3150bee1bc2123c67f1081061618b84c126461bcc2f988408307057c0ee415d862e4c120acc3c1078e128a0a2c531122d043e027940e81b3010c21640d7a676060a066c2770309024632986d881030244040409580ba114a048c0cd028a024406c80d7012a0e447f94095812a035a06cc0d7008e018c04a80f92039025615882b90d520c84084810b0ced024604a8145019a035c2ba82c3021a0ae408784eb01220cbc3d9838f045e1d244ac89930052012403182b9058608bc4ac8991132a0afc03687370e6a18143a380d90a9a3e547df900d02ba0a1c6b840d98942125c247849d1f5a41b497193192051024624b80d9091e128424e80cd01ae05141c8909f1f3a02542758575008e0124036873725b6334c81f87350e8e181419282c305723f2c123806f21a208d42a6822120ba02440e8806112064fe480c40d981ae0364016802f02b23e241cb8fa089d70e440ac44e5803e190a06cc0cd01ae051406c82478aaa166c30482c305724cb4023801d0a52155400f859b0a22182415f849d048e18d4324864528da4d1c2eb4247803a14a42aa801f0b36144430488ba82bb01bc92c40d982ba01442ba806d0e6a1814023809501ae091c03084e50a960362272c7b909ca0e6487444e587a20e647e6415d819a035c023815d00a215d403687350c0a02540a286170722091c028806d0e6a4ccc980882d0e6e4b6c1ad944b1a3a1a9c7d092552149091e1ad872712b248da0aec01d003e14a42cd86090aaa14442fe849705720afc24e86790de61a8c31a409581ae02541cc9084812b033406b8145072241f4019815d2102091c0288575008e01b439a90852666025484893b51f850e461ca87b6848f0de41be880c82bb42140ae8379008e018c808814501ae1564086810901ea3fac060847506dd05760238fc3065e05143d99055009e) (ReplayFast.packedGroup 6 0xbd4275558180c24d72abfc2e12afb1d1c15e8210aaf7159c288557986062562907d2c108c94826904837d241d55869169151a2b255848b3514fa2aa453c1bd9150aaef0b4c08a557585ca1b72ab9c2b50556099aab8c2f7262d55be32d8436814302840605565829a5592ab6c4b50db942e617b8958a16b42e485a556b85ae3462ab4c01304a202d498740a787fe029a674c10b19d1559e2e49356a173072485c555f8d4a09a28a5c7470ffd451e8a59146a4770b3c08b522daabe48b41be923aaacb05441065563aabe4564ab0c37b22bd557e1bf8381244955763f88bd0a49b0b44926555b8a6a1772aacc3032a111c7e96f83510e3e14dc13555578a5614bc1335555a4d64ab2aa9c2f7236d5546172864d0db9452e0e581c90362452a7bcc2e31ef209a4133814d1f59553e17f91eaaa7f0534a9f554d86aa0054288554b975a235456840a784a2029aaa4c75b0245551696f9544aa8f198c13355458862098c217554385c209a27aac2e11ea95506482823d11f954fe0a781d2aa7b1d4446a553b85c252229fac53306a12c4616782cd05a22c428f5c75b0249447e360824f27e920fe41f81cf0372447a41fc83f0356070c88f5147aa7647ac0e79146aa7706dc0dc9154a42f1f4c26651f9844208748fc51d7844a485a8dbc2d1236e41528c0d18103fa475aa9bc2f325da4ab45dd5533aa662e4c11e8b90aa6708fc1208ba6a73b0bd4a844f4d80323d327fbc85703ca0c347fb46478c8e4e72a98c8d524ff49fc95646db862e1b6aa0dc4ad283554b615586f2a8af0bfc275531b8476078411351ff895a4c6c36c4e6385ae2134a2b86ce986b30d47314255804209548ff552b895e10c2a93c4bd0de954960a98025003a03b414855238b9e194436b46db82161b0494286daaa0704040818adca9eb0b9c348476b895e0b9c3b554ed823a519410554db897e4dfa9e0c30d2781536634480eca9a70b7c182943ca9670b7c048549f844a47b2a45c2d10d9d521e33d8685298518c62b18630a8ff172c692501d861a06241818727203a0a221c7c2e9071d51b617486450db151a617482c8a8cf058c10754638a6a175281ac3170d82042c9429035255550ce3409432a8b71a0c37b54598fc219ca81ac5bf2069515e2d3820ea8ab0c2c3828320a8a706241869336a8a31834107529383120c349494405880a18d2a21c5050a1617f2a20c8571fed500608a93eb015250029d9c6672765206640c85b6a87f05340a781d4812312b404850a5a14a3c82a1ec70d064142968528db8a8731c4c190543584aa0a2aa19c47526fd50c6123942d89621734a15c6510da941461889050a83f1564288541b8ca61b52a0ac6f920f1461e187918688e70af423954118b1a076aa07c30d0312503c3b1885f0e92538433385e129d9503e181812501924fe69fc849c907b0c44341883ca80318dc91b4859860a1c143418858a7f30af439353df8e0241e29eec18927d212729e4c47d0d6905d62978174a78b095c9e1c64726a14f0642b9011057a3fda9d9c6370d5d195e32b86471e794eb616b884d2759334e17d8cd2a75b4a2c36753ab8ea204529d4c04528294e7e1838320a73b195c28850c585ae4314420539186660cb4217538b80824c9a100c2cd04013cf62fc8f3ca70f15842fe415b8a36056a9c2c00f01814e0e17292550db94df6993930ea6f709a40208266a6c7495436b535f84ce059c2ec535b860604929abc2e50cc212b436e534b8606049a95cc34d017a4ae224cc4ab0792126421b47a1877a1e843f8505da0ba38c414b8c94a68f06e48a6534383d60e9a9a0c52f0a5609aa61ac0d501a230d299fc5e104654cee07194c4a65b14c42eb40b7816e4cae0b7826a88e71bac239532982a2053c1185319832a08ca628c2e318a14c3e132925902e54c2629a85d6a60f063411953058bc21b8a96cc24f0cb219245f550e58d8a4d02239c22d05110d1e1fd847309560d1c21741df90ae439435d82fb020649a442b92d90f32077c11a52fd81c6037401452e7a59a4b96030822ea5bb12ac91b52d985fa1d2414081249ec31b0c7b052cd846a08bc2b081a284930b9432a8248a57f12ac97252bd8caa1be43db46db89621b6c2de90349f8712cc1718fc2a55b0b3418d52718c6e02a4a80506d861e41b252eca5d14c200a27cec65b1f39495e32d84af24ad4046181926910ae404292dc31129b14966132853904d141f6187907c99d3093c6745257817648da92ac2670a6a3e027ddc85f0dd1120619b841109020ed2101cfbb0405493617b831aa46f11d493651f7897e04ba8f3c683051547162c49420a36f49c418d51ab8e9a03f28c3c4bf01ce04ba8a2c2f9060239ba89fc30b0e0e0c820ffcfbb03fd43163ac90c4a23f44fc0e2914a904b17cc3784819904a206288dc2cf222302bc08a50358d7e114c99184c10aba40d2886c0af2a014426a30820aa20b140c28485fca203005c01380c0a1fb0b8432f85cf0dad43e600c819ca1df0c0c127828921a2407633380c9203943a638785c90c3943962f094e0a1c318dc13350dd8af21aca86cc4010cf619247c4454b87de152a80cc3032032538286ad175038245127f5c2d71fd543461278286a19b455c8d580f523894326934931ea18b215436850b9a16a072c7b750b59eae073c84550b1a0ae06dc7ab4c65895e))))) (q (q (q (ReplayFast.packedGroup 6 0x16462c581d1005e3dbc15982c106f20dec7ae8f6b008b011488a4425884a5612017c35b0b16074415982c1005e16441bc9273222a438c022c423084a09a402245918b160744017805106b6243c3e0873d0b2200b47d3490f805e162c0e8890f0d8a1b0c196853b268a3eca487c58b03a200bc028835b215600cc2c887352666243c7d9d0ff1f174ed47e84f2ba996441a2c8c58b03a21642487c6c50d8215841b3c5fd0327184c885402f834e0dfc2bb858b06ce4bfc2b281930322069c1bf8545102a4ccca1b843b103a0a3c028806d005a00bc79580c9121d3cae7d987f51f1d243e7c592e91f1d0d9e1b3837f0a8a01440d386b71f9200cc7958f3901f6243a795c1a71fe2098c019837f0a8a014435b80fb1e56243e2ca890f102e205495493330f660dcca1b83ef082a0e74a174ff18a721b0c35f86650812165494c87b29f930d9c85b80fb01f2429c7f89017084e4b4a403c6c30d821594142869486cf0dfc2a280510b16069c88993d1102a4ccca1b836708761b1436080fb01f23fc480b880700c2027c07893dd03223f2430383d12165444e0d3837f00a200cc9e393ca9e5f1b1436086068f6714641c09394808b1ecc02282c505663cba83bc5150a2e444c40f90d68ef3419c027908b21fe11b43bc828f27763e9a7fec6c5058a0aec360855f045e181a797d41d0421055e97f855f21fe07c402781572115162e2c581da94a31c5c356499788124d622c8c1a700da0de493980fb222a3ff4871458b8afa053429781070b161b1436192ff0a2216448508033132e56bc35490de93eb186c86f4997834e265c34e90de932f417c02790db22ee4e622c8c49505761b04160849b0b220df47978289132e163452889f504f219bc83d8a470d5211924cbd077212e0b1415d85890b1a570c1189121043e265a797c69d0d4243da2c8d0a70d52430a2c5d535029a3dbc297857d25fe3d7408386c50d8614442c58f7f0d3a3e0a2c5cf571ea61b1415d86c10582199c13c82891e5e27d42c8858b2b793cbe19a95af0d523e0a083c6c50d860cbca0f4105820a041c79781470e49571607d8ff8ab871b048824591858a0aec2f0821f046216429bac02d0a2a4dd2835d05b20be207c83555c181f2409aadfc04f102156f62fe8f76819b013c19786c50d861b040a692ff0a22144cade9023019a1a5422a95be819b033481655bf809e033480f502381f2408aadec6c30d8256f4883869508aa438aadec6c30d820e0485d90a72b77115434a4ffd884a3ff2adcc5150add56de87195b586fe3daaad9d0df2b63430c1be8f82ab5f3dac863837d214d56b6204847ea9971a7c88552ff8d8a1b0c0a6832d0a761442424c32f0d8a1b0c0a688490a2214fc2af91d325fe42ca839d10f279e42ba424c5350a724db42a3884920e54db641093d122251fde99986050fee41bc9da905ea4e7432c855837d1edd45f628c8517216d035e0da805d01ad3eee0fc917c9ee31c4c9cf460f8aaa183c2c740d78a8e035a3cdc301263a17ac3b18fba8eeb1b047b84743807e155c2c7446185ca129ca65442b815e543439b441f85c249cc7ef8600867356b4921412d8d3a1a840968379067248ca07fc79b01fe1d0c3ba412d8d3a1a8401f83792b5e010c1ab8355083e10ac1df917101f243dc87991cf09461354230812d26da130aad7d17101f646d2ad6d17106fa48caad4c1ab23d94eee01693baa7a7013c9ddc1b300d9112e9e9844a904f0ecc01c882727753e869c0822e9c773e8492f47578eae1a243418ec28eaf38ec3408e408b070bdc3ab924c807f00fc2c2857f0b0656a464f82991cf956a634e86a10a5a56a491955ab852a322aad4c69d0d42160c19cc33922e1569e14c8c7aab4b1d4439b55a3aa1e5302928c4a5085d00fe01f852f0d421a7492855a189560f229c2cd430b663b6a94fc4ab085d49468f181bd243100fe2c285290afe14bc34c86a10d3a5684ad183e1007d0d1600d938486730df407c924308c6473a01fc69d0d421a642c1852f0afe14a429685852b42568c18c8513193e3304919803f196e0ce48f1925128961db43cb829b2a4204dc5d0403fa4660eac20491e324a200fca25929f0689568e653924f0b6631641e08c7aab43161434c85290d3a566c2bf8cc6ab3f5434089559d85b255cc190559b85be1b5aa90c0d105f647aa936c4a508e249b2a44c2e102be5222950c4c725424faa2ced5210baa1b142ce55998e6e4e3c092559785a213343fe87ff10ae2134a6086cd0cce18dc35855958e1a5392abac6552ae9564e2e39522a8631be4a0d84530b7a50c2ac8c2df0e1e40a2a59c70d2965563e18a86f0aad715641b755238e12506aa8cc5bd288d538e2e6865d0db9523e047949282530c0c094520986021282902d20907020dfc902546f833e067427a946ea48f20ec33a51f9859e55aa8f4c2e92a453d6e17d8f5a9a3b07b468e47698602523a202c2e30ed1096612c840485870b0c04085a705620842422c57d1089421603194e28a5714ac84251d7943628eca7b8950a3371a2423251958cb64e44a8c93fb248e10d28c8d1d72322466c10f9194a3af47e48eb91e8ab1b0b54366558b98a2050a29ec2d3022d05be0b7853ca287072c0e481bd228555ae169956aab132fa445d8c08a7cf053c9f3558791aa33e2ac2c42304d14a3694687f0ab07) (ReplayFast.packedGroup 6 0x11562a783270d6e1b046648cc1125a32ec263843d0cd21ff438d85930b2e3cdc3e44365808a000435f90b526ca205499987f5276a331c6608c9f2a9211f45d08cb7026610ac57c41bb805a01147d3908b25f23f42002c0050002053436186c50a2200b485a8930800b00b429a85130a9e011400290fb0ada205499993b51fa9001601685390a26153c19380450002164c00290ab216e15b431088170f6a42d44964009a16a327a002c5930a7214d428981bb0a9e00b4193804500021adc35f80051e6a440c31080090dc2442c26e8f8b0f761ed40a4814b15662a8c122c6c9048a131a004c6210d822aec66487b510760a5c33940058b26153c19382b30d7e1b042b6881526664ed4002871b0c423f72002c54f0ada20549998817255200140048ab315760dcc93285b30bd625bc94189a68377153c333802d06b60c9c24a849b21c6429c23294270a320114362849f0d86125424686bf0d82126c0a685110376439c2ea854d075600e49fe83408377164c4348ac1153219a4834402d80021b14361848d029a14bc016839907ce0f741f2857b0a221394011801702ea46540dd90ed0d4643da0ddc6c5214e3ccc0a686c30a221adc5468aa514c629ec20584c7073a501a0abc1b7273103fe75d85eb1d9500b6000852f02ae0aec1628235008a00b47cc8faf1f0e08841e88d90805b0004297815705760b1411a8455008a1b1424f86c305661254246849b029a00b41089421002e003c2888fef0a7e0d9484992e3216623fc887402d805a0004297815705760b1411a80450d8a127c24a848d0d7e126c30b837503764c2498083ab0a7e07c41b2909320de4b8c0d980fe86cb13cc82b8fc500de08941b244f3a5f23f040d9821f18c511567c186a91ed50dd636286bf0c2e17520abc555233d0116022815706f20dd488a84552b5d0dd60ab83752b5e011422ac6a92b650dd61ba804500020104297817306f20b14159809286eb01140ab8001091a126c1ba93a9258a56ba1bac2b30582196c134404586ea055c93990cb008a56da1bac15706f2000416282b306ea56bc04987f286eb0dd41bf837b008a3d721bac1571ec60e0439e41bb8c2e163a0abc7b309e6041c0dd90ab020e053429d85b520ce00043f9908b0366055a0ddc4f306f2201c1ba81cd037611549c0905a88ab053429d85b520ad0dd6197835b00021b1424f82c7092a12340a683750fe614ec97f92df222a07c42da86310a7e157c1d5840908aa151c8759121084644743108641106218149b783712055151e97f853f0ade4b7c1d580010fe607c440b8815104618149d08495065e053424686c5093e0b1c29d8631103e1134873936f06e2409a22ad06b20de164c40c95b886eb0004853880d216e151c82d92a700ca0dd413893e30876115485990bb0a8215bc310881a8a8f151c027856f102a18149ea827106e2164480b82832175201e279835b06f2201c487d0a722fa203635290c2900f00049d491150cb641da3d9c4f31eba00043f982c50566207c10844f38f660e040a684f30b6a3d4c36186c5065e14442af8495091a127c16386311efe3dac00082bb05820dc47a5829105063ddc7a982c5057608c47ab81b5100d13ce3d9838106f2051e29c85350a320c9415d82c1284a012403180651e963d4c7b58f731ef63d0c2a38ffd1eee164c11281471efe0a1c2c84147828e188414184f30ef6061a3d9c1070f663dba083c14d0a5e041a3d9c7b321c5201e10f8c608f670dc481145918d861b042b195ba8b174a9c4a083748003162c2c8837927021644000858b03a23d8c8658381218e1cf602290a08b2300042c581d1034e1644403890f21961cf429a853902d2059c86790d7132615dc40b92a90f66203420493591fe91cf6403858b03a2000448790cb0a32420c39e89971e5e3d1a7d9c61321bd3d1e86786c5093e1b0c2468f9f0792209c0fd83b321a6256c9a24f2f858a0acc10849978b160744000890f2196164440380330d8a1afc4cb881725521ecc1b980f908120eac07d901b0bba3fd40c1816126b1265e000890f0b16074486581a70aed243e0a6858b0b6a059c0b485390a6a159c403873d0b22069c48789970b1607442c8814d0b6a14e439e856702d2059c4879022932f57044c9c577102e4aa49ba80f91f1d243e246849b25aa10bc9ac95c4900f1cf42c880010b1642843e0c56701f2405c96a90a68e7b00042c5814d0a7616d402290c68b6b1b14361832f2af51646000858b1ec6159c032945f1ed50da641189930b6900be2fe86131f05000601780011ed5016e36286bf0baa0eac79f803906e500062c8858b03a200bc7b78545034e00043df881d27a23dec3528f828003053436186c50002162c01781d11ede164402d8f4b06d21cf4288802700c203c47a18189276a3cbc7bb473d8ac21cf47bb43698a8a10ec1b4863d80ae3d0a19fc459100d016e2c8802f067d00062c581d1005e3dbc3e08f5d0a3216442a28f57064e069c29a853902d2059c7b98f7b26da205c954880d1e8e00041b4843b00b63d2c19fc7f51efe1a7c7c1405ba55220347a38833100e027c7bf80c50c42102431e833f068616a400287b48003151402d8001132e3d2a3e0c5910b1607440178f6f034e1b14361832d0a764d147bb8577102a4ccc39ed3b51e85011615982c107260112212c4252229)) (q (ReplayFast.packedGroup 6 0x3e9a015c009020e1b14360855f06cd0026004802b0d8a1b040168f770abe00ba016c0051ec500ae004802b000a434c2b580450002073c016839b1f66327a016d0d30ad63ecc86f80450002327c35f86c109ba11f40dd871680570024003851500560e3402d838d0ad6011400082bb0582073c01692d50b160a1c815906f190209ec066402d8ace158c83795bf224100ae00486c50d8243ac2af85fd0c2643da004c0070a2a15ac02280010b261504004802b20fe3d5c85a8325005a03e480990870d820e3422b8ca1122a118c64d87b50cd2425a016c5410a2a011440b81cf0ae100ae0029082801300242a080070a2a01140158f5d039a15c440a8605005a1f0482d402d843e043a015c007008a145441380091e7e03e47c783711f4500260038515000a011485088271f3d001e00280092142433c7b18f9f0072013c8659083008a1b1436081cd000e4f3c869860d005a00ac1d5905f06e61ec49e9402b8c1a4e1a003c5191f3e00e40228817103a4aa43a0828f00560d0c03681f10812001c026807f20360444057938b1fe9013e8418535008a0dd430b8f63009e417c1ee9300809f1b1436081b3009e4f4c39a860508da3ed48694009808a1b14361814d065e041c00490ab21f614d47d385b50a22422c01c90670a7e157c87f821f1ede06cc027943b27a5002619786c50d861b040a680090abe14442fe85350c26446202dd3811ff900260a6805b01ae16d429a800881af035c0a3c1b5039a3d4a02dc24500b61b1435f8147221e4c241f18192828f01149e78817255200ac0a380331ee5051e0158519008a00041a1833f02e613d4873838d25aa57040a3433f808a0004159848d0082439c800811d071a02bc577402b808a0004a6e819300560e8a122c045029a42bc859907f0a6a16d482d8813009e3d7202dc045029a016c12290730a6a16d442442458a3201149e6909280b7011440b92a900b6423c7cc803906e60eac01686192135016e40a8605065e1b1424f82c7092a12340a6805b221e14d42da863120de44849b7902b06e243aa02dc817255214640228001048a327c1c690e70a6a00b402d83ab00660d02122c8150c0a091419782c50d860acc0a6856729860842122c2c50566091430c8210848b41ec10f810f1f05064e36286bf2ab5041636282c505761b042fe86030ac208ba06bc1b920ad00b636286bf28c500267b981cd211d001602280050012035c01690a703263ccc28b85450d6e4f4440b881525524ccc1b28f6a805b035c0048005008a09140168f830a2e15149e88817102a20749549333020a449a016c245005a42b2082d0c300a20c9c35b80f906ca00cc796833f0209091600480d70a2e001402286b70d3e3cec85d82451efe165440b881525524ccc1b24245839e3dfa06bc005005a3cac8714009800a00b400490e322061a6c8834009801214644874009800a011435b8009102e2054954933301ae091479c90b71ef60d962a28033272a03e4a1b87bd06820fbc1ce8446848b0014352869b224d0026002800901af43c4876869721ed00262a28045001215cc00281cf0d363dfa004c0450ae6072c84a4005800a153c333802d06b60c9c0228001092a126c122800921c6119428c83e701ae064e0e5908681af438c2b688170cce1b0448a8ca1193619a435987b50c32184c873859321d5002601680d7000a064c06b802d0002001412283651ede011487f910b0c3243ec28f84510b26137479a86b70d7e1b041f38915193a131c3fe80090a9e0c9c21e86690f921f7c1e587bf0f79002664e84c70ffe1f8c48a85930a3e153c19394370f764aa43da8009272a189c07d841488a31b0465983d11fa10d9601690b481af0914002802d216a01142a791d3102a4ccc40e828f102e4aa406b93b51fc2153c02291d3102e4aa440e828f01ae0c9c30c84dd06ca01148e988170a32000435b86bf0d823c9c7b980090d4a3dea1b2c54f0e76474a06bc0d70c32184c8878f7726ea3eba06bc0451f06035c90e4245a18600b485590a71e6200142a78327008a000435b86bf0d82186430984dd215e41fc85985151042072c40b80090d4a42da004c5930c421ed40a4814b1272249449986e104890016002802d008a0004004403d851206dc9984005807a001401686bf0d82114426e871706320d9487f8f6f08aa419c0db815704f21ddc3cb829a86cb114401e847d0d821afc26e87170d4a0014362836508be4e1c859445f8d8a1b049c38045223a3ddc310845f200a010407c902b02764c9a1b2c03d08a21a948be8005008a13cc289836520dd144e360860289e70aec162822e88a3001401690e3214e114487544558d8a1b049c344518a32011436286c106ca4e1c831436580ba20420ddc6bf0d8242d46648cc7198232dc215895915f20c0c0998ba081af014431e403d800a00b402286c50d82442c89190c30a32426c30185fd042e158406b907a800b00b41b286670d5a001427a81bb06ca153c02280010d8a1afca3290c32012146401e856d102e4aa41a083ab0baa44641d98fb686cb06ec1b290a70a32001427a854f008a1b1424f8495091a1afc24d84550baa153484383ab0072072c22891d288ab0d9402281bb21ce242440a90a70a3212541ad86670936119400090870396138c22a4365837600b435f86c109ba1a9438b917d06c9) (q (ReplayFast.packedGroup 6 0x3341ae81b5021e29c20dac37900460faa066c32d065e0ce48b680cd081e0cb4197956322ce04ac8af835d00461a748b7844114ee131c8d5880082572a640958503065e45b48af8f651ed203340118509066606d423284bd0bfa45ac5548a8d081629ec1e59408836b0cb41979563025a459a095c32d065e558c8b38333085e121c54c812d08c9041e3518338819b0cb48ac4085897a041a036c88b004e007c07880eb025601b445a82fd019a11d423c808512b2132c44c8891115e17843ff84b10f9a224c44b8297066e0e7443a83b51152169c2c487090c39033644582fd004e007c0788487065e0ccc2328667094102164458027003e03c4075812b00da22d417e801708ea256426593270bc21ff43ff8857109a225c3b4888510fa4aec11a8879057a0abca4d958c80db08dc3828295111d0176006805189be008e0da81bb06620ccc26d84d509450036006805d010a24ac028806b002e009c011801f14ba0cb4066806d14ee0d9430d861722ba0ecc8bc436592560cbc196802f039645d48b091390c260f448b940cd86f2140c27d832f065a44b4899912b06f644bc30d858e80a30174028408580ba142428184fb0a1a021439b875910aa4fac3c686370b4e275c1cb89690fe20332042c08500ba2a1c1b2865b13ad0d9605485090a0613ec013801f002e14341968333004610dc2558a5d13ae09ac0af896906874a3446a417d85b6515202ec00d06f201741f5805d099e1ffc426878d0b4e02143a8817d06620cb41e484ab12c62734147c84d0f1a169cabf417da7d618dc39b80a90d8e142427d832d03e2175c46a8a6309322a3202ec00d07c6017426787ff0ea2213414788410f1a07ec0be428f865e0cb4017861b24220df48ab417d899e1ff43ff9269109a05f43c689c514a6256c2d3903d284624744cd823f263a286c09b88d880bb0f8c042800d0202133c3ff88030ea221343e3873710824fac3c680ab0a3a169c1b381fb06ca017452b828f06850d96013801f002e0cb40118961138e40f4a1193e712422674035823f070a44d44a9914880bb0cb400684cf0ffe01743a8884d0f1a4fac28e87370156200c3e387fd02021ae414783648687133c3fe86b906850d9e197832d2416186c017436588ea296c1a1c39d0f920d06311833f8f263d12147c35d01f60e0a13dc14902961df2042c42b0109091616c8f70810b021420481110d8e142428184fb004e007c00b850d0046275c023805114ba12dc53b839d048a169c2d98969041e508c00089a524f609ec3a7873e84f749a442b931d0ed223a42608ab0848b52ac3c640518a12140c27d850d00a1021600685090a0613ec2868337010a1ffc26780cd94c201461f18aa4801b014406683e5001906ee27190f2836b138c87b4193849e1d1a083c32f06661eaa028c051020e0f74006405180a213343ff817d8ea2213442083b30f19041e2668051001a0cb43ff8085020e295a087c4ab2721014602884cd0ffe1d4439f832d00a213343ff800d020e0f9c546405180a20336066800c820f11f402e405189c6136c02840cd8a12140c27d850d07ce2a92049c7530fca104a036c5090a0613ec2868aa480bb1d444268db10e6d00360368a49099a003416b832d0ffe1d44426873727d602a431b843500b902163a8884d0e6e103c9f5406d801a01b4522832f0666050409c8a1711ae1cfc3a792692b06291c14a84b90f5e1d5c232406d865a0ccc252806d086201fe31b80a91f7d01b6196833324a1003652683e9001901a636084bb24f50036006806d1482040435c8a4909961ffc3a8884d0e6e210446a93eb0f1a02a401a83b100ea25542d383b30b5a16a43ce83ef07ee0fd431b88670646009c00f8017065a008c4df86412912508c418891927ce1c6c0348718801b01b4520886702021ae41918027003e005c1968023148e11dc52484cb0ffe1d444268737108223549f5878d015200d41d8807512aa18dc2d383b30b5a16a43ce840d0c46026439987dd001a26fca44942312324f9c034c06902fa4522036c06d09be292426592a100fe1ffc2558751148a103c39b407f865a0ccc26592a10ffe18dc3a887370152103c21b8a4480db01b452484dd09ae0142036c2d7065a133c95087ff0c6e1d4442687370f1a02a42d3849900bb44445224051865a42fc86184d524f5013e2cd859f0469013627a84ff0bb10116a9f8912807b03ec8d6402fa40a453a016c0d9023900ae1e2853106a210a420e86190da6167426983ea80134aaca7f84a70285001634284648003000400287f30012518416282b30109002600292ff005a15942ae802b072a011485a80090ef23dba004c00500560e5485a92ff005a15942ae8387008a00bc2bb88150c0a002482f90d31f0a420a004c815266601140049093276a3f12004c045102a014430280090fee3f642369062805f3d8c7ab8f771ea60174409402d800a00ac1ca800127520024979402b8002001415987f3058a024a004c001000a4ea415982c107261092003c111028500160028009000e3dbc0838f62800f0024002800721960014015857b000a14bc00086c50d860534288802d13ea24c2016c0050392420a015c52f008a000436286c3029a00ac288908303922462015c2bb0582155c2ad90db007a417a003c107001200ac87f90ab000e147c022908b104e) (ReplayFast.packedGroup 6 0x167222ac4c90ffe1d4408b8455208226fa21fca41148e290c1ce843f28110dc61f1852f06e20b9c17587b10262236447b94f7117914be380852e86e30f8c08487010d82009c00f87b324b649ec26b80f1095e1ec409888d911ca236c47b88cf11c20e7435c83ef06e240bca0447b1821e0bd43e087b123d51ece08784c10f66236c3d887f785ea47aa3d9c4c107c61c0408787b30c6e1edc3e088d911ca0e7426487fd0faa0a5446783e71f9e235c2f087f586ba0f4a3e0c10f0f82043c380875b153a4e74266808f0ffa1ffc4d09269109a17dca5e861f0fe24da4680475b8eb6560a3e0c2f514b61eee06991ea8f671ecc24384cd004e005c3fe87ff24d2213482a87bb209a0244062811c8f77560c54e47b389921ffc42687b320aa23da3d9d04d11911ec60698a728f57102c3e4479784824ab23c9c2cf0ef313243bbd2a322211db63a891108e83225c02e8a7e8bbb01744f2410f87ce0f8c3808741021e288450d8a17073a00cc23a876d14560d744de832d06661eb432d8a3b0ac6223c16b84c90ffa1ffc3ea875107a604542f080a90dea121c21b45638176158a087c7010a06007c185810f0bba00cc89f82d90e6a068448691470c221a84378476d86160c5c18883151442286c50b8a2b11a627cc4c7839d011e257a3a0c70107ce13142ee80330a5e11fa39ec317046d17761f383e30a1213ec00b8a17148244fc09d810f05b60b7c16c8891123205dc4aa85dd2262293a39dc9c51292235444246c98d9221ba1c9c4c70ffa49a41c9810907c6286ca7b89512a424c744f99275131d1cd61858fff055e44fa087c589021e0772399c109096649ea370c30b06411b2602e88f68ce70b64190463f86161c1c31ec2db064118c68e691c12392463497c917a8b6b1724416459d8f5a02fc21b459585d2172436b458b85d2525a083c107145e41c40838a2f13ae2aa42c483e70b162922297c237062e14ba2c5c32f065a060c01781db12da08f44d28189052a27fa297c32f004e007c1998701264212f434080eb08dd08a60f0808f0451041e083852e8aef199ca224573849e1462083c10713ad15be16f83208a1b009c00b80be820f15bc16c8111004e005c060850d020e14642b8c2b5064115be02e94b3155915b638787ac8acf114c0a1442d82060fbc21695828ac70cb419984af2add151e19683332a551506175811c8a7f12d408e453982e609aa297c13b1145148e16c94b88a3f12c412445198caa145e17282688a2b093c18891e68a270cb41998661095a10da286c70d020d135e35f8109096a49ea0d9c4a5095a12ac246848f0662106c28484fb00ba2ab426b81b30baa133c3fe926910ae279428689b329de49d45638a0f117611d454e450d85c201742868a3b026e23dc98e8a7e8a1b017414a8269049e283a0d9c4d700ba14344f2848f091a140c00f948928d624dc900921f036645e2286c4d700ba299c281801f065a14341d989e52846482c8cc94891366068410e91f28a1b135ca86805d091e123428184fb003e005c08b829d059e279451d813711ee54eca9091eb02be505c50780c9049e13ce182828689af017453384d388be25da254c5b3247111b60af826a88cf22645438a5712c6117ea8688d488ab2244520807d12a911460578a56888f1624356444180ba02bc547442986022562212ca8f00ba226220ac7d50e9d103e064866708d50f2e44588b5117622721e4c31121110e8e064925c872b02bcacf439380ba223a1c6c76913650dd608484a900d10dce53687f112fd0d9e527805d112106ee53185b312e505f625c8466820f017455640cd94360cdc512403d83ee460a019c3790a0613ec197832d019a48b401981070b1d00ce196832f019a48b4083832d065e033491681bb0d461a7401e86df02fa07440d3808500650a6e903837d241900ce019837282fb0334197832d0536490491f91f50c42055c13c855102f90a6e1be9231245e47c42a7862102ae09e40bed4590eed00ce0be86df019a009c00f832d1f1a00cc1be9231245e47742a786210062512c3b388390ce219cc220827101e2471a019c17d065e0cb40668ff3004e007c00b9225248248fc8ef80330a461884a25876d106a190420480c105c6447c07880f906cd00f6196832f019a48b40dd869d0d46069c0118027003e005c01e803306fa490491f85230c420e4c8fa81d123be512c1ba876d0d8e1e5c41a8717277a190418c91b108120a6c06080f904e20e341b34393865e48fc310815704f21dcc3bb88330f2e18fc14d86c706321c5a0bec027002e0cb4199817c807b0cb419780cd245a1a743518ff32b5e009c00f801706664894918922f007a4774a0c91f10ff603ec21d8441235a471c07880ed061e4bc40bec17d018900f6196832f019a48b434e92310d4648bc3108023004e007c00b8031289614941ba876d0d8e1e5c41a87170c820c64204829b01f200f413891c701820e3609980ea870f4f5c20943758062512c292876d106a18fa1b9c0cd01f60cbc196803d06fa46c21b8c0d101aa23921b3c0cd065e0cb48e4837d238d0d9629290592895041e30d8338819b03340dd861b020d06ee196832f067106d625e84a282fb10bc25780be82570b6489f410f89f6005c0be945505b205da083c32f065a4542066c32f065a0334ab1810722cd0336197915f0256)))) (q (q (ReplayFast.packedGroup 6 0x23dca9093c1141d096e028810700d2043c1f183e709921ffc3a8849507261104243884d0ffa215c00f80470a06009c00b82d120aa1b3c31b85a70646083c270887d02620b9c14a84d7023a08443b480c504b60adc4608989120e51ac87744e183961366941837385564aea191c107021e13243ff884d20aa0b44367851d0ffa215c0e5832306e6246414a94c1217200cc2a486210bc611fc14c843b113a218c33a9505107621943da4393820e109451d800d111e04c41c944d78ffa49a40348051020e043c0e588fb263a54844da8a152a0a1432268c2cf0eed0e4e21288d314760e4c4de444f86020cc62f5895880d3072c198844f0046138426c84d100d20ae437a444f810a0cc601380170662008c09e84e109b21344060844f115202bc546444fa012401c93d4331884a0cc451b43eb862608d2198cac1111610944498143096a0bac26b8109020e1afc0138017066213343fe926910ae530433386c9098626b439d844f08f20fac34880c528522072449c107026222a43c98a8c9117134c083888b0262132c3ff8751088222a2445c10711162b0447884cb2a421ff49e08a069117235c4d6813105e62b0455c88f105a221be9ce9367044225621c6c38d14fd218e2a4832305a21b3436782950c42164c484851d0cea1da441d88630f69209e21291d680bb01742128a3b0e1228da3d9c4bb0ddd1cee19794c10cce11ac064925d11e114be3a0852f104d134e51b842589a61094560830b02761ecc46b442589a605040838425039613343fe885726a626b4364c76914f514be3b4852e8adb0c0c3dd4513860a5112284d197293e4882269c4d3084a1c4c16d861728260c82269c1cb084a1c4c0a08107021e04dc26982db281643a426687fd24d2215c09d88270d921d0498f8769131113ee2c481da89a718f421244518dfe4c42212c13b0282041c21283e309f6114402e84d288a313ec0a08107084a0f8c09d84c90ffe1d443e684512a5e25844ad839d129215b44b1892d066e5212228c2d311aa045405484510a261cea27dc141020e10941f1813b10f2224c26487fd0ffe49a43a8884d026e21bc98f888b0fe2534c4574425884a050408388e52966142427d85d700ba25dca8688d51146299a472c13b1151109609d893111ca1094258870d10d22732472c141020e04ec26487ff0ea222a4472911092630504083950d0a1213ec2ec8141020e04ec454805d0e76134c496c70d078d24ae18184ea924b47640e1915492430b7ca1e491d86161bc248cc95514821fc45274915912e21f645a876910f9243eaac8aa091b30b4c88848bd916a29b446a897e90df236443788d51179243695a86ce921329fc52985b312c123fe00f804724f623a615982c50002082a0e5c1cb119f0144083489982020aa2411c88f0b3a28944de8395208201f44a8481f85de0c82066c0cd142d143614c893c8397207c08788e911fe233c51f850d0c26183430885e1099a1ffc3a8884d12120b840e582f505e60bc447d89b5142a042c0f2889924e9072e51f8503003e243408494ff10460b4436693170c6e0f04000815f127a51ac0e581b123f924361e38826921329b41b9897f158e2354a7f88b491ff1784abc86bb119e23a42f090b912b2133450d88d3054a0bf43fe87ff13e6215c3ea86e314420e741e9879d087a461c51548cf8a1a207c309810f0bc2224447f895906060bf409b88ce91ff04dc47d88912a422852448c2d9281522161f388908a1b143440f810f0bc242e44f6450d8a1a177444289bd103e184c08785e102660b74a0584cf0ffa215c47f952111f6240617e895891ff2854a7088ce8a1b207c306861329fe2214474881f0c261834a7f850d28360cb44e289cd015e0e548d783b32371134e53384d3115d23a61f1881e86f745741bd916491cb0b4c4b948e1911e254446a8a1a86f70dec8ba48d79152017455c48a386620cb4ad0489d92022474a7b893686eb0dd4042481fa20a021426f881e91330004106463d860e18f2433c95929c2219a434c2e52991219e17b88d290930b4c0fd81168dc31bfc16f86e08817102c3ce4839815e46d2413cac700ba22d2411ca3b21722b1a042c085020d207e0118107010a44123d9c2df0dfe0c820ddc027002e0cb4199910127f602fa042c085026e06ea399c0fb234d1106220925e8377043c51b8085062e130408586c10a06007c40f8683282a2ae426582d10f661ffc399884d0d9a1b3c31b81bb13be49d4978824f1fad20661689316810b2064087881b1032043c36084c5097a021423c81430e6613141f5481f821e207a410d2bd0285207e51b881d852a281a40dc8f1146e1d6c54c481986161c14339810f027622a4382830b06420b7c2ee48138e0a20461858672901b0c2c341828b055a1f02403c2cf26cd1fee16893668f831c14a0547b380ba22a23d8c2e7250514be43e805d13651156991869f1e810dc635486a108a506ce37c838e821f043c1b881b300660d9c1f183e711220b3c22a41b3836614bc262856787ce11fa0d9c10f06e21c0418c84c50b3a0d9c0d9869b0acd0d9e01983e706cd06ce08783710e0214bc23e81b3113a1ec43ad907910dd06ce380810f065a0ccc26487ff0ea2497c0548437090e06ca3d8c01f004e03c4197889711222274445835d01aa472a2cec027002e0cb419984ad0ca6) (q (ReplayFast.packedGroup 6 0x418c04a90f082b7388467985b31bf102560d581ac808b056c02486a90d8601240e580010d8a0b1415981a9008a14a41069087000202548218c4b03f2439a04ac00104b5011636186c50352072c00082c505660aec30780950a0a4ca42c786150e2608340fb804504b706f40e48f4e808b550402241f7829e42c44854095801a1b0c36281a90c1e1afc28888e90382421c47482c50576156c11885790d861b140d4809501fe072462c41a9801a54fc0d441cb80020acc16081c38d46099a0e0c529038103fe00080ff20723e640fe908e838318542eb41a98afa4ee20adc0490002411c84581bd05660b040ee815b04ce422c000904711d2312c0fb8fa682b71a948714157838206a483340ff8002055c07f904a82af07e40fb8faa81ff07ec7c9409580023d4c7a78f771ee6087c0fc8cdc80cb3be46d985eb1e35016607f8d9480933e0c032910b0092016486f846306590166000890320a50126000905300ca442c28d805900923e0c0e191270a8602549c090df06fe4d9407c80fb102a40cc8049333013e4f6ca1b409580ca449c356910b0002414c7c181c320f607640ab81cb0ee60e0496d90c30076513c8044065a1ee0194350912680cb003402c80490002414c7c181c300621b14160849b0d4e4494a2587670c0a055c83d814f0ab621140d1405980b2096c0068059029e000482986c5058a1b0c15982c100ca442c2ad85110a5a14a4aab95b12232426c10681f919cd019600090530a363e0c1bf81c300624b8202cc2710002414c7c181c300620aec160907b05120a1c2318094809300048298f83038600c415d82c1009209c402c806520f60a1c0318095a1be4e343b992db2896449434c815b22150196024800120a63e0c0e180310d8a1b0c24a82bb0d82063c03280610336065409790df09ca0254885837f0a8a32846318b9700d21ee204ac00120a63e0c0e182b3058214b4aab95b118e9016615d82c10512018414540499f060124030832c80930124893805921be164487b4059a0f6154c02491270002414c7c181c300621b0c36090f70d364494a2587670c0a20bc02c903308b23f8434a82250aba448a024d07b009200048298f83038600c436286c1269a1dcc96d944b224a0cbc0318fe121be0c8c04a81cb224607643088fb4865f3e0c196c0f920650c8ead8938921ed096e9c090de83970aec160866705124cc20ddc3fb08e210ba089c0af0225046e15e82af04c9041e0068535122d0216009937080db02a492f40698ed2499c98e405d871e1a9494040518e121ab2019c24f2021008e3339278803f0bdc40c4017a7de1ffa006c4250396005c01181390262041c042805108ea00cc18992bb00d2003400f8a3b00ba167200fc0230272041c0988017010a014423a803303960c4c95d806909961ffc3a8801f065a0ccc92f80a9086e196c32985dc80d310940e5888f116a21e417b84cf0ffa202442b873107964ab4120950510e900ce0118139020e04c404280332a1e2452019c0230272041ca87803280a3007c0118131002e0cb419981bb086100ce0118139020e04c400b801f010a0cb4199852f0b3a194c21b84cb01521ffc3a8925f00b9009e18992ba803f008c0988017095a007c46b8017095a008c0988366803f008c09c8425002e12b40428131020e12ac24381cb004e007c23a84cb0ffa1ffc42b87510a5e0c4c0978233046a03c40c481e5113a0a64470402380460dd421280510285008e034801708ea005c21280230286151c05d89ed00da109401980690236285c1f384d28237008c083832f019a043e3fe84cc819b49a442b925d081e5302036c4250046050c00b854701762322034c8cf002e109403484c50286158c4644069802e10940e5806914e60144083814309860424257927b121e0aec162808f046a2682034c10300da005c034847b020d01a626587fd24d2560c034406d804e007c0768017084a008c083814309860424257927b10360f8c1f386b70046041c019832f218e10fc80f4069884a28fc469892b1455005e028810700d2043c00b806d0e8204c421284cb10121cc43fe885714422a0446d8a7f05ee493443394c1273a54848f582210cce27e406489c72852267200bc069004e005c12d8051020e01b42128a2114e21e4c44b406d80d2014408383e707c613243ff87cd023603340368a4509a20c8c442406d80d201441f383e3020e13243ff87cd0236033435f87510ffa215c00f8047021e10941978333006611fc1918143097e461c93d838d208222f4a6084670cce1344036846e871b046c35f801f008e01a41f38051006611fc2128323028612fc93d918707c6041c26487ff0f9a03343fe8857021e072c197833313da53043b48667130a11bc189806d09a24aec2334323823601a4013801704b70bac82680c50a7d03360838425019a286c1ce8709076a208c2d3882c82370144083806907c6096c08d8393091a23fc413411b871a096c028810700d20f8c1f384c90ffe21343fe885705a20c8c36788ff0b4e12dc08d84e10262084426b82bd056e0a543b48989202223021c6c25b00a2041c034810f084a0f9c26487ff0ea21ff442b9269065e0ccc51d8ac7149e1104a608033115e199c23f813108de0e8c47b425b80a2041c034810f09921ffc3a887fd10ae12541c9844104b62b1c457838d0262) (ReplayFast.packedGroup 6 0xe4409e814f02a618cc344828920da183c4624633936e03ac16f82768c1f0e4409e82ab05de19343a792690c8e053c96880c902490e461c889c9029e007401289d102722314319860f027e0bbc07682770a06531c4db463391020e444e4870b118a18cc326874f24d2334c4db84d7125627a2326c8810722272435f815102a61814164911b13760c14323c0eb136d18ce15582cb05be26ec17a86330eda1d72319c14f02a6334c0929021136d0e4600a80252a0e02fc1c8462f8ca648da1c8c70b2836194c23d843507221ad213ac4bd286503ae0128615003a09d4075813704ef0a544dd4275804a005430a80bf0c0a053c0a8815304ea09dc16482ef052a26ec18383090616260c46289e901a24c7c8d1876304f2217c8d2821f0dd109de7f482771fc909d6302861504ea18bc13c82770a0a143c4408295015e26ec4e483090c664a1423a86c10d2a40b2317c14f02a2054c14a80f71376403c18482c884eb03dc30a8605029e05440a98275201e0b2417788c5110202bc8de862f139109d613a86150c0a23144408295015e26ec4e4862f0c6705440a9901f05920c748e7462f88ea11ec4e887bb13a5181600a801d004a042c0848615017e1814075862f118a03447f180fb1e9118be30281090c2a26da302c2b90216053c00e802502a6181230ac015004a054c0a6826704ca196c060460f82121afc17592848c0b0a1c2f8d4d90511169633f86790396548a245c5b909161bd4243849325560abc2d2448b85560adc955848b0b49177e16392fa8bbb17dc37b459d83124bc22c8c2c30b210b0611a82c1045d164616c81e5060e3d840839352838b450c49281c5039e45022a6c6b90f3907ce179823d2a6106063ae8751223502762af83e52585022e0f69518807300e472f8c511ba500e609e8e6b1cae132c3fe9269011615346bd813b1c6604f473584cb0ffe213401c8e711ba60b8c82a86390c6e522c2d382d10d721ff49348a0302060bd4a84812526ce014c065809d053203e46828c8b0fe207ec0f98e4b0f321a449a1824d084a1dcc0c58181225100e609d8e33027a39ac72b84cb0ffa49a40988bf505ea4c74ac18d7b1cca374c17584b5023a04f4735813b1c66280c95e90d92aea39cc01c89591c9617842e685bd268602542128563833208ca2abc5b309cd154e935931c88cf031c37940218042006c233450d8d1e1a2c04a450186ba0e0a273c2d129620c6a04ed283072e35ec11f8c8a80ef540428084ea8073169c7358e57073a13343fe87ff24d21f34a6683b5007201dc166809c80ef169c26687ff0f9a5334426948b1ce20e741da80390ffa49a403b809d9a0a02746bd808ba63a153203bc039099a1ff442b9269140a280403b813117ea1d6c9b3939d24ba022c7328241019603e46e98c8b0e52314495e8e5f1ce60cdc3a48e3f09ce163423c9166813b169c26687ff109a522c73887fd24d204445028a0103e2173c28692bb062a0c4c7398bf50d764d2c081925d01161f24037809d0e4114360f282eb0d7e042450185e1217239cc18a8375059218bc36c86ed0a1915360988bf4820f0794083454783ca4aec083c22f2506041c10545458ea22134a0045438152569229fc4330bbe10ba297c4bd0ddd149e3a8884d0e6e49dc366451ba4d24c72288d48f2639143636082c90c661be4379450381a6152a280c7e50ebd081e1038209059102262ab8088891f1b64243848f0de64a14123408383f6020a272c2e50caa4d8a270c4ff049e140427a821289bb0ba4a3691e9255616fc04a40c78aba4aac2cd80c689af1a0c38e44d38b36157c04a44d18122548c15682ab26161bc42f981ca896f494c13c91fa893f0fbc222449b89724f9224ac5370db900360069430891b0034aa64467801a3de2231c00d1ea911060069550887f00348ff4425801a3eb2207c00d0c8d0f2e00692fc87270034a43438d801a4b621bac00d1e790d9e0068656866700343ba432f801a3d9a196c00d1f21061600681848647003481f42c7801a1a32123c00d048d0b060068916828b00340a2425b801a530a109c00d17d5083600685f083fb00344c841f9801a545a0fbc00d2a39072e0069510835b003432640b3801a02ca0d5c00d108906a6006934e820b00349a240c7801a031a04ac00d0a2100a60068028809312f434086ee808b0104a0c403b999a33ac0478ba8805700ec0248045005615ac00082b30d7e1b0416090b503ba137447486a504ce025462f8c7d18fe31cc6258c7901af08f400f409580020b0415986a504ce1c4c63d403b80760124309810480770b1415d823480635014145819c805700ac01880450002127c24a848d0936410c28d81c5012a431c9b2881725b600ec7fc944f21da512c01b854c805700ac02290a72702000482181c50a4e431a04ad381005500c6022802b270256d4863402b808a15ac024800101ae07640d4906300623dac00082c5093e0b1c1598495091a0b0424d8381208643b4853944f0056099487382130a9a07f46254031800215ac0ec8f6b00020b04159863704ce035c1bf9043218e00c4a2580950ece118c30293a3203d06a6022856b0002076406b82b3058206a41338c748353011406b856b0002076402482bb05821a5c1448c8103561c4c0d441ab808a15ac00081d901ae327a0d4c2951921025616082bb0512))) (q (ReplayFast.packedGroup 6 0x244c00a81510d7e242c1728ce9052a244200ac015003a244c0758391125d007600a815306320a0c00e823d03e22414497951b061a0acc38484e4850722e4141893b104e0bd40a7831b0f46215c319890500d2247a141c015104e22e417a814f01120c6c3d192690df213bc8f6891124ba0a0c66992230d02248a044c01d047a2414044892e904f05440a682cd059e23f427e887289df0c442774015802a04f44148913108a23f4431823d120a546c14a882690c722e449a882912261fec49340159052244c00a8142908b07c400e482f91fa244c11e850f120920a60a8814d276203aa3a2c7451051154e2a992ec89df4c84341907909dd148603e8fbd11a900de0378521006d209e1868910904704d400a481990ae49a440c8124903b0b8488f428d862a0a3240dd26910ae4d6c40cd4b50e91205e1fd847108d12056953920e8dbb12c436e480580a601bc99e47b98cfa095c14547a1895a194c38495230b8616e436c86ab055a15e49a880948f0f16cc3d047778d5e04b435a477587f6547a3b9c65320910f0e175956c877f0d541ab83c3077e1064251476d8026003c07847678c261c5a3afc0f70229151e17486bf061a079416192f50a8d1d0616793168b4b12f434086f9062a1bca268c6f90b4a194c268473b861a0af412b82c08e5353d42e9928128ca083a239c31108e5081e0008206808b00040224721821641d2159c2b31215122e37d848a8c5f12b4317449b88e2126a2eec3150bb9008600980208e3b0c1497841bb894a06ea376c4b129c50cb615b832c8d9300e45a444d78e06135a35bc5c11e51095616b940084270c34109410d821a0952354c2e729d90e36186838c8a5714a4295464d85d240d2196c2c50659061638081848c8f12f428686f288a30b7c185845088cf095c31a44518dfe119c22846158df20242302c6fb205117c61858705046d150e0f2947e89df053ca92439185d20e4200ec4ef02a205349d8801c874706bc8d0821d24050076277801d029a083a00ec4ef02a2053400e82ab041500762d3808102a2054c00e86bf28d100760a6815109fa0e8c170801c8a170c5416444fd85ce082a277d53f11fa03ac14c894e891b4d2c11094e0874705440a6820a806f00dc402932e87231724ab24089829e054404442ed859e38ea159c9bb052626da146c4bb0de9055e3068232803b00744dd40ff85ae4c5a044c3150be1007600e80150c8e0c640a689d313c2022426687fd0ffe49a442b8751109a497c82a80a90c6e03fc4e89583118a0c3c0ab89e90a16398c1764157829e054ca608667051103fe24683fb08ea48dc34488c5090e0e8c23440898632055a00ec647003a0acca86925e803b274c00ac0150c8e0e4430a82e1003a25d427780892a6229941ef8ab4811325d4120828c803b191c04482992a7e0072044c647002a0e4430a82ab05c213f418c83910e221c0c07f808889fb0d0c18c8391029a08dc27e8543048203fca9f83df123513f61f084fc89df0bd417b82f111e62b0c2778a0a8a8318dc2a044fd94d20d0c4bd4089829a150c55e40258e0608da00ec90b11fa0b843544015803a1c0c25d925b02720fa401286f30cce0e4400a84fd029e0534302865b0d6a0f9404446058c0a23b454a85031511009615586b6802b1c0c25d80152a5a185200ac015004a053423d80c10c991ade30a83908c9b1a6c135401d803a0a64146d53f1269007600e83910c8e54fc14c8139052a22e4146891081ff053c0a880ff288608c22a1d553249a18dc3d2854304d500761c886150556053c00e802502a60a543268a108d53054c0a6868d84ce01fc132428d85ee0b3c0a7815321de0a34155866721310a360a78153029a0a3414480c905560494132875d01524eaa326c287027203b2323c8ab114a0fa444f864d0c8e22c232bc5872b2d191e1688151029a007c48686470b4e498c440464d8e02195c43590790c99195e18c940c8c9b0a54443464790ee0904a9f88728a17042c2854633a67e5382307d171239e03d48da44ef861e053c0a980e709dd181617a82f1119517c62fb82308a8302a4936450f829e0544189822e8a171b0418b9284856718cc4e44277896a15020abc277136d03fe4d48971047a28ca075c0ff060a0aac0ab813b01d5055e07f8157060a252c28582b31221142e1828307130e0aac0a78153029a08ec133883f0d4613ce0a7814d2b52476a159c60f1405070e2f5808f0f0d06be2f085090442087c8c94157835e055c07f83052a4226da0d7c0ff061223120abc39113a5051e864874e81ff051c27982b306421c4c28584fd0d7e175c07f8944828f13cc1598153029a051c0e18320828f50fc279814705661afc0a9814d126a04ec133826500fe21ca0a3c14f029a051c8459039035e415a0a3c14f029a051c0ab904689e717c416c953f09e6143a2f8c32102a2054c18f8605059113ce09b84f3052e26da287c2d9121513ce0a7801d004a054c18285f1029e054c27945058e061cf2246c14f02a60c3c073868905210e4609e83910c6604f409c8505004a005405f801d1392231423d848d01da274406991ce8a0b1c444ed4391827a050409c8390891b1294285850509fa143c1fd843107c20f9424643918722053c44089bb118a278417a959904ee032406989b725a22742319c0af1101183e2c4943e8723) (q (ReplayFast.packedGroup 6 0xc941958327065218bc2959409214642747f6845701ee4052201c87311150e1e192832b070e132a0dcc00b071206e41c18aa7070641344ea41b987062aac0dc827987062a9a0dcc13b070628b4395810306560ca40dc85e129c2153442d41b9870606e43d1884b04f229d21ecc82b0ce909e616882f706360e0c03489a304f2297c3f886cf12d60e462d387b084f30e0c2a1896b048224a4a82829513f906e61c19269219227f453a931d2782268a0acc9d52ace25aa0a2c153025d00b6098838880170e2407a8383001600b40a2815903722a4c2f88a2c83731ae40dc8a2910e621da0dcc6b906560c9c19484bd0d0217c451a870129de01242298a1f131a1784468808f0206445c1ec4159953617c451c4145828a2a6c55b8681097a0c9c194870129de01242298a7d1362219c2f088f5011e0f649648126828b0e0c35c8145152604c44738aa7020612f41c1832706521c04a77804914ea268c2f0808f09c21f5c1ec4145910605140988159062220ba0acc2370e0223ba0a2c13111c500b607a838900162b141c18aaf11061f6a005c02d00161be45358a9f05d60514548925713d505161c18aaf064a0cac26587ff0fc6104c0548690801700b4a7f800b14d6171c55f400b85d600b40058a590c0a2a5a005c7b729fe0bac04884b510d21afc084800b097a14ac0ac827708064bba016c7e7005a1be455f402d8fce0eac17584b5070653fc3db802d157e002c4408a928017191429884f1064a002c27683270d0208dc0248315072205141a4922923de489c33888430ef609e40dc93d48fcf0c941958329105a1dcc824814f0e12169c31b883f08221f9c3e883b4907f2a0c54887a18be601221c4c38311421e8435d832b065220fc1c48137111920fe1c188a10f42221c43680f5107e226a1c4c38910d91e861c188a11166222443680f5113612f44538883115a1beca77887b0f422252444c0f5113604dc446883fa30e20fa443c6bb10e5220e0818329065621f635c940890e70cac19483898206502207ac87d01a603d4439887d01a603d443680d5111203241c4830f110e22cc28a8882910f568c2bb888281eb04c407a4881864a0cac19490c1217a502207ac0f510fa035406988df119a1014463487d87120c9c19588810889103e256840e8a5709dc02180d906b214cc1e140f581ea0e261c1852b11ce04c445040f590fa0c94443838901ea3d621c4c87d110e102421d8383071211fc07a8f64871321f44438327071203d6265832506560c9c3fe87ff0fd21f8c22280f508250e267af83891ec9222e09888d0910f1aec442c32b0652502243ec52b07060cac1938885114222cc43e886c910b221c47c8383155e0cac1938885099627ac33387fd0fd2111406480d50842284a443c38306560c9c09888e70996231c3fe87e9088a032406a85151199221619583270886220695284ca90fb132c3fe87e9088a1fbe064815c8fb704c447c472b8262239a295c32b0652040c069852b0fde1cac3b28125054e1f6a43cc32b06521aec3e448778266238a3d0c2ff0f410e0e0a0838307d228d243ad4ab0fe121ce446813710d9218e81283d28a8321343a887370a824faa40bc4b9102d1f0e127901c870704f41c187030f860fa44538101070612ec1938329027229e447782f50f4226aca7485e107a61f5c27086b913ba1eb455b47c387d2218a323c35503750e0e09c83e5064a0cac193832907d2292c55f88ef0d760bdc08186470f921f0c07c838290d7040435d832b06521f243a7911090cf0bcc17a88be90c7218c453486586a24fd429b86d490c7209c545484585c652e241fc29511111e8604787a0905f0a54466482991be209e192832b012702bc049911a9047093c83647b38fa20eea3d0c32706524b2c093464782060cac19484850eca04922efca8b0176277206dc32b064e036c22287ef0eca334a295c32b064e034c222451785ca195481d450f8c6e213482a41b7a2ea06dc8fe4231861a062411882bd20391436286923506fa4912286c38106fe48aa246d26910ae1232279c24f0a2d13be2e486fb29fd139616d943889c30ca4195879c878315f40af92630a560f040f484dd8c9202221e2c3c527e9134e8ab81b723d910fe97d843e89a3093caa14451808205d2220c7030f6510fe7a0852f01dd005600a87a0884b0054268440f802a11421e5c0150c8d0e4e00a85de87230054269438d802a1432063c015018d0dd600a84dc86cf0054270400d802a0032191c01508810c7600a843e858f005421242b3802a103a141c0150795096e00a8392848f00541c64213802a0dd2106c01506cd061600a818483fb005419141f9802a0b1a0fbc015048d072e00a825a837b005410941ad802a08320d5c01503f9054e00a81f8829f00540fb414d802a072a075c015035902ce00a80b2812b00540d54089802a0252014c029002b06f40a78153002a0a2441480ea802b053c00a814d107e0224351957305060a644dd4283863a02220dec14f002a053441f869d011105462f5822881ff41340a14089802a053c0a68089036206f48ea40eb802a0a6414b89f0811313cc00ad53f002900763408f40802b20a44898015003a24d4411892701d624ec044850f0262241443982f301fd03ae00e80151052244c4118927126a0bdc422882f01fe04c4439401d9052) (ReplayFast.packedGroup 6 0xb3c59a48278df247a41ba946d042619fcac748058cf2084a3f3c5cf0b7e02223a1c655132915962b286948bdb1abc3a186b4876f0cdc1db43d987b217b23efc70729dd1e463c8872a8d4b1a9439541cf839e4d1a0ecc1d90d4609aa3eec2951a011f6e28e87cb8c8220d438d47b58d864bd23d9c2f705ea30ea3bdc6210ecb19d43f0871a8ebf07e42294007800e20121b4c00706d11c6600387188e57001c3ef4725800e1ed238dc0070fb91bce003871a8d4b001c392468d83ce0a0a33dc2951cc919c698e8ef88c9b0b6c0064635a63e394a272c30709c9181617d80d10bbf02bcacc456389c6137c919454f8bce1b8c2a783d287870b8c12794b926760f0a2a1cfc724ea03c2295c58925e5148e38986728a43187c73344ed81523122274d3c10ff9131e28995810e39110e1ce931d011e17aca49432785ca169c369832688470b840af824f0d19028e0518422884b0bdc1668769047a4982211c06101e10eee2f590b88713093c8a5432b85ea08f4aaa931c81b70b64127874701b50ca63a7884b10921e32193c26d02aa0802192c6670a2509e615b9010828b0aac80840db8eba216c3a4935b0067199c0648512801b1c4ca05400b860a00ca003c4c7000e00340058ac4801b003400384c7157e564ca91814514d5003600384c7084628f406d8a90800f09e400680070e7a1c0454580db04f2001c39e8701084628d2003c00d04f20c5c211832b064e001c3fe87ff0fd21f8c1dd89cb14462a0c14a844313f6111433380c928890036006800b0651003613c8325064e1be4a0d8425095a003499184530c9a166c2ec8533071248aa194c279084628e414a8a0d20f21c0455b400b80161ae427640078996001a13cc00b09d2001c080832b06521484471827910fa23d2290c00b09d2108c468800706560c9c26587fd0ffe1fa43a8844509e303dc92f4279800e13c4265800b09d2108c46887ff0ea209e492f44f189d2108c46888290015100620080888847001c005832b0652108c27886b902025022211c00b000e040419583290a42148c21194088a4713a400384cf0ffe1f8c1dd813711bd0eee1dd800a8a4313a4263813711f113c6274813711e913b60808885000d13a6003800b10e6132c15382a30ffe47ac3a8875e856312f415582b10dea16841e54423895a0c9437f844b2182108c87a44e18d12144a1a3c65b068d131e003800b06560ca4a8a933481e707e4079414580160c9419485a70b920512233c65b0a450eee05784e087130ddc0ae43838d5a15fc233808884af0acc356857f278a02220dcc68324b6124402580f326d217cc2f7814d28560222025c2570095056635f8249078e0b9432a8489090e170c2dc848f03ee0ad431a86ef0be605320a2c97d00fa23543d98754802b00542e185b901eb1a1433d808881b7209c00540078706001c0dc8a84800f0e0c06d8aaf0016040400388790f45001e1c180db155e03d451681451556275432d8007249a0a540ac89fd053225ac1278929047a09bc4d18727093a07ac14141458706051452f9593154d05161c18145154d09e6054862e828b002c1c1814515560d0c4b58159870603d451689d5052a27f414c824f1252196c483414580160e0c192832902b21d543e8827912d601f40a283ba84f30e0cab389d482b3002c1c188d502b106e61c180f5145a002c16780db10d62aba003c38301ea001c00541458b4e548a07ac38301b62abc35d800b02020cac1948a75028a297c07a84850e9e1d9409b88e7263a23544d189d50b2225aa0a2c38307c62a9a07ac38301b62abc07a814481b70e0c0dc8aab01b627f428b89d481b70e0c1c48a9304f2036c4734279870606e455586f908a619e433f8279029a0f1c4ea4457809a4e4a225c2df0dfe1b62201d37b05050e261c181b915561be41c4440188023e221c4c681097a0e0c37982ab06160c5451689a307120e0c0dc8aab0db212c452f86d700160e0c0dc8aab0b4e14844b58595154d0e261c181b9155619544ea43878bde122a0dcc383070e0c5c26082790e021bcc11b866703722a4a1c3c38311ce29d41c18387145a0bd400582d70d72040419583290f921e743a787a310961d7498e89a30d9e0c6c2d3884913aa508c4b5438780161ae4080838306560c9c19485f10e0a2a4c1c388e70f961e74396875d14ea334c4fe93690bc20f4a1c3c3830be22a4c38284530cce06e63f7800b0d72040419583270652112a0a2c13711cd03d6081887881b30b9c08e408b897e0512016c7010091002e07a8389001606e4016813b01161aec439888b06560c9426587ff0fc6104431b86bb070e02a443982950262231c42288cc81171aec439888b06560ca435d94090542132c3ff884d0d9a0a9425084f109da13a414a939b0c8100b600581b90d7603d4045802d10e6238a045c3890276002c0dc86bb011628e443988f513c60a544118a0c8117002c0dc838908ae100c06c808b08120f8c2ef408b899e02a43ff87e309c20bdc4e587fd10ae1b9c2f084b514de131c3b48a8b133e171c045856306451386192832b0825131e3fe885714de1da44e5899f07874d0c16340d981521aec192832b0652138426387fd0ffe1f243e683b50b4e53fc1e180d90d4a428a270c38714aa31444e14403801606e435d84030711115e1c482eb0d22002c0dc83890d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc426948b20aa169c31b83971665240e4818905885613343ff884d29160a542d3957f1bfe22846e549039c0e208c14a8e5891f70e741dd84cd0ffa1ffc426829911f62e3c57e8b3b11fb522c7e6905491f721343a8843b0202497c88d80ab052a23ec1a0c6b9291641543e485ad068123ee71288231ce923e647c88fb11f923fe66a8da906862c7a47ec4cd0ffe1d448c388ef11aa0a5466748fb96220bcc98b823d230e0a5444a8d0491f313343ff9187112a23cc47888f7852a374a479c2950d9123c61708295039239c2477c295162d23a63c98d44915f20ac474904109921ffc3a888ae91d32e343c98f0e871704c41c548e185e623ba1c5c88f011a12fc1c588e1163a13346cf87ff0ea2446c00a8d9891c323844748b0716d210945b948e991d23b5447a8d2891d30b3c17984cd262e1ff411e88570ed234ca470c8e116d20eec5b948e191e223a447048f1899a1ff43ff88570ea21da492f8dfd1de2559c453438b911e02341c588f1099a1ffc3a8862f162a0a544118b168c5f235492f911b015218bc66b48f191e223cc5848b7d11eb0b3411e957091e707cc26687ff0ea2497c88d80a90c5e34d2478c2f3077613343ff88090ea21cc44768b1311df08f495648ed83e6497c88d80a90c5e35121c5c08d097e0e2c47088e920822cca474c0152082239e3c98dfe91c32de4002c4cd0ffe38143a8800522363bda1c5c88f011a13343ff87510716238400a904111cb2c5488d8d6291c313343ff87510776005482088af9676446c708438b899a1ffc3a8838b164a497c88d80a90c5e36b21c5c4cd0ffe1d441dd838b1676208c336c29516990e2e92f911b015218bc787408d826202341c58d83143a2d4c74b83f11d320c044ac84a1099a10ac2f285e90ffe21349f5878d0a3a18843e543f1912a3a521c5c08d071610ec6c0898b1b1a2c641ce86b90202362c44a8d8f099a10ac3fe87ff10ae1f543e48751109a153c39b93eb0f1a02ac311851d0b521e54395438b811a19b45a88e8b09921ff43ff8ddb10ae1d4439b873f01523a0c23a865b086a0fc432d847507f612fc340801d06da11949f1838b0d610cfe35c839d099a1ff43ff88570ea221343b48b5f02021e349f587370f9216b431180ab067d19b61ce84bf087613243fe88570faa166433683fb08ea23845af8409073a22ba470c3010bd61ba41e98667297d22be08084c90ffe21343a887fd10ae1da475a86b90e6e4a843c694090156188c28e833e8cdb166426487ff0ea21ff442b8769115d166626487fd0faa0e7425f88950d0200742f083d306b60fcc1fd953887e713243ff875111610e568fc88d522223442046c131011a2d441ca80151d0613243ff8ddb0ea2410446c8d0c87e31da474643959d1202360468b191b1600546c2839500fa0a7e6ae904119a102364728709011a2384596408d802a023414f8d0f1d1e0ece03e8394853f1c2444784bf073a13243fe87ff10ae1f543a887cd11aa346c67283010bd6545437483c70f5a0f4c1f686670b4e34441ad94a908ca0cdc23c8d0a811b1c24447888d2082165431b8ddd230e0e7426487fd0ffe1f4c6ef8de91372371442b87d50ea21f8c057811322220c042f595150dd2526420b807900ea0a7c1f883f30cda02341d9833b0b321a92472c88f1d2a23948c38eb3120238ca472c5eb1d65197e172865f0dad005623a80152a45182e305820e91c716b439548e1878e436432a85c30b72237e0a680f50af21ab246dccd129ee360246bd0d90cb202220bbc177008209da467c52d086d134e073815c8393213446741b189a607240d841c7838e476a467d4a12af914268c390f9119d073646b8600837f07340df91e4833f067ca53855b0c390e8e1d1850891af07a47cd41b58d8206d2469c4bd20a12346665874715f9233e8c3906501152336a268464919713d49ff48c9860e079416d929b0a6a013c2ea48c7a8e6083a462c15f1f1a49f2460d2b126aa11aa45fc4cf0ffa49a45df931f1ab506be0d78958917b032427041b18362453229ac2110a6a082a45cc19501d24b4245ac39d25160ed2459c08f2a1122c65ad8e9d0e7e3ac2457cea116be1cfc75a48ad8caa14649bd932691574dcc99348a98fce0f1a1b6c3fb08ca018c9bf400588ea43641fd9357113a1f9c1b68004839f073c7a848a7815e3b7a191c4b10645229625e86f924b5228e8888e1091430fec44fc4752a3d227623a83fb095a0ba4329862f26264a04a2e42b388ea536c23a86850565226e384838e912f445410748958e021cf2449c5eb16a5223e37c873c911b1724a91450b8d820794285488b8c36451a444c08f273906a6108820f008206a233bc0e901c200a2305c3170b7617141c683cb0c163d022e8c2f70cee1ff20e7c5d10b8202220dbc1cf036d221e32a9280910b1a5c13448839fb6118a440c001213d143614a8dd686f714341bd42b387f60acc07a834b253d21f6072815303520e9a43dc011018a09da43ccc43174641845e843d98a92522c82a82950b5218e41ec48779c0e0eec6b54873988e16d4622486d8bee1faa435c667260a08ca433c1f9057d211600d800f018920fe2aa8232906b0a546e7482b85d20242051c0a3045d19fe93087688cf30ba4957448b8bee122ca778487057e19fc33c882b029a50aa417d1e903ed20ae0fb958e9053) (ReplayFast.packedGroup 6 0x41346ae403b91aa0a7a017c02f05e60014046803b01fe42e4ad184cd0bd617942f486670ffa2024934873111c20a6430f848d263e049400f88070192035c703801f217217ac3ca86431961035e3648d551716331c710944502be035a30fc4cd0ffe213430f8bdb099a1ffc42695a3087623b492b86390c862ec231ccb9917462e6c45b948b20aa0a5431c85ad0ec923b626687ff17622b5c457c2e10ea2446c92f8295015207245fb94b90cb630c230fcc4317c62ee447e8ba081ff00ec0178005011a03fc30f939d099a023c404873111c20a647048d3f0c8632ca439cb8f15fa2c4c5a68b3b20aa057c12782e121c1187e6238c1f0aae2ef45f38643046f0a645d240ff988a4e74266808f0ffe2024426873111c20a6469d8e231e4a23f4664403b805e001404684c5046e4e74266808f0ffa20249348731263e238414c861f091a201c43980ff028616d401d48738d92381469d8743195d187e0178005099a202439888e10ffe1d4430f870910e633dc2da88ae90e72384820904d1a6623b4589461f805e02340028237099a1ff493488090e620a64470931f273a023c7048d3b19661d0c72d433d95fa2c4c3a18b4c846f08dc85c84cd0bd61ffc40487510e6223846128015067a2f745d4911b0b6a2b3219ed041209a2ecc88d8ac8846f1b1c62280151866133c3ff88090ea21cc488d88e115c621cc5de402f899a1ff442b833d0ed2377486c861f12160cf404684cd0ffa49a411b935b01924c7c24683010942199c42b87690ffe23e47408e97049e53dc96894451a1e0aac15b874716a6495c32191090ede08449d781cb08f215e40178e7892170cf404684cd0ffa215c3b484c51d2a03fc6ee402d8ffa215c016490397ae4104826954a867b001411b84cd0ffa49a498e8e9886770cf419d86a48c3f08dc1a0c4cd0ffa49a44814237811a001426687fd10ae3024016c76917f90016016890b05ea001411b84cd0ffa1ffc934884d024a032430f891105a2522c36685a70c6e0a641a08d730a2a35821a0c91129ee0d0499085150e0235a21a0c341199e0e5c63049119afa14546b548ffa642390a11bc005005a242c9ce84cd011e1ff440492690e622384340861f053223fc38087a1264214bc11b8c8519fa372c2f782b511ae241a47fc4cd10120bd43fe92690c3e04940648681273a023c0818e570622145471086b90ff60b4410c879f04eb092c1454005805a242c17a84cd0ffa1ffc9348751024a032430f8005114a09d46ad8d75257a446c58b4005921613343fe9269005a187c4048731273a0234262808f11c2001437d88ff264233f2002c02d12161334404873111c24e7404787fd24d2187c4528d05114a12f40028dcb257a2d0a485c02d011a242c60d87012642243e14a8bec921700b4046890b179e1c0499082951781242e016808d121624443809321099a20243988299121e245c48cc2d10ffe2134a4586cd052a169c31b8bd5072e2e5248bc29517ed24563218be48aaf0bcc2ab491185e624446218557177124464888c431227133498a92ec922308fc6218ba105a213343ff884d29161b342d38637072e2f8a485c02d011a242c45284cd10121cc4487c8e1052a2eaa485c02d011a131447f82990df208dc15a8ba117c61954483490983ce07a41d4402d811a00b45e184cd0ffa49a498f8d6f26421c046c548fb899a1ff493488fb0ffe213498f89059c6a1fc467c48fba63e38a2016c08d099a1ff4934802d264223ec98e87011d2923ee3808c04805b23ec04684cd0ffa49a425e86c111f24c7c5fd8c0729ee2eb4602802d0be617bc340937917ae0adc86c81cb011205b493148fb811a23ec48240078196001a482cbc3099a1ff4934931f114a35ba481d31d1d2923ee45288fa839b057c9788191039923fe277814291f7023426687fd24d223e498f93f7096a09245eb48f997d24c7471548b385fe22ca471cd1b16be0d0c746460b9d162d7422f8d18872b182c26687ff0ea20e5458294f716a10e5621583951d05182e7458b5d1d3e0ecc68c44d391aa33921c5d5871679035e15b84fc811b0e2c04680d709a6182c14a8d61104635ca305c60b1daa3b4c00f823f047a13346518d290ffe2134a4590550b4e18dc1cb8df08c17182c26687fd1012215c398876911c234ca305c4cd0ffa1ffc42b876905323bcc6558dfd0262057c7318b7289a7035c046860b052a134c6b9460b81ae0e2c046860b11f20b4447148f985e634c416688f5847a4c5a471c2f3262e08f444a8d2e8c17035c1c5808d026213343ff884d0532182ca4585a711c622546fc48e3a07a55fc578460b9bf632a40af860b1ddd1e5678288f51a79155e11e855681af02341c5813101ad0d0614a8d5a81af10ec47c834101ae23fc26687ff109a1e5459387f115fd1e5626687ff109a1d443fe87d510ae0e7446a925f2236338466f893f015642e4ad195150a9e522c2f186270eeb1e5447140d78eea23ec5bd8b7d01ae2c2247dc1f31a7e34ec69e8ceb003e568c215823f0cce34d462988e988ea14aa3bac2f316220eec98b823d16260a5447484750eea34221a0c8f911f60d046d48905163d0d061a08b2911de568c18780e70cce511458a4341899a1ffc42687510ffa0e7421d810124be446c05583411ad60a544118d7c91f723ec4818b7b16fa007c11f84cd15e6)) (q (ReplayFast.packedGroup 6 0x93c8088dc080a700142f8803307662444029403387ce00cc00283b301360a042f4c137179d00ce00283b301360a042f88dc1000a0ecc04d8281023e00ca140d335050204ec09b875115962f4446a8bbf174e0b640e442818be213343fe87ff24d221341408dc30fe24c7c670864d1afd0a0638984cd0ffa06bc93487ff023e251445f82d90ce60ad43a3813b263e2c5a0d7c30528160ab4808409b813606bc00285f1044704dc4a8409b835e244400285f10766014e029813b05b2047c26787ff2a4224a473881c90d91014e09d80532a42375a029c2ff2a12553c0298103099e1ffc42687512412256411185e902960a0404d8e7101fe1b220d7c4cf0ffe00142f883b30e2606bc48d82d90ce604dc15a813b1216311c49ec74715c5242e26787fd10ae242c3ff491b8be224f409b8be6835f00143898911099e1ffc2f883b312360b6409d894105fe133c3fe9269263a12340d79219256211d486492110e3e455c71c837d2415246e002813b099e1ff4934931d023e001438985f11236553c06484cf0ffa123490c8475018643324a8cc45099e1ff442b87691849252e78087f11a75244600283050d120ecc09b894b0be22442111c4cf0ffa1aec4ac82230f3238844a7c2d71671252e18284cf0ffe2134389864d11220c84156828b0192553c5f287f1175125262e28f50928b54846be49419282548473a4941927e1d440e4952111dd24fea908b4c92171da43a8890a927b04dc49dc4cf0ffa215c3b48bda9217242c61381c915ad24e60ee8937a5be0dea499c7fd24d22e8498e8cae926315847d8492598961fc463e49238cc602f49954917aaba2e9a45bcb1711aa333a440c70f05be19541e390410ce60ad492a47958caa1aba1d9c0050f2a220445b84cf0ffe1d443fe92690e1e04dc09d89170766246c98e891f925e41045f343b382760b7c387940b026e133c3ff87510ffa215c93494b306021da44ac85e10766165487486a711f90ece485931f1ca22d0c1d98cfc922f04dc387891f099e245c2e481370ffe1d443fe885724d252cc49185e11261245e16f870f281604dc26787ff0f9a1d443fe885724d252cc48b8923124a0e742f089310b4e0ed44998337263e35c2498c2df0e1e502c09b94b3078e566c30e80c312621a9c8da4931924a02bc58a490b9762235456b4795899e1ff49348005116e04dc48580330f2a09c44984929899e1ffc3a889292a4224d636488d51a0924ce5e28337179523be5a688d51a1100ce26787fd10ae49a45e788ef26b61d240198d689263133c3fe88570ed2395c1828910925f2ef446a8ae2925313343ff8751124f2ee446a8ade91fb4864110919c910322dc002888107ce534c26687fd10ae49a447e492597964c7c6ba4795899a1ff442b87690f29248e4ac94e1053a0c0456591111795247e47c88911ad9246e61495211cb62244704490b9216370248bcb1f11aa3352488c4cf0ffa215c934890b0ed23094808824f1c09242e622931d1e0523f63ca88ef263a1da462248f99afe54845e948ef979e23b6a908d7a916f17c40024881826e0012417c2cd05a234c200bc0f7002d097e12f8880900f1be4417448b8df2122a0acc6f902b11e8638087a0809719f402541b98df606e22cec30d0b390d9e18683668a8b0b5c2a2448f8df2123a1b4c51d06d11e56612877baa42395a3b2c2951b9118e614a8e448c5f0a54726461f852a392a205c2d1059e2dc214fcc072a4238d2046c2e501d61b6201dcb531d2a005474783b31a1e41046ee402f91aa346a002c08d08760014017803b053e102c30f84cd0ffa1ffc934884d263e18bc85c95a30a9218e46b589811ac2522c82a86a58b5216b43bd4639ab4642e42a484cd0ffa49a498f87ff109a10ec92b86391b4226646cc948b20aa164c31d862106d2491a31cd5a32172152435d82f5099a1ff4934812501964c7c3ff884d020610ec31c82d1291641542d485ad0c4219d441d824d0e4a05243cc4639a4ae568c85c82f5099a1ff4934812501964e74029931f0ffe10ec4d78daf0c72337c6d485b18a921aec3e68103073a021c2f1879d0c4e19d419d883b295216c439246399b7e190c14c8c6c8c5f13343fe9269263e1ffc4268da31afe35b46e1824f29ee415467086370532241c637461f978e2f4426694f70ffe2e9c426948b0b4e2efc14c903d1725102e20582f5099a1ff43ff92690ea2213409284f1164e2c7458a88ef29ee4154127829915fe18dc4838ae688172f1c5e88acb29ee13345d38bbf115e1ffa14fc03b005e001414f840b099a1ffc3e687e30c3e35846b48015209220b46b186370b4e12041f38d5e8c3f0bd426687fd24d20494065939d00a61ffc25a904d18a255d42d38dc12172568c6d38d9f0a921aec3e68103073a021ca5485e3134e36b43ce86270675102e04693f6853f00ec017808d178e13343ff8751177e0a7c565904d179d0a7e5df862f052a0a645e08743172500ee0178005011a363c6c0898b17860c0c4ac84a1099a15243fe87ff24d21d44426931f024a35bc06780cb0076363407f8b191aba3604a7b8cd105ce0c0c26687fd24d2049406487ff109a1f34250866702061aec92b8d85288a0adc1088d830b4e0e74a54840b0d9503fe9f5862101af21043c6807900ea16a42d686a4807700bc6c084cd0ffe1d446c5803b1632) (q (ReplayFast.packedGroup 6 0x25a41ce84cd29ee1ff43ff894d19f22c1442b87d50ea22134a8a890105fa47e4372854f0e6e1b3c31385e301321dd23f0c31303ca19e495d92cd0bc249f43f090b90a191f860f2927d0ed61eae4b093348ed724046e246cb852a2c0a33ac5f5260d0a861869348819b39d4a7b8d08800f133415080cd12d6001c2d8465785ce4a0c27e85d48c672f9414c815f174516c614a803889fb0b9c0f2853487f3079427e400785420334003896b000a0fe4217904d09030a545ea442f852a0f621fcc7ff109a1f3417385b52506169ca458be5184e495c45a8c31066e0f9c60743d9975653dc5fb42a1899a242c003896b000a30141508c07209a2f5a150c86d18121aec3ff884d0fe22eb417392830b4e1b3c36582a117ae495c5ff8bfd0ffe1f343fe839d0f5622d2066c0cd09990cee5c8859d1751033606687ff109a001c4b580050d120cec25a854707222f8c32a824f077b16749c14391829e17d40cb823286771a2419d87f117ca0a642ce8ba286771a24084833b177207f45f1433b819e2ea414c859d1721033e186810905ce079494185350f6a072c0d68ffa819b001c4b5890b000a1ffc4268751180a240c043c109180e1fc45d681fd17ad001e2668007010e25ac3fe9269263e00e2065d27d1919001e266800705ea021c4b580050ffa2024934873124ba03244b9868929e250a406582991895032e956807b848231ea003c4cd000a25ac06685471216021c45282eb096a085c21d80071d661ffc3fe885724d209c49ad934b29c21d2406780cb1d2a28c474e85b11a2d001e3ff87cd0ffa49a41fd84750ca64c4c21785a7066a52a41de8e991a1e287403d935b000e4d2a066c08712d6242c0028eb112e60332126c2e703ca1dac27e92830a6a528c2ea859b2525078e75880cda9ee345a043c96b1216001424080870ee641340a7882d0bea169c1f384cd0ffa1ffc93487cd04664c7c0cb8dcb1b8e373419b94a8810f1f84266886d0ffa1ffc934884d263e021c73a87f129160e4468440878ffa49a492e80cb019e0bd4093931f0ffe21343e688570206085c21d86bb29c218cc3a48549019a0f641ce80870bc61f2431386751076210c1fc824d03c628246ea85b106760b8c45a8d0683c7213416887f103c61df21ecce5107b23962066c47524ae03346ea865727011f8634484cd0ffa1ffc934884d24ba0324a78942912e60a64492448190da1f843b9814f209220b431b85a707ce548426587fd0ffe215c3e687e312ea18cc0cb8e2d0902389a4bacea1090239fa3f0c4cd10da10ec3fe87ff24d2215c426931f12ea38dc48289ef1c6a53843a487b10a92169c36586211b8a19d492b87e11c5a18ec71585e30e3525d63ff884d0ffa21b4084897503fa4f0475a87f11a3525d64368de90ffa3fdc6f394f719c925ce186810905ce07943d887b50a6a0b024b8c30d0466544c0ca80b292db02cc08e496b92164fda4b4ce8f1a1e2d4c00a83431d2d258e58187f11695244633c87ff12220a5414c891917ed24466038ad11fd62f5a278c1e50ffa1ffc9348751109a4c7c4b1925d09e22cac4888b4b056a0b4436686370532241c575496383ca38dc71a8b3d28820aac9d6496196be3ad49d682e11bd1257e60394f7175900be0178b5e92b7235468d911b1a89242e09d890a92a72ee4a7b8c4292a31ff43ff92690ea24c7c46a8ce2928b1ff4934931f1ba924b646a8cf49217242c0028945125a0c1c621870d0ce62f8a4a0c751125124b62f8892d060e3c9438686731c4524b61838951125a07945c594d31282132a4a8c5f1060e25443868673021e51040f2895292a30c1c4a8926928824c7c15e90111ce125463a788d51c4216446aa4945921600144a2895112ab0c1c4908ae092a309145f286792a1a24a24a2c5f1121600144a28951171e534c49f49518e2609142f889510cf2254e47f84ca92a317c47124945800a0c1c4a282af287123fe3ff953d11fd2516183892c92831ff43ff92690ea24c7c49a492991aa2ea2485c90b000a24a456f85f112822514934931f0d924f045c6494590961fc458749418be20c1c0f28b8d125b51040874929868624a445f8bb892530b5c1a185f1060e22fc6ab810f2882077c15e90111a09246e46a8cf69217001448584e5123653dc564491b8e2617c426687fd0ffe49a4426931f0fe22c0c0d78b12922349a4a20931f1699242e1228343117e2ea41a18713048a17c426688ff8ffa49a498f8cf7035e338a45fc2db275a4cd23efc4bd0fbd22a6a7b8b0e82f70be40bd931a8d0b2e3ca7b8b1288df21a4243848921b21954a5982df115219cc34282b50d5a22b42ac846e8407235403e82028f2b52cc3ca80c323690a0632a90d9125a22040a685890d0a1ab2111c2df0b92504c2b7403389964a8c46c40058502088c01980050bd317c47784281844600cc6cf803304460014140813718350a06111803300d23b42111c033000a088c1408137178d0a0614095211ae50a0638988911ac1088e0028033050217c41118137183d0a060028033026e0c041988c1305021c4c4488df08767304c140d5211c85088e17f9509099a023c3fe8ed524d21c1c98f88fe81371c1c9904053988e1fc45de40338136014c01985e90009026e00285f100a600cc111405380a613343fe92690066026c98f8d7a813700142f883051ad2) (ReplayFast.packedGroup 6 0x3d840d640e1800a06bc070813716be2c642eec30111262562268cb4b29ee2c0a194cb8129ee2c2a070c369065203842b784cb0ffa215c2ee83b38ada22ec567436996be2d5c2b68ad081c30ca426587fd0ffe215c42680e1067f22ec2b68ae1159e1fc43268ac886532b6c5c18b2108862dd20d7c005098a06bc1948137067e132c3ff875106d200ba19fc1af026e1c24262833f09961ff43ff88570ea222ec46a836919f23344269920905ca1eb41278667115a10821b4c709208220ac1f38ddf018611fc41c433f835e04dc19f83b309950cfe8208de0865300140d7832909961ffc3a881371d6a0da40174329800a06bc194833f09961ff442b88bb026e35bc3b48e2a867f001419f81ae87671ffc3a888d507650ca609b83291d6a132c16b88e30ffe1d4442687370d9a37a4054863709a10ca609b833f09961ff43ff88570ea2213446a83291a3247e44a68cd10856243436692090b5216b42d2c66907f319ac3e54329826e0ca409b87691bba0b840e48e96867f04dc7538d8708560cfc74841af835e0fe432b856f0b4a132c3ff88f90ea2005448f46579812363c00a8ea887f30fe432b84cb0ffa1ffc93488570ea224ac45d88d517aa41045d5465787f213140a18709098a52cc32b8bcd18560c0405784a10cce0f9c23f87948caf13343fe87ff24d21d4498f88d51b9e410468043f9898a15bc0a141af835e0fe42d284cb0ffe23e44268015188e014c604865717cd0fe61fc84cb0ffe18e43dd801505de363c2918d6c87f33aa432683f8835f06bc26587fd0ffe49a442b8751125622ec46a863917ee2f545d58be90caf0b8429182b50e8d18e63a888d50bd2301c5d6828f17ad17a6389864d112224a20d7c1af0bd218d6600862faa4238ba2f4c4cb0ffe1d4446a85e90c5e2ed22f4c4cb0ffa49a498f85e91aed18be16d8c3903922f7a2f4c4cb0ffa215c3b492690c6906be0d784cc8bc71acc14582890b1215e47d841af8ffa1ffc3a888d5035e3a9c689828f1bc106be389864d035e2ed22b7c3050e1e15ba2eec93f15c51696734952118750fe678e83431a990ece09b8d1286d30a3c6f443299b1a0a3c6ae40e196522b8c00ac2ff0f75001e3d18329255900162ee8015000e0014070886d0b6221b41b440e1800e00542ee800501c216c41b4c0b71bf1054e14c8c7681c3001c2ee801507f20384826876481c30fe400385dd002a04c4070862f0d16001c0a985dd105e0054098843b0eca495c1d9863909962564250890d0ffe0a542f185e7109a27dc67d958d0c420da492343f9800a005405b83f881c30bdc17a8c1e816f1a24186810905c60d9c12790d9285222e4872808901c2091c92c80b70052099c0f5825e87f3001c00280151bfa04c45ec825d89d2132a126c2af095e25c408e4153800a00540a985a510da1fac2fc865682a700140f280150bba054c003824d0a8e17a2126c7df03ca131438b85e903ca0b9c10886570b3613fc1fc800102120c34344927525260b24126825d0d5a1abc23c89428fbf079406785e985320a546e4927d19050bc617882f517d9177600a8153000e1774002800702a614ac744868910da3a3418191eb0bd2376a2eec13117f514aea908e28802b14ac2ee9187002a001c30f401785ea132c00b91ea8a57005400381531d110056002800702a614ac33c80150bba461c01987df002a132c40ac7ff0ea2446c31c403396a234340198e828a570014436800702a617748c3852b1d1a1a2e14a8e4e8a57461c295840b0d161f7e14a8b408d170c4c8fb80e5230e1a2c266868f85ee1ffc40487510e620c6c14a8e4d19f62124486468b83ca4b3493e87648a573a2c5a8842b1d06133423a83fb230e38a417e831323ee12fc3fe88570dce1b942f086671bb608cc29588148bd30324a1444f189e224422eec15327ed0fc6386886882a704dc0a980070bd2054c0038c1b000a054c003810f060e49a4a20931f057a4044725416991b230520a9c005000e1c4c12287df026e37f426687fd24d22f640d7931f1b9100ee139877c800f054c01d8007000a461c0b4888f07e20a542cccd0529ee39c21f8c15d01ca461c18981e5259a49f447b4169800e04c409b803b111e16641f841538076001c00284bf0bba1a3c34585f7062608cc1f5815d2a264b0419681530b0205a40ee476b87da1f22305c16503b900ee0038005230e00ec305876b0fc2117c479482d852a39c23f0c2951a091dae18992bb0bc242e48c381e5062647dc07292cd24fa1432305c005000e00ec3058131026e13343ff87510ed623545ad476b826e345a305c31323ee039409b918703ca4aec96685e124fa461c3b58eb2819b0a54739403b807600140039187026e04c418991f701ca1f8406680150c161dd614a950d11dd182e85c84cd0bc21ffc1f58751057a0abc14a839511aa22b4595439599fe446c58140cd807600140039187026e04c418991f701ca1f841ca829501990e5685c84cd0bc21ffc1f58751057a0abc14a839529ee23545a543959606341c3a38ce2807700140039187026e04c418991f701ca1f841ca803b2a1a00ba01dc015026204dc18991f7230e13343ff87510f9a0e2c48085e107d60f9c15e82af0c162c145a78b55066e00ec313c70929524c942d381fb0c3a1b5c35392188c1722b4269439588760e54305840911c6)))) (q (q (ReplayFast.packedGroup 6 0x3c64010c4cb0ffe2134ad18667004117a614c86568393150c01680050bd20724ad1866f0ada1a9426587ff109a0a64371864319191b8e82a8637118a04c45ca46a58532132c3ff95a30cde19e45a58c8d075e231432d8e608cf3213416890550d9e18dc2d383972afe2baa0e4c5e909961ffc42695a30cd619a4333856d0392033c01086430cf21a2e0988bd08cf30eec26ec2991961008617082d120aa1b3c31b85a72972008410881a9056e4fa403094448393093c26588090e621ffc17b89590bc2568c33382e10cf20a640e4887902160c3c0138fdb25e23f7c636819109ba241a0e4c84d05c207c4168924d20aa1b3c0e482430c6e16a42d6878b120e21c43924679849e132c3ff875105c20eec14c86791962057c13280a924be2dea33cc24f09961ffc42682d120aa1b3c31b85a7120e55fc57945e98bd219e414c82951aee321c0f2927c8cf30eec33c46858c8632f233cc2951ca517a62f482990c5e195e2a793348c5f033c3218c668bd30a6426587ff0a9e190c17b8cbd05a204c44378b9c8a9f21343a8824f05c2153c0af826704ca18dc054905524be2e022a7c2e1197a072457a4543805a00142a1854f0ada17a43178be30262132c3ff875119e6235459c462f8ada18bc0988be28c5f18bc1678b388c5f2ce417b93170532568c4ac85e1099620243ff856d075e2f8c63d80271c1e040433786670c5e356c2f092931ad118be17493130d76086c6e9879f061e092c14493c303221f9a2f4c4cb0ffe1d4417b8959098a1c242f4862f029e1dcc2bc8639ab46199c26285670d6518be26588090e621ffc3a887fd10ae568c3378667053218bc47088d516562c542788ae88c5f1c245808c4b075e162467686530d5917a63848679111a16d41f3847f11fa23922a7ce1509961ffc40487510e62153c2da8cef11c235941c888348a9f20a459a88d5222233bc4468e0a8a8700b418c8005098a150cad186690cd6153c38b8e2109961ffc42695a30cce1314168890d0d9a27642d485ad0c6e0a6437986af0d5a31ec418858d2b5a19022a7c02d000a150c26588090e621ffc42695a30cde153c14c89250bd233d46ea88e106d635aa2f4c4cb0ffe21343f88ce306d633ac1dd8ccc8a9f00b400285432b4619ac334856d0a9e17a40988be48bd3132c3ff884d2b46199c00282d1121a1b342d485ad0c6e17a42048627898a0f9c23f95970c361aba2f4c64110621bcc09888c28a9f0bdc4ac85e12b4619bc2a78dd5053231f494988768a9f07c426587ff109a0bdc3e995a30cd619a435d82d1003e243436685a90b5a0a642a486f30f1220c41218641077610ac59945498292052c44c887e8a87568c26690b90a921ffc42689cf1c2e0b4414a86cf0d4a1b32279cce90b3e49bc7c6436b831213ea062d359286a0312151c41305460daa1d7c7e30ea20fbc05781132a2a0ebc2094489a966383a1d9c66109e50586108820f057a079c0b08283051506be66c88d5164100b601681af076604ec75943b3876606bc016800502621222278c18910d64f72244cc050ada3a921d9c13b035d0e2e3f88db486d335dc98f8bcc84bb1fc46a441af805a06bc12e8eb2867f1afc170810b061e093c6748fdf03ce19547ed937b03560a0ca22425d800a2e3409b84cb0ffe1d4446a825d1c4616446ab425d9e36311400a8dc0835f00b400281af1d4a132c3fe8857117638cc5ad84cb0ffe1d4446a825d054b379468b82e10a8e4eb4758425d9b16113c74a41af826e06bc2b684cb0ffa215c45d8bf50ada2b7c26587ff0ada1d444938be305b60724a698c42835f04dc02b8137035e04dc12e8c36835f30dc6d9954f2412032433385131c2903fe9728542810f548473240579cca548461b402f9e322dfc1a18d48805b0014017802d00ae132c3fe87ff10ae2134098813b01fe021c6048d1b2a421fc471b83911d69021e09d856d11762fa41c8808681ff04ec06786790f620a7c2d386cf053a1eecac440578276015c0988c0080af04ec02b8d130c5e04ec1c880e1a9ee3a9a02bc0cf0c5d00b60178005027604c4016404b9d2e1fc4687402d8cae012c2b684cb005a2f0a025cc011b0e110c748402f800a0384017804b16be2d5c1b484cb0ffa1ffc3e6884d01fe2c143f88b5d16a603fc58287d510ae1aec1ce81af0bc2015a0d7c70907d60f9c1578b4f0122189c19b8b5481ff1f5442b83130d764aec5a985e1073a015e37386e307a60a9421e87c88097001409b84e50096132c3fe87ff10ae213402b86c70ade25541d9893e80af0cfc342404b89ca0c1c4908328805f17a427880570c72132c3fe87ff10ae1d44269802f11760e2c127836701fe1c2443483c70912012c0a640ff8d761d4446a87d510ae04048fc8d19022e24343a383b1055e1f241f585e11a1e1b8c21e83d280af13c4189810b03ca19e495d87ab0bc2015c26587fd0ffe256442b87d50ea20a7437181150cd602ac0d7884d0ea226e46f38ddd01fe0e741b083d280af289c7538e91021e0e7426688570faa153c1e983d70ffe1b8c02b8751109a03fc055873689e313c431c84cb0ffa1ffc93487512a9624ac017463988be344a278c67909961ff43ff84f10c723fdc4b045e9826e1c4c122868b09961ffc47f87950ea217a23cac7ff12a22502345c2450c9a19e445f84cb128a2f920d7c96505c2) (q (ReplayFast.packedGroup 6 0x54045aa42a58fc61d4402f8e631d3d09b636082e119d2079c188824f02163f7c151826d0c9e198c23181f90be63d02151c0bd054505ae36082e119d2079c0b582a385060572144cd8d002a301a089cb571b0e044c75241f183224bc2089c24f05c20c4474884cd0ffa1ffc934931d1802042c7ef81131d4e172437d865f0ebd044e170819280a7014c4b980530042090c26587ff03ca07c480182a51659014e0108053048608dc0899078848700b4010405380420014029423797ae00546ae421b980a00546c541138e02379202fc10107de444408980af0545014e6f0802d85b61f02010c05f004200b400280530486132c3fe92692b0604c414a8bf880a7017c010802d000a086c14482370676132c3fe87ff24d22134ac1824f02120c3417190e50262014c25a8247072255d49af93828677093c6a6813102c21ecc61d92ad048232fc39380c923d508de10d833b09961ff440492690e62560c11b433b9a9a36dc2ab8f1d209a3c6a144c005005a008402f82891c3108de0988bbd11c22f4a10dc21b09961ff49349583046e0cea19ec24f02be09949388906846f045c09882368677086c144c4cb0ffa49a4ac1813117cd086e70c821b022f057c93e811b03ce0b1c0c794ba80bf0084016800500be1dd4002802d0042017c14484cb0ffa1ffc40492690ea221343989583125e045c58987f111c22e3c59486bf1676093c1728ce903d60a6457e865508061c9a08bc021005a001402f828909961ffc3a883191236256c92f80a9076600b416784cb0ffe1d4408b807524be02b4055802111aa25e48888101109a09c46ac86b90d9e355c2d485ad076250241fa805119c20a641b58c5c80a3132c3ff884d20aa1ae440487310fa61ff417992ed01f603dc02842899706117c6a6405f80be14341448299052a19544628c8e8513132c3ff8299052a19e473a4243852a39a202fc05f049e09c40f8829904860cf426587ff0ea217a2121c4cb05321ffc42681f110e6132c3ff875105c2497c054826502be234210dc299197d017e138805f1ada514c14c8c7e82ff0f4ca04806d86c20d7c1fa80d680bf0bcc70c84cb0ffa1ffc40487d30ea221343988b3b13ce040416788a324be045c888831b015602b407d80f700ea388c4468e250d72415436785a90b5a0ec4a0483f500a3190441886f30d7a1c64154836302fe086402f4021805a01b426587ff109a568c337856d0042150c00280510436090c3f88039209a04c45fb4243ab4619bc2b681311755086e2a18005005a0084036805105c6042426588090e621ffc42695a30cce15b417b824f0436238495687f10482090c25a904d05120c342ce90e5048e4e0a144c6bf179e1954279957484871a2c2ce81311745086e2a18005005a008403680512b46199c2b6824304360a6466e859d18b1086ead186670532086c098833a8437132c40487312b46199c3ff884d0435090e26588090e621ffc42695a30cce085c10d81311771086e8268405043604c45dd421b898a493482a8637043616242b386b0843704c4a9940518996202439887ff109a1d44ad1866f0cce15b417b821b04864ab446a87f1126a09045758b4b0b121954028424389961ffc3a882f712b217841ca8b031756196c92f80a9048622dc1f582bd055e09a2121c3bb19f9086e26588090e621ffc3a895a30cce0bdc10d824311c24ab446a8b250482167457c4243849e132c3ff87512b46199c2b68319098a0a6462c8b0f124e0ebc92f830f1a8602a4144865b0ae609ac0e88a508437132c40487310ffe21343a882f72b46199c262821b11c24ab446a87f10482090c32a87090d5e1eb42b34243964e167457d421b849e568c33384c504360e2c12784cb10121cc417b89590bc21ffcad186670ada2c4418d829904861e2c41986330b3a0cec5728c5b07d60abc3a346339622132c3ff884d2b4619a466f8aff20aa1b3c1d785ad0c81086e12795a30cce131410d838b85ca1954384937b04ce1eb435786ad1f2e11fa10dc2f712b2179426588090e620eec3ff884d0ea21ff4ad1866f0cd619a435d8b110636086c5888d3d16122574367810124be16b43cc80ab035f1c8c38d406d8042150c016800500da19ec0d787dd052a4134a7b8e66835f1f7414a845f168901b62a1802d000a01b431981610a8600b4002824f035e36ccad1838b0cce12d42ce8655270518ce0b08632864f08f40f083268c6701b432b904d0717132c3ff884d2b46199c17b838b0b3a18cc95687f1048232f21c5c38b19b1195e03688e102622ed417b886f05a241346a541af91c23522036c06d02c20bdcad184cb0cce1ffc3a881af0b3a195c585879715e9195e46a8633853231522f4d25f015215ca036c06d02c3485c3d4406d8776238469b40218a8600b4002802100da0584ad1866f20820a6464581c98caa23120b0d0410cf501b60108543005a00140b0856d208201b409882990e862e82036c29909961ffc3a887430ae601b457c4161a0820a643a18cba8043150c01680050392008433d95a30cde00e435240218a86093c01681c905c200142f4856d2b46199c0b080211fb6424446382e1000218cc67485d58d1a10820b0c6572b46199c2b6824f05c20a646218cc702160c3c7ed8fdf0baa058232bc4cb0ffe2134168890d20aa0a642d386372afe0e5c57c45e98bd2) (ReplayFast.packedGroup 6 0x5b414a896320f21c0402f402f80a6008c0108005005e03b426587ff0ea248ec03a925f015602b458882952236235442687fd0faa040402880790486341466e83c90d0606247a085e101760a6462d40bb8ea248ec46a884d02021ae4a4583b11a7625bc036879c80f317fc3809079116d01460548295109a0a6403c894b1aaa25bc1ce86b929161e742d685a900a101e60c2870120f2338c81b8c4c805f01e426084cd0ffe1d4446a87dd24b61c040174079802e02ec1a18bb480bf22a45c54053800a0084011805300f2032c26587fd0ffe1f8c3a886f9105649a4ac1805f062e0cec707911b1671017e56f805f185d038618b80a302b9032e03c80e1062e505419d883480f30e1c37d858b0b2a121c8f488070c8a1bbc2f9808880a7008c01086c1000a014c26587fd24d2560c0b180791c420b840b581e502fe33a40f282950532032a0bfc1e5053249f45d0416b85c2078c18b816b053223cc57d8683039a3d020b5c4cb0ffe1f8c3a887fd00be3c3432d816b11e101e626587fd24d2560c3ff884d20aa18dc03c817f05c2086c0b593ad11e5086e9d68ade82ff132c14a87fd24d2560c5f18dd30d063d042f08b3909961ffc426948b0d721d443fe87d50202497c91d8e0501560ec44ec817e80db01b41e9407989961ffc42690550c6e086c03c816b11e223ca0b5c10b103a05ac7c6407989961ffc426948b0b52415428e82d1052a1ae43f187510fa61ff46b482f30a92381459c839d0202017c92f923b00f201d4a0480ab00a1086e26587ff109a415431b82950ffa49a4ac18be317ea0a645e7824f120e24ca0b1c0050042008c029870102c6078c83c821b046f25240c2421b852a37520f1c4cb0ffa49a4ac187ff0fc61d44570829900be497c5d18c3101522f9432d846c82c7008c265802102260614380907912920a5459582950ffe398c0b1829918e1044e076802280a30fd402840ed86324fda029c053099a1ffc42682991e324154a458e151f9a32ea029c7012016014c0c290790b8a203c26687ff109a0a640768e171f9632f2076d055052a18dc6e78397190d014e02984cc81d705ac73140e196fe005c61b4053852a1ffc02981e70532153c07540bb9872005c5c04053979a005c590404b82be093c19e8265017630c2011c0530042001408981e301c203b409884cb0ffe1d443fe87e900960b9410d88d5282a2cf406a86f90122114c0118b548437012c17284cb0ffe1f8c3a887fd160a017c30a8d108097132c3ff884d0ea2012c46a87f116b9012e26587ff109a1d443fe87e90faa25345828d1902021ae43c6873710820ec4055940900960fd43f780d710c6112206bc36106be035a076cd130262117c5ab40e18042038408992bd03c64fda070c1e30226014c01086c1000a4fdc17180e109961ffc426829f0622093c28a868307920214030935d01da4c3c2ce8289021a1fc47e78d1681c3038468941e38226204c0104113822604c40108053022604ec10d823703c6001437c87b729fe19442ec859b26d203bc5eb87bb01a60bbc8e7869b0de1078e11b8053022604ec0f1429f853e24143f89521175908de10d811302760084151848b046d0a8e10d8053022604ec010895f11f600547e785f711b60a2210dc053022604ec01080051a2653dc7538ea5096a0bac37d83870f6e4aac2988e911802133431a87fd10ce49a498e8d8682b74e14786411380a6044c09b84cb0ffe1d442698b2c822713140a1805300421b8400280210226086c5f187bb09961ffc3a8884d04861ff4153952102061f545bc839d0f92166438285db0d064da42f083d3087a056c2264243925a056c3c6421b805e1bfc01782df2816015a089c6e109961ffc42681130f2a1344a90816d95921fc457041138e0e20f442c86831f9e20342488561057e17bc07fc0851f620e0ca7d94ce81d71ff493480f280a7014c0b682a301d604c40028109004203bc07f8ea50226079418a84fd066608d2089c2432a42301207fcc5109de18d480582890486086c26580d52a420fbc3ff8701205e044a075c05302da0a8c010800527ee03ac0ae831702161b041b181e501fd0d8e40794bb05490cee17086c10df219541e391e90b7e123a152ce33052e325a075c02127ee132c3ff80eb0bfe203ca5d82a5052e32641478aec854b2cf41478e3481d71bec2ca838708a64c8c2ae80ea8547008418582e106421c1401041e79aee394c4598bf082db014c010800502da079a121cd6f002a2fa20f3c1e71b8a54845eb80270bee37920f3cde11bca132c6e287fd0fd208dc0cdc0d50e02114c33383e7089237741ae8dd882db05b401086e10042402c464416d80a60014010816d0c7e066c09b8be283370054476416d826e13343fe926906d203ce700931d17bd014e01086c1098a014c12780f30b2249d43908109028503ce02980f3022e008418886c105c2093c08482c903ce05b428a83c904ca3ec40cd82c682db045c18886c105c2093c08482c903ce3f7c0b681f9288a4bc47d8819b0ac20b1c7d286f6822715341ce8bfc81e7090c0298021000a044c010851701e5086e5ff80151b0903ce07984cb0ffe1d4417086c1043633a40b581e71162093c151826484db005460240f384da0e1c37d90fd01e6162a136c4cb0ffe1f8c3fe824f05c24fdc0b5826704ca09b431b80a9054a))) (q (ReplayFast.packedGroup 6 0x546d04153800a0084019814f17b200546b087351bf1053e7728b6b1bea0b64127810d8e8e4cd2019c021006604347784033821a054c0198021000a044c725813385fa19bc250411382c63a12019c10d006604cc0988021029d00ce099815302261afc0868021029e042c187819b05ca093c674833f02fe00cc45685772b45066e0108df882ff4d5c330859f04ce081c937414d895a19849c14113829a04c40028021021a053477184cb0ffa215c45d87ff02a63bbc725884d1d122dbc205811320aa37e46978637005d054e09b814c826700840868132829b0434010814d029f15b460d414d804204ce0028ee2821b001401081331dce043426587fd24d2053474695830262307a0a6c13b021904ce0868133029a1c243b9814f0af2001431c41338042001409981531dce132c3fe92692b06307c098810c82a704cc086813102a505b669888e11b41054e0a98021000a05b42b684cb2b4630743ff86670cde21345f69055080a18dc313416d85ee3b9460b82d1052a391c265886f0ffa4f046cd4153800a00840988df50ada2f62099c02102a63a3408681330e26043416e800500423b9c60f8015273e368a0b5c3ef09961ffc3f1841310021d343fe87e910ae48243b486670cd6511439580c90f7e127c3de80fc82a704340a6c021000a05342b6813102762fea0a6c13b1d0904360868021000a05340a98b6b16e6568c3378b410e122cc4820805682a70014010810d029a132c3ff875124be0a5405481531bfa229c1d98e4e82a71ffc3a8925f0152446cad1866702a60b943848573012220520a9cdf302a6194c3848446829b102c0a68b6b16e62dc426595a3121a1ffc404866f0b4e2134398829916821b345788b310c6e0dac1cb8b1d11c22c1a0a6c40b002e053426587ff10121d44398911b052a05ac60f8dfd1c9e05fc69988e11b460a641b58caa82d7102c26588090e620a543ff87512236213417b95a312b20a64334866b02d605b40cd8e4d0cf21a3a0cdc84d05ee25640b5817f033634c465488e106d636820cdc2f712b2243408986cd0b26255c3ed417f805e0b8432d81931db905b600b8c1d115e044c5d7416b938237ec48686cd0b261f6a0a6cee71dca05340b1c2951c8d05366fa842b1dae196c00b8c17005e34ac089c2f7262e132c48687ff0ea22122079c0f30e9d0436086802102261c240a690410f5a04dc01941138226132c3ff884d0ea21ff442b8809021a00840028163026e28647468b511d1622ec08082d708561cdc420878d27d638a474180a90156147431b824f032600bc13582af1a1a07d42d581691b020d9c1b5933b19261fcc95b8e8107d610d423e8e7706ba01ac309916482d31aec18092090f3e19a433581ae82c70434010814c82c307ac014414d826e376a089c10d0042001409b8e84821b043401081630e12132c08987fd0ffe49a43a8814d20821eb40b08169175d058e26581130ffa1ffc9348857029a05845fd8c1f183a0b640c988bb17d9058626587fd24d224ac00a8e8d048a368a0a6cbd9125637f2089cb730ada2b52086c00500422dac74280050042305c0868ee50ade5484723410d8e2637d444882d90ce6391c15a8fb9263d03ce3f4927881db4da41e489310a29032e83c82371bc213243fe87e90336371205dc2d70b66078410140ad872617cc086831d029a1ed443d81ee80f3093c18886831f9e3ea415f85ef0be6095c23f85e280eb0354337927880bf19bc281405785ca19541e3824f0b8616e492a81ab088d012ea598655110216242b386b4805f0b84085830f049e52e49bd82671fbe3f6c12f81ab0ba9008e32d93c8804305840178131000a0084011802f0096017c02b84cb0ffa49a4ac18953257a2f8a02bc05f099a1ffc426825d1e3201d437c87b70c8a1944109936900ad017e098816100be132c3fe87ff24d22134ac18079017602b42fb8fcf085d02ee95e81b9090102b65dd88e1122d01e638086c7052a41541ec86370d063f3c92d85ef0be612441c1405f80be01d424585f71f9e0a54733407580ea4af467788e11ac901d66a588e11b69017e14a80790bee3f3ca7b8d00809700bc098802f05ce008c01080050096017c13b84b5257a1be441580a9104e1b6431b807509961ff43ff92690fc6560ca808c2e80eb13343fe926901e6359202fc05f09961ff4934958302220a644798be3022e2e8202fc2e7099a1ff43ff9269109a01446d992830b4e522c4b9805e80a313343fe926900a1012e0178023004200148058701009601d426587fd24d21f54ac18bc9073a0a545e0936907ce17843fa8bc480eb0a546b281e7053218ba025c4ef053201d400a84cb0096246448a8ba28097132c3ff884d0fc61c04277868324b64da424885ef0be6012c82a86370705012e5d1804b17c901d614c900b09de01d403cc079052a079a03cc7010d06496c9b484910bde17cc1c18637256a415203ac6851c2d017e2908c3880a70e1c37d88670b864aaa028c671186d012e173804a805f0084017805100a6008c002805f0226505426587ff10121d4439888e1052a01e449a405f96161d6c56494150d95014601780530046008437c8051282a132c3ff875111aa446c14a8ce30f5a33fa028c01709961ffc3a888d5223624a43d68bb2805f014c0118021000a00bc19484cb0ffa1ffc934884d2b06) (q (ReplayFast.packedGroup 6 0x14c3a1904105fa3aaa094cdb9047e3302029c04b00a61c341118e1a817f003c05f40539bc6386c02587090b2a18dc1f385b5111a2cdc6fb8e0d1bd6446c0578337053e1d4a025c17f00a6012c08cc4b10b8e55d203ac3030d7607842f5808f0efa04a4115405784ee20640c783a70051012e029817f00ae1c3c025405780ea014c0bf8d1500ae0b7203ac05302fe1c2403a804b8502012a03ac17f00a6015c03a82a31d0d01d60e6817f0e12014c1728091048609e403a82951d3501d603e82d3048602bc08c874f0fd201d40bf870900a60f1c2e185b90caa0a9c86c88de854f0a547514279848605fc029904d052a2d62121c17f0e12014c1728091209a015c7188e5d168e446c03e87550fa2395412183e71c7907360bf870900a60b940488159209a015c7768f0b1cde2e2403e82d3015e04643a79269039a04dc14a8eae839b056402b8e6f263e31020dcc2e52061069625887090b8e1b543229029055650b41c381f7104a02220a3c1b92585014e678817f034a564409b80532966073459b8be1028e0a9a0fcd38f26b5014e0bf81a52b22014c724813717e60b7c38781cd168e23543a7939f24d235e498e8e54839b04ec0d2c84f00a705fc2b780531bc505de120823d18d1014e029829918f1014e0bf836b00a605fc2c483e307ce07740aa81770286461c0d28d151b122d647498e871cf63a8c2f588d5082a086a0d2d04519e2359c59b8df703c208f40e6405382fe387c37d838700a6050c22981f90b0206940ae40538df6014a0bfcd4f02fe3aac19482791c360c9c790817f1d56353c127814d1e0e093c182813b026e2e1461e88d920221d3a13ccd4f02fe3aac13c83299cd604ec09b8b85187a4c7c3ae875111b252cc783427982fe3aac1938f21026e30f4a078278864f05fc3708eaa8647194c18ec47507f614fa153c8d911aa3b62124d29107d505fe153817f04920bc417ec299198109260bf8efb1e4236e42128d4e82ff05fc77484b10492386a178c189093a4f7411981ed25290bae1258326857f195412781ab07790a8e14a8e4883e71734191417f854e353c1518b85075607cc15f8f2105ee042c46a874f10ae1afc1878e1b05ca19541278ce90ae64dec0bf932728ee511215fd415054d07ce6a78b8511aa1d3c9348319187a0bd42758f13057e3c840f9931f26b639ac06486892852386a15fc8a5054d0a8e151813118790a8e15382f11e420bac25a8d4f1c361954aba824f057e169c1338db902aa0a8c100c1e111c21d2c10042f1a57a386a16ec2951a050afe12786550f864e0a153c2951cd50a4699c829082ef0bac25a94d502ed0a8e11e8d4e853f1f9420b429d857a0a2612982c080af1c2402b427d8da6495213ccdb900d23bea13bc2bd04f107ce6a781f317090976188945a84af0c44978944512621bda0a5cd1500fa2d620a4c14902961e620f9cdb903e63aaa121c39d076d04a613e812884370e743fa42078e02496a101c1030d761dac3d741ff85ae149a03fc15f24fa231403f811a83df0bdc3a78751091a3f4a0f1c1b906dd073603e81ff11a9054611e81508373157c0cdd381046505b608482e70a15044e38194f8815b1a04220408d8192205a029d4ff0b8613bc25a838705d604243608311011a014c05640ffa4b61244341802d26d217cc2fb85ef101a03fc42c40eb8066053c06592bd022606bc0a780cb05ca00cc01081b901d6035437c861508a6199c26587fd0fd249e414a8e8281d706bc0a780cb05ca03ac01980211c522d0416784cb0ffe1d4488886151c89044e0d793f6819703ac0108005035e032c098811302da0bc414a87bb17d9032e0dc81af01d6008426587fd24d2066c0e680cb052a3a2a065c4cb0ffe1d443fe8783029e00cc0108005052a2d4439b80a91d1215d438085ff030a032c2f08d81206e34340bd8c92839b008407581af0372132c3fe926903361ffc4268751029e00cc7268e291682415492f863701520a641358c8302ce0614725419b82da066c92e890e837306bc0758021000a044a0d7c14f102600ca0a7c14f01d6008409b87651bb5066e06a80d317d905b62958bfa829f03ac0108bd92a423722075c14f026203aa046c6fb070e02340b1c4f502c5053e010819b1836066c0a7816d006600840028515019206bc3dd82f51d1106be3fb8e84833705b40198005098a01e20b6c005004203ac0b68df50276132c3fe9269035d05b60198021000a053c6fa84cb0ffa49a43418701057e066c5ec414f827603ae01980eb282a03ac262814f028600cc37f8890829f00840a78b3082c717cc1c9414f804200140a7816d09961ff4934816282db3a1400b8c16829f03ac01983110d82008400286ff05be053c6fa84cb0ffe1d445ec87bb002a0a746b091111be6103c256849708965394325865d0a8e1cec026832e829f15bc075c02101d607345b740eb804200cc0a784cb10121cc40dc81e3039a03ac745829919521a0c0a9859d02d903ae3ff80eb1d1220243988d2f11c2367c341829903cf167465341e3804237e40e6c03327be06e60a793f6835f306cac18e8880f31c0403c419bab0600546c041639bb6560c5ec41538d063d041e48561049e042c18886c1083d053e09b8005004200cc0a78153049e0b6426587ff02c61d1c5b78ad50e0e4e7c00a8b1c82c73bbc60e8707273e) (ReplayFast.packedGroup 6 0x46416c8bd102562f4c09d8acb08562f2c25580950995053e0d7802110262f3c09d8dbf099623b4079c7ff0ffa0b64182824f03264044594400ba4d24c7c0058d7c812b10ac5e587fd0ffe49a40c9854506d204cc5e040578446015a03cc701264201e202bc01d27ee03ac00e8095179e0b8c34880b11f86132c3fe95211af6362c14c8dc118d60c0c02b4095803a2f3c26587fd24d223b428a80c924ba362a022c5d3207a1ca200ec045003a088c09b8d8a804312c41f8401d826e00740228de5008a00741f180211bb501766f283e3006500760a78045003a08dc0a9805d026e0a9202ec153101e017200ec13101d604dc26083170d82056400e93df0a2a0f24341825d031e06441f993790cb6025202fc0f32221007609b8159044604c4075801d07e6196c0ae8eb11d4a2d6c26591f90ffa1ffc3a8873709da040435c80c90fd238cc74a8d171cfa0be40f0835d0f3209cc224401d82b2088c40780eb003a017c1ee81a902ba042c34084c1003a1b0413b813101ca4f8c0ea810b0d02130400e86c104ee1cf40ec9115201a076c1b8846483ab4c9c0e6c16503a506a609b8159035238d414b8c98835304dc111810b0d02130400e813101d61b0413b8b5b08563a720d2c1672a8d01760af81d500ba0d241e0418f8d06095a0a7c045029e04dc09885dd16bd05ae35691c52ae505a618089590bca482433486370c7652e4054816a829f053c02280eb026e113c1f18eb2829f01140a780eb09620464434870d1d29053e0198045029e04dc0b481370cb63a5c0328e910266025c715802f1a1d0196255806482d33a5c2158e8e829f04dc74c414d8cb600ba053c3090a45025e18086bb03c20b4c08084cb12b2482448687fd0ffe20242f2866f0b5e1e643a8827b02d2025c08a4045814e011407dc2231ad1029e022814f008a029c07d81a5282a23da07dc0fb008a0f8c0988b3881f701140c783e31c42053470a8e0509961ffc4018751109a1f1c92f9055291602a407d86370b4e312424c82151bd9063e02280a7031e06a444a814c8353225413c418f89821b0408583fb257e0e9444a8681003a11d4300855f08c905362158e0e814f029c022814d02622cea0a6c44f02622cca053c033059e0114053814d039a564c71186532502564c0c7414d829a06a41dd8e251c32132c3ff88030ea221343e3925f20aa522c71180a901f618dc2d383db093237bc10ac3350a0106a61f18e04814f0b3c0888045014e06a40e6c8e70776543445141a9897e1afc08592bf074a12c419182b2814f0114053814d829a0eec712842b1c210536703842b1bfd029e1fd80a70776227c28640a78956381c032c545266901663a8884d039901160758065008a04c41f18b24808b019402283e300b2130432d81a90a2a0f24341825d0ac2095c300809584de168c1d38282808b0f8c022805989961ffc3a8911b1b59011618c84c50cb6180c0d4824f005e011426587ff0ea2213492f80a90ae652e41358717055e36fca4585a70932511c1a584190fe606ac04a86ac808b196c0d4802f049e042c02c86bf05ca4d5c3768573029a33a413385bd20fa06ac9f480450d61016632d8319098a1c5c3bb83dd00b242e46cb40a5814e02d405293be83530a546bd40cb8efe0baa032c065019606a4065815982b20b9432a86f90dae4c8c36d84568197032c10a8287053e054c479429f82a601fc489823f2b550a1e0a9882c819708540658131050e0a7c489813117150a7e11e8b0e850f0a7c143865b05e61d04265823d047e1ffc14a8c5904de341428a819305060abc1d3429f85e61d0411e8d54850f0b3c179842b262e08f46a142798f263c3213bd2bf068e11d41b693e3274d090e14787fe842b0f8c06540cd81ba029a032c065019a221c07540cd8486033410a81311719085616782151aad090e066824302622c3c2128b78848703340c7c18f084a090a0c7c2f31a7608f43a040cd823203aa032c27700ca03340988b8f09960a543ff818f16990336075806504ee09e41f182870cb600bc066428788563c3a0e7c1cf01110a0632d83ff016a557c9df42798f263c4432d802f052a39d2032c065026203ac17983e306622de2032c0eb04ee09e417082f307c6180c35b828100ca2562140c2f3066210ac77b817f056602d405e887c84f303ac17982790b9640f419884dc84f30bcc1988f0080cb17ac03284cb02661ffc0c98e5684ef04c45888223042a355c121c2f312b217ac69d422387c603aa10ac2f311e90736424948a83530c5c19d418f8a1e00ba0bfc65b25b903162588868813f1a0c9ee405fa72613d494b405da6461a747a0405380860d52025c5071f2a1992009c04b00a6004c2e984b12b29004e029804b110e012c02985d302fe004c09882e92506226c02e93130c06429406191b301f645aa009c04b05d2014c2e9928309620e3c94083e302fe55d43018215214a017434b805f108a030c0d48d250026027c15b80c507ba202c94e950b186a473202fc04b00a612c402f417f809606cc029405f81b2050a029c053026e063a018c031050d014e025818f027605fc02981cd0f5a088c820846f102219cc1778e6b052e2e7c6628cb500be32e2111c2e906420adc93e41cd8e1a063e0bf818f20b9072615b81e90795063e02981c9009505fea69817e825304a4755417f8096))))) (q (q (q (ReplayFast.packedGroup 6 0x9920c3c187167e0a545a741878ea247e43a391111d7d05be3a88af9196e47e48884169809e04dc06281b702c32be465b91f90ef103ee11c80fb0346003c1a2814fa84209aa078d5571f010356a3e93f307321aba04bd3270a71013e0858005098a04c409b804f10460d9c04b84c107921a0c12e81890bf211cc123911f059613141ee847f0d62163c9a080a9099e1ffc3a8811516b60a6457c4097849e03cc38b82e5096255d4178827c809f0354002809702ba147c079831300de013c2eb93090382313c7c692e681ab001404b8d1d02ba04c4262814f02c21a74351857d0b0a0354044825321b23e243b680f1014253f4134416182ba313c0fb8f410426192486c82590d6203c4a7e8186829f001404b815d01e604c418992e7055e053c15e86a326f64df20a7c0050626025c0ae92e7055e04c4079814f1a3a057418990d90fd6039406f85fb0426058446b834f02dd03ee2bd947d0ab608e204bc005098a04dc38b84b1032203ec18995750b9a0a742de865505ca03cc098827d0a3222b49bd80c107ba52dc04b80d58d3a15f412c8088812f0f74262847f026e04c435886672892131423f84cf2ac21ff43ff863110ae1d4404b80d502d253047204191800a0c4c26281370e2e0b9425895750b9a0a7409888ad23ed061e189810b0d820384164845508fe08b4a08417b82e609f47c6828882d74b340b082bd26f505560aa93f882c30584966416981aa389a0aac189093a038c06e81eb039a00a2070c2bd049e03820a7c76d26fa028e15e80a2821b0b649cf40fb86264acc119822f25224a3c2af832c81e70c4c08581e505c2009c7b0810680df013c9964055a33a461492991fb096e01bc02a855126ee061a04bcebd16c62364690405187f64ae2022c4f909ea1a5201dc733227900363fe87e924f230ba002c00500160054022801d00160014006803b0e26224201dc03b049e03ac01082d9087601442338405098e199c2658c43241224f43ff40518076093c18280eb00420b6421d84cb18861ffc3a3805115be093c7ed830505b20424a7a8fdf0356131a028cc2f188a132c3ff884d11d62ee40b4958c80770b643e0400d81d6011400e800b000a008416c843b01de204c07980cb0e26003401d805101f62b3c5d5809717f103ee26587d30ffe1ae417c813301aa2ef4571902f03c20b543a3824b0551014638982d90ae23e7201dc4cb0ffe213421d80ef098a00ec5d58bf92b1a482431b866700a100ee26587fd0fd21ffc35c82f9026603546198bbd24f240bc0f082d5007503ce5fb8133188d032e5fa8133188901161118044812b0b8c34840518d5a1abc2c3847e808b0014005801d00a201141368095002a132c56f824318850256628801505c2132c3ff87e3053230bc5d08295067a00e2022c051003a13140a1804501d50146002800b003a014400a80f30996202439895371809014600e84c5028600140058015096a014432a95750b4e0b94002800b003a03cc04a824f04ce055460282011771025600e85b117d204cc6044051803a131441040058196014400280eb001b053c291400580160074065800500a203ec0b582ff012a0b64095800d0e2619cc15a810d23d6032478e952109420c94733400d8016032c0028051003a025407d816b02560bfc08182d916162e045c181e10d720b540068b45263e03443ae803b26d505ae56d809518720b640958c3b08560c0461587130cb60c8415a874726f6216ca3b816a81f704ec0654051803a002c0288005819603ec00283e302f5063e092931f01921384738417b801604ec2f8817b05fe5424265808f0ffa1ffc3bd82d9060a093c808874716f905ee0bd808f1e020084002417b85fe542207dc0cb0016007407d8713000a00842f882d90276224433982b505de053c0c7817b099610a43ff85eb0e8e2b5a0bdcbbb15c22fdc61385eb09921ff43ff88570f061d44374817b11b2199c5d188e91861063e0028c4715c6543439f8737186605fe054817e81f700140108c430276001407d8ade82b301fc5cd40cb819603aa0a9c27f045501d6081876910b6217442f87850ec601d2024d0d90e021a043d080490bde02242bf8f74829f0adc155949481970f8c0654119a1b21c0434087a1009217bc46b80890afe1aaa065c00b003a032c7528c3701d6046478c82d105e654848f5886f1cca032428a8f1a8233040c17982e50caa12c4443851f0dba1b646a48f1b047a078416688e10d761e8c3d287990efe092c0dc40cb800a007400581190196053c444801716f1053e00e800b0232032c0a7815305a20bcc9ce91eb10de023c0648f030a2a16c20a9c8891e01053e0058887029e4e7411e917e829f4e749b3808f059a34ea065c119029e2b7c0658c4301f730942158c2f07f611d425580fb03fe311442d876881970b3c08082f305ca195425888870a3e1b7436c80f31772311495682ed03c21aec3d280a901961df20a7c11905e6053c62182d1262e03cc11f82951742045c5fa414f910e147c5dc8c45084a309208cc341180903ee25e8681068e0fec23a836d08ca4b5c97940f3980a08f45dc4095ab2203aa005c00b01f5015e25e82068017007402b8153012a053c0d781190276002c38982d9099654843ff80f3162e043e3a382b50ce5002e6e1800b021d054e00e80570256053a04ac1af029e) (ReplayFast.packedGroup 6 0x140228be2801704ec006801500b9001600e800b01aa001449d80d5000a00545f340d5801603ac1f180d500d2001470240d581d60f8c002809f802a388a039c7010d06035200ac223001a01cc47b801500e6027cad3407380e6379200ac01d000a2f8c002800b01c20bcc08180ed002e388435c82d1002a0a5470a86c90d020c4426587fb273a47ac3e98219019209d415440ed800a038400580ed19e60cac70240ed836603aa070c073000a3792039c6e1001a03c4070813701d617c4382813b04462f8c59c8e15129e1eec21582fb1c1e01cc6e984ab01521f0441e93690d060ab424885f9041a03b2078c223001a3882076d4030d5a233c0de40e1800a007400582230be23854111801517c503561888fcf01da0f247be85ef0b123dd408240cd890e12449d48451086100e616b86b901a604041f780af222256643a792690fd253cc01c95288197174c174928280db0fdc03640c58982097205ec937041d02d644581b080f3135c03c40b189fe058a052c00b1acd00f601e918103f63eea01ed1e1007a4852051c5b31d61025e3f88095a782212a045c3030d7604044ac84cd2a121ff43ff83cf0ed607fa043c74f10960952032c23d0aa501460a28192808b132c27484cb0ba21b2201cc121079a111201bc165005100861ab8338801b003401b8005062a00840b682e103ca084429a829c806f03ac00682e1000a0794a4a84c5000a00342c880370286319400680eb000a0b840f282110b8214d493e9343098a16444438717004212cca7a86a907ba0b1c2f6847f21b203d40e786ad033220fa010c005001a13142c88020801b003407540238b0e008a010c037028500361f180eb008a13140288095016200347e182e30212044401080052a421b24186824f21ca091c000826703d600a40ca94c507924bc406487170cce06ac01f81b726d6059c664400d808a0b8c0848037000a01446288095015230146178065186e132c14a87ff00721f8c186824f2a0218dc00081eb058e0654a6292f10192199c0064065806e001405b829517e9014609d8045806e13140228142809f1a0c2ce4045800a00dc04b82d900420114027805100ca2e3426595210ffe064c73940658ada2dfc06d808680a33c642b68f24809f310c56f8c3709960e240654045800a025c01080451e4a2e3421580651e1d011601b8021008a0c0c02780512a4247ac45e86c880a300dc02280db00ca10aca908e5e809f2e2c6aa818f0eba1d4446c957702fe3c32022cc4315be10ac0328c2e804303ac2588045000a0b9432a86dd0b7a0afc010804f00a2548401c4051806e16c4602404f804200dc9fb404589ea13dc0f94001849e0a840008266806f001407980eb07c603ac002803700a204c409b865b06261314045804f019a01140ae80e11e9a028c05293231efa084c0d2903729fa4ba2052c4c10d820c4c32d808b0956042c05e802907fe02d40528c49086e40dc1df40bda9fa3db40d282130dd64f0a051c00525ce0abc0b9956902d609a403080a9228e2be48fc8073aa1a0452022c3130cb6022c066804f00a204dc38b8045017a0af412880a3045e04bc0c5849300e600a205ec3130cb6022c0668051017a02d4624826b04d20abc1178235260203c205ec0c529fa02f2062c31302164394134826704be07ac0628028819b093c066933b017b4d0c0144045817a0fac15e82af008902f606a80f0809f0c4c32d808b02161afc17287ad26ae1854376810d053a05ec16481eb00523db402792c6811712ac1a680bd1246046c07d843707fa0b02028c47500a2022a078d3f30d5901167c080f1008a3dd2086c251050103ee1a680bd093103167b6804f0bf9025e382810c809f06342be81da806f03ac1f1804f006e00140ae83131efa4c8c10990790e7a1db40989327206e03cc07092e7055e4df201bc005006e055402784c5000a00dc1b38823012e0f7423f858f0cb217b204bc04f018a0014085803703fa208c04b84c5062604dc0b08367049e42b41ee847f0bda18ac32c832f04c2015204bc24f0626042c17183c300df4394123405580aa06fc86a4055a436071c8ab4037800a03cc0988005009e015426280fb0b1a15f40a7847f006e1abc34a806f03a23e34124406fa52208ca01bc4c50b1a11fc2c28005009e0314189864900de025c0e881a7075600da0a7c5850afa001402780c5021a069c1d5831321b2022c196816507d60b042f084cf006e1ffc353875104d602a445890b924be19b201bd21923c64674927918503f600da07dc055000a1314027860b011605a432481db031a1a540a786b281170c4c9a1808a80ab04c402a4097846608bc2aa832c80ab0014079804f000a0c4c02a809723ee05bc06a80fb02e70af415780f082df0014189804f00aa025c8fb84c502d31ad40a7c3dd08fd025e04b81690eda4c9c0a74169862603949a1808b259a046e15e82af26f5025e35a86ad08b201143b6809680ab0014027821702361a64353811f211a0154030843882370014189811b23ee19240278137018a131426587ff02d20f7423f85650d6505a60db816e8237001432c831302d201840d18561030e1db49748173023608d20c3c00502d201840d185610626061c1578234830f013c062816925821acc23c92a7000a04dc18992e7057a133c3ff819106f6061a0c8c7f30ff2)) (q (ReplayFast.packedGroup 6 0x4f45b7433f827205aa19ec36f2922157c220433b80260b7a048c70b01210cce32d926c8663004c154832f852a0972196c299030d07c6127830f02160b840178fdf1fb619240d581f108c50cae0c68295031d0a6e14d915284d7454c906837f2425080e9fa889680e3004c10c4051849e1e8c02887a4807300e41958bb8807300e46a481ff02060cb40e382031a2e0bd406995830eba1d8c00b8751109a217c230911b1aaa350c35c95991082129432d80a9086610d41f6879d0fc201c40ff84611aaa0bd44b784d7049e355c13587f3203a1b9437393eb0f1a3374334866b0b2e14741d880690f21080e0ff8715002e0b6440f81ff065a005c2308d551a92034c0e38039023e566410180a91a86119c077803a807335240ff847b1a860cac5dc8039038e0cb609e81fe807307fc00b84611aaa00e469d432b827207fa194c3e91a2d071e58783e9038d0c9e18382d9049e01bc133432589be00ea191cb0f29062dba18ec31d02a9048e0a08137227e0b6415781550246400c18ec265011e0292158c26d011e0b22091d13f05b2050409b863f02760b040d9801504ca0344091875d0ea223541f18250851b095c10083430381059e0b3840084370afc14a825683b755840ed9147034906d614a822281ab05cc98e8198810f05b498e818c802f08e400b813917c5005e06a8b3904720c746f282f5002e021c70a870b1c4206d4707820381a6177a0dac239002e0c743858e210e06388c06a80871c2a379417a8b3913b2102406984eb20321d743b1884d10be1e349f594c10b26188428e83f8802f035459c831d1bca0bd411c8017036a3854275875d0ea2446c23d8e0e836b08e423b801784720c746f280d51672040c00b8e0f22361d3c3ac92692b06385425c81b51c461aec9ad931f0192374c344846907da12141f0948d1bf106d618e8de501aa2ce400b8e0f22361d3c93495831c2a4c8498f8dd2802f08e418e8de501aa2ce425280171c2a0fec1f283e11bf2080c71193211ba64c7c3ae875111aa497c67980a9058610c421981b50a6e242415887a6840708e400b8e151c0a0f846fc839d07ca035459c820319e6023444e8e208407035459c8df9047212e446a82030e9d005e11c80d516720c746f282f509d61d743b18751109a217c00b8e23064633cc46a83e11bf1005e18e8de505ea08e427587610e5a0f941f08ded1bf2381410d80170bc20a346b4432390563884a6093b320a90c760a08238800b00148524129800a04a20bbc00502ed004e0028012829700140a54317800a30d2184c0052a050bf6002905c85e300148a242ed800a259a175c00519b50b960028dba85bf001478f42dd800a3baa169c005170d0b2e0028ece859300146bc42c7800a2d1a160c0051ba10afe0028e488567001471e42a9800a39b2153c0051cdd0a960028ed88547001461642a1800a397214fc0051d350a760028daa851300147844287800a3c2a141c0051a8d0a060028ee084ff0014751427d800a3c4a13dc0051e2909e60028f1684ef00146054275800a2b72137c005183109b60028bf284cb00145f04261800a300a12fc005187909760028eac84af00147434255800a39ea129c0051d5509460028df6849300147064247800a384a121c0051bc508e60028e1a846f001470e422b800a387a111c0051a0508660028d50842b00145db4213800a34e2106c0051a5908060028d1483ff00146a741fb800a35020fbc005197107ce0028c7883df001463441d9800a315a0eac005173d07460028c88839f001464a41cd800a330a0e3c005161907060028b58837f00145c441bd800a2d920dcc00516d906ce0028b368363001466241af800a32d20d6c00515ed06a60028ca4834f001466041a5800a32720d1c0051df906660028efa832700145bb4191800a3bd20c7c0051ca906360028e92830f0014656417f800a36720bdc005164505ce0028db882df00146d2416d800a36220b5c0051dd105a60028b8482cb00147834163800a39aa0b0c005184505560028e02829f001461f4145800a3aba099c005188104be0028f20824300147764115800a3c8a088c0051b7904360028d5281f7001476240f3800a3b1a078c0051d7103b60028dea81d700146c940e1800a348a046c3030a82216c3ae8749024a199c0464087800a386c25c8b391bca1c2c38184771c42388c0708e0f094a0fec3d7808681c32ce416782950e7e374c3a781ef0532206c6b4818918f50356002813d1c35032e2e29466813f06b419682348117001475683e91d6101ee29493e080bb1b0c3628088808b1c0c0228058801b129c0064059862a4742022c80529d500ce1559412804f48cc9fa924e803f194ca38941a802f4c741ce835d011e4b2a00ac00519e10036385837480173bfc002c00d01d60f8c00b8137013e00cc0058017000a379485c85e1004e007c679400b802e04dc0028017062600cc075800b1bca388416784b10ef2383c32980151c2a0c748fb4015800a03ac71080cb19e600cc04f8de505ee005409987411ba60bc403d401797c6027c01980eb0ada005c2158e151c1e12ac70284750115005e00b803301d6001471080cb19e60b4ca8691110911005e5f18033002e3792019c00b01d60f8c59c401f8996007c02c87fe803b18dc886400b802a00cc1f18131001a027c005800d0222) (q (ReplayFast.packedGroup 6 0x8d47b6806f021e077408d80fb25be00a4ab0869f04b103ce49c8016813f04e400283e307ce078c098813700260c4c08582fd02e2027c09680550c264aec079412d835607f40f9409f802e184430d857f025a08d404f82bd278611fc1a8833880ab005c1bd92df00a9043e32c8649013d01ae035801681f71624627814a81db03b40e740f385320352078c1e7048503b614a81d081d7558400b4077866e005a015c4710139005e015801704aa0fa473e405182be5672015c141009e00ac3ae80ed112204dc0b1931f04ed00ae076804f0056059c16c8891021e0182015c13d002e04ec12a401780a2005c01580771d9610ec23b871105320a5465087570b121aca069c5b311aa01f4a3c405182ca00aa00bc01707d200aa00bc0171d92034c0154017805603ac606829502c60a6464f80170f8601446ca40eb827200ae01580f302d203b4070c0790009015e02b8004805704d407d802b052a03b414c8163034a07c41b580e101d61094078413584ee0a540b180f100d203ac07682990f860692069c17308c2005a03bc0f30332059c03b8def080a058c09f82951cfd01de6f78ec30332059c76081a71d9a06f473f82d129ae0fbc07982e302d2093c09a8c110206560c765875d0fc621343ce8077015209a431b86d108220eb41ef8eb680ef03cc38882f501a6152c3338077053218dc2238ca0837b06640b3813f01e5069e0d380f2833303cc0cc8ecd034f11846f7419981e606640a08e7e83333b0c0d38d2703323044ac1875d051e37ba0d3c3431d6e0f840794199827203ca028c069027a059c2118d1f00a223820cbc139002505e60f98299048502be05781b282e70fa400941718af21a1c2fa81970ad105a614a816282cf06f40b38141169d059e0b38b67052a058c0de813916c22b4c0348b1b05322cbc3e18aee82cf06f40b2c29509ae058e71f83e90565055e1ce8510829719d404f412fa94a00ca094c64d00c1045e0a5825681ab0a3412e40c585a20b54100407f83ca055c019822e80c3004c154832f00c2004c09b814e80c300141988013046e004c1548061052e0732030c013055204ec169931f0eba1d44009858900c2060c10c4061802623541f182dc809f1c4c002c017009e0b64a2a812f000a0cec09d813702d2097c16b935b00c21d72002c00502c603440e24061867621343678751108200140b182fb02061ae43a3824b0efa07d414781fe809f00140b1829504a5001600b800502d20184098825e800b0014030825e800b0354129800502e601fc17b804f025d01fe06a8253049e00140b98117018a013e027807e818b094c09784f100ff0a640d3400581aa094c12782f3022e00143338683298204ba002c0d504a60bcc10b830f0676004c21092f101c600140948fb11fde46dc2b08637018a2942002c30f25e205e406a825305e60cec03f81ff000e08f40f08783044e17840628004822f0cec42d885703b5001600980d50e2e04bc10b8253033200143018425224607c40ff406181aa047c0a180d504a60bd4202816500c209f4ac1850324d20a6433387a3034e045c2ce81ff11c205ca030c061025e02dc0b98069033101861718109049e0c4488f869311a64fa4145856102e2168c03081a111ae059c13341db8e8e001c17081fe81ab004c06a41c5826e097a06ac1370276097c0b48001049e0b6416f87470eba0352000c1410001036e00a87f104a10006000813704ca036c33386830d12091c11590a91255041e253801281b7036c0a080010471036e38980db061a0c84157948081b70c3409d800101b618f4190813702820ab414580c9020e005c2fb801504ca06cc128822b03f22352083c00107c6005a06dc31f0282004c0b8813b0002036c083806e835707340ec81ad068606a20b8c22d27d1041e06d8001061a08bc24e8197020e05c41f184f70e0a17f2083c49d0282184c1ee81a7038a1c14a3e40db861a079416187b5020d01be11b801503660d0c12840018b220b6409d88910282004c03780a901b61c742ce81ab045a000431b94650d46071414841ab81b61c740ca813700de131c289830d2a2619dc0208047064d036e44881ab050a036a000c189032a093c133878f000106ae0378141026e224412782d9061a434418186890d2e4d741338063045e168c34f869d035614ec0ed4303826e01bc98c868926b901be16c8891049e221416c824f04d20c3438e8195008e01ba148c1cd1f7e06b20edc39b03b5036e1488713028204dc12f814102761c1409780db02d10a462898141002604dc0a782910e0a0452148c66706061d2442f86890ec613ac13d41bb861a0a42021c6470376010c936434986a24fd424a4347868e05b41808144868f0bdc1798110868315e42bf805c815f02bc124433f8d761ae408a41e7852a0b020c0c295058d05ae14c81d8824b0a640e6408d87f6551200fc16b003e0504744401f803e05ac19f8c1b068205ac23b847b1dc63b6c0c09582803f05ac1a483471de23b4417b81e71dc6007c76d808d16de446c3a79269263a4c7c0928d9f1c9603243449429002d023609e816a803f05ac27183471de23b440b583e503ce3b8c1fd84a5003e04f4777808d16dd079eac1876310be0a5403494c11c960a646cf80170cce079a1a4c1391835027625d80ad0d020db404e849a868f05ac26b861e8683) (ReplayFast.packedGroup 6 0x1c409880e122361d4c3f2807b104600bc00e827a80f7065c11b407180e204dc09880e1032e0a2401482e5005a0454180825d047a49fc88d40798262038201ac76910b6213482a948b0a3a21843988751059e0404212873710820c6c01a840d0f3a0e7c1d0839d0b6e1d14041407381e60a1a016c02d07ce1c04010816900f211fc18b80ef239d0126919807b22e100b60168049027605a403994d11f9e17841218265002a05540528167045101ce024813b01e101260b48143004205a402480210e0e030c0578169062e03bc8d4402d805a01cc078864305f901ce091802d8162402c039802d048502c61f38701063204b40678073040e121c06c8845004202c495b8fcf07c6080c23f81718c2203aa0b4c70108a604dc098812d030a00fc0788c4f05f9059e052823d0029009623f802480f701ec92141658dfa4fc20b1c0eb108e02720afd49127da4b3c943409da49248f404e916882b3007c78085b31a75028e68b80a3003d054e0ea8187036201a40f74149853e01dc12b413f859e040418d91b7027e1e8c3d2851d02921d448888153041a0a0c2d485a50b05054e167831b0f4a1d4488881010f4605248db851d068616ac0f082810f32160c31283f88297051c07081a3042600141a183e30595051e07081a302aa108c196413f82fe54c4175413585ca0d0c17541338b02313a096c00527be050a070c12d005205ec0c9801305a603840e3804f038204cc0df876910b6213409a81b3005e18dc82a4135809e06040e0411b806e1122070c04f038203840df812d005205ec212819281c306cc08d80e1058d04ce08d82c7025f13041038004825b013c0a1411b809e0a540e0404f809e05ec0d982450009013e0d9811b009e19ca08dc13704ea0c2409681c703c2046c16382f900260b4c07b86b9061606fc98f875d0ec21df43c28193011e17ac0a9879a825b06cc01180048237001418287130ce606ca089c4e322e2044c04e924a82331fb4224411389be490a088c2ab274903fe22986131e8103f6257896c81f71c1c48e40f9897211dc8cd40e986e620da053c00d119501467a0843f0a5e4bec18b8051014e088410e91be814f462410f918e80a346ec8e182252315008e32680a70282190c02887130ce604ec16d82b7004619343218033028204a417782b5014e03a416380f90152082cacc9465062e096c35740e98e2619cc09d82db00461934019814102520ad417780a701a2190c07c80a92b3203fa011c71305b619cc15b9495028204a409d82b50c7e029c3268245004603ec019405184da0a5c0ea40238e260b6c3398141025204ec15a863f014e193412280230cb611d40288269062e02a408887370e9e1d4c934874d01d203f49ad806b03a9044616380ff852e06b207dc5a701f60f9c23f825b0d5a18dc08881bf032605ec2f580fe82230b5c368884b10a649a4397873f01564c7c15040ff837209d40c9815702f503ee35386a10af209a49bd81cb01423e2207cc26900761924077825b21ba072a055cc2f000f0a8c0038bb3027a2b6407c8110800f2f7407d8c33054605045ff817318620bdc09e8ad901fe02ac5e5824117360a540038bef10ae51dc2ce411182822ffa07dc2a3028203ec5ff40ff81f22ecc0b9823d015503ee15184d701f503e60068bdd186203e45f7829302b102ae61880ff1766040416882f70d76237495691b709ce001c3d2851d0b56215c3a887371082308405581f50f320a5437286e70c521c8c2f3871a81ff30c416882f701fe2f2c33f8c2081ff30c417b84e71fce2f7207dc29517dd03e6618842305322e6a07bc2d705aa071a07ac10d06860482079c29d0ed20642074c2790266515c08840e585920a9c3b4818e8177080412b80bb02d9037e03e85b3077102fe15b82ab025d005e1c28016815b0e0400b409d86fe005a03dc37d002d0176194820080af008419e404b8c1201ea024c70501fd00ae02e84628037006c05f4025802e0a6c981826a8043015c09e802b00ae11dc04e80490186009415c8113015a1c0c25e868109b60fa42838f9500961aac2aa80890b42008422e860e8057015c01282ab015a1c0c25392ab295a194400683e1272d008602b84770d0211ac05681131f2a1c0c015850509ae0f949b98021002d00ae015805681ab03a40ca81ba810f021c1304057809217c4121804900ae09c40f340578092015c160409182ee0bac11f81d8809302440248004817b4dfc1fd88cc81231a04381847701221acc08c83e5015a155401282ab056a555c2c786af04c6196c282811309ae04f44558345013f23040e9409187c21a04381847706661acc1f29303002e00eca268338801b004ca57801309aa041c00982e90e72004c271810700260ba41f080bd001a04f435f92ab0b4e16fc09c8081013e024423080c2813f101c1d4801925d5024604f8324801b004c26f801305d2024400983e5002e0f8408382e90692138c95585bf0b9e003407a86b30ab20ce205ec4df002500ee01d809f81ee03e489d403786ba005a014c139000a0f8c09c800500520f9c00b402982720014014831323ee03941bc814701be461c44a8131026e0bf42c483790026027c0ee893901aa184c0f39513006d027e1bc801325761d9c30680bc805304e400283e307ce078c00b813100260c4c04f86750b1203cc30992bb2a26)))) (q (q (ReplayFast.packedGroup 6 0x6d402e4017802e1fc403b8030802f16cc00b4031a51201ca013c1150346086412e82e500e205440a74025824205fc1068257059605441374017818a0d1c367884b10a2215442b87d101ca52a41da800b02de084c24186e503c209cc3cf401587c600c400083e9002600bc014802307ce00dc00b8215021a00543e1816a802f0fa41f383e30026008c014802f000200c401b80170c26009401380ab04de0584015c0770065009e0098029004a0a6401385b30fe2212c42893c10fa2002c01594a8804f048411881a8804b04540a782310249005e1f483e707c6004c0118029005e00040188017006e009401395050249009e1f4801307ce0f8c014802f000200c400b8023067e00dc012828903460b740a7842d04f61a2418685f50d5a043c11b4025804a169c2d9861d024209bc2f09019053203249fc81a8804b0b34012812104de02543674025804a00ac03b809701550096012814b004e055405b847e806f01740c6825704ba00d60a480338b6600961ce8874802f0f8c018800100460fa400983e70ad6185c30d93030b120094035829900ba063412b825d029216cc1ce83b50f9e1f1400b40258352073401284a903b100c601880010052251a018c031000212741f4803480630f8c0f581ed07520b1415784af021200bc01483e707d2047412680b3017208b4018815f0986106c9b081708063035433b845b00cd00be80182af0bee08cc18a951307d200b4014802f03161cd407e8142805f0abc89f802d005200d40a14023806e00c401185f709b1008e0288037041e00bc1f48031005a008c019812d006b31440bc4033901e562ca374031806e083c0118051005e0fa401a803128f6017c7f7403180660fa40118037006a0f8c1f3820f25be014401783e7270203ac23a8030806b00a43d8814280630f9c9c080310c3a067c2b08607000607a4692814280630f9c309803500d60a64018403582a6000c17e403387c60f9c01b820f25be00cc0118051270200bc1f480550c26186c26c80eb006a11fc14c850902a5015601b820f00a200bc1f183e900f20154308855b09b2067c0d0805f801e017c0ba405587c60f9c028938100a901e60f9942300f100de01183e7005e0fa41f1860d0c2e186403f8029006e4aec0a192df061a020c044806b01d90226036802522b9020e1048c510ee101fe1f183e907ce00bc02893810046183430b86190b8a16ec03f805500f306a40c381ef073a01e201ac1cf006a0524035915a80ff00b4a5e9323072642040ce800f2b1602fa01bd45101d100c60c6803504fe00dc8b140238046014401783e307ce0fa409b813b09ca04a4389864d270251eca5394e7033a067c07d800f0b4e02940b182f10062099203dc00304a2055418e8265073a0bfc09385110ec217ac396822b07aa04b404d8037048d014605a83e9005e0f8c0d48187073a01fc0f783e700f6185c308861b00f200b4019820f00a21bd43508491090e5514066407b87c60fa401781a9030e0e7403f81ef00f61c0403c407b87c60fa401781a9030e0e7403f81ef00f20f8c1f4802f0352061c1ce807f03de0f9c03d81d50a22023c98e85e10ec21874028872d0b8a16ec1c683d5006e07da03dc3e907c606a40c3839d07ce4c8c07f815d112a178433380c903ee00dc08c83d280f306c42f5851103aa000c09b80ec80db01549c081b680bf093c16186170ab60d040198fb10f72220a017c3e707c601b4306820f25be00cc065861307d200bc1738211057a07a402f802d0be60724257808927da03640b88427261500be017806d0c1a40f41f48143000603c2036c589005e0fa40c1805f1f9e03c202fc589005e0fa40c180f10006514c11580a502aa01a41324035828a06342f5816c805f00bc1f183e905b60f9c31f8023287204dc2c4813b0c9a04a415b82ef060e1e9c0758265014a00c607080310e6e56643a780d124d2063c15382b1269500c6057847502aa08ac16081c3048d00be1f3938109f500ae1438077024100960d780770351000e0978137003a22840028173067e0094001802b005200bc09880e1020200c401a8283021a0bb4175820d02960e742f5876910b621743a8884d0f3a1cb40364035847a0d0c0bf4031843208f4172402f80520d1c0158003004a00140b9802f04320b74a988078805f00a41a3802b000600940028173067e0074450813101c203d409f84e680570f8c0024003826200a4002801d04e210240b9833f004a09741a383e3040205b40f080e10202031408b8257017614f42d9823b0e9e1d5486287990f021894102852506ca190400186bd1061009600e800507c604c40148347029a05cc45083e70486052c11580a5048e09442f58037073a1f64373401d800a04dc0128243005a00a41a38131004a02bc00e80e10d8e1ae439b822b049202943a880350f4a051c4708014804b042c187824f003a04dc0178029230e04c4070803101c601ec97886870cfa00ac1bb866701920b5c02f809107ce0f8c012402b9fb600aa02fc29f00be09fa03dc76f1fde0f9c1f1847f00f500c60178029230e093c098830f00620d142b3803a805f208c017407b8e3e03aa017c30f005e43442c485670c164acc1f383e302660d64075402f82620c3c07380dd0ace162430580c1206e1624305824f07ce42141ab80ea803b065c09b825d0512) (q (ReplayFast.packedGroup 5 0xf84002402d89c60012015c4db0009009e26a8004800700142718002804b029c02640238282001200ec1390009005e1178235251e041200ac13d0009004e26f800480170e6c0754007822600160008004800745c42b180ad24950006005800107d2004c1f1802307ce000c003820d04ae0b2c0bf88e100ca10943d1826f02421fa444a815d01fe005414040038346086412e82e500c2238400187a30a36053a003c00b0002001c1f480170fe20d0c425885501c249a43988c510262021c47080a4802f0fa4011800b07c6084c17580170446000c10a802702ae17847e740178046000414a805c802b0324333811a8017000400383e9005200540a18c5101e1000600083e9002e004c011813b009e04dc01540018276040c00b83e9000209c403086b907c6008c02780f7003a002c383802f06160d0c10982ed05d60e7404780250e9e212c366931d02ae1cdc3ae87610bc21e7439694df0c4602641ea80d70505009693487d51eb60f5c14185e12a4d002e08680d300150076027811f04e2018436f801d004e0094425824501b50096183827100c203dc0ef401d84e20d0c0304001802e0fa400983e3004604ec02780250002000c015801d0dbe009c1a181a308860b92015c14f042a034c0b0402580c2063c0698222803b005c1f4804f00260f8c01183e7026a01ec09580f50229005e09d83e907c6005c1228250802f0fa41f18023059605fc00b8121002604ac0374017802e0afc001806904dd005e00982dd041a0b5403a813704dd001e1f483e300460f9c0168017003a0184012802b0242083416582d50276013c018817f00ea04dc0034031854a00a4302826e80570f9c01183e9003a018400b8031006600aa018c03100520fa400e806107ce008c1f18025002e00d40fd8215027618140274035873a0fa400e8061002e1fc442887d101be00aa018c017026e00c2019c191042601dc03e878680630fa400e806107ce008c1f18017005a00c4013401d802e0fa4016801307c6000400e8033022a068c16e82e50886053a019c3e307d200b400b8001003a00cc09082cb04de01a40bf403380460f8c1f4802d002e000400e802707ce00c63f8884b10ae01cc03b878700fa00ae09d80e0804f04341068213042a110c1754025831e0094111401787d2008c00b801500620fa400b801500c20cac1f183e7004a0a5401a8256800f0fa41f183e7000e00ac1374025854200ac15f401787d200b400983e300460f9c01380170006009401985b30fe2212c42888570fa201cc03b94a902de155c0c64033821a084c17580690429005e1f48023002600b4013833f07c60f9c10d80170063) (ReplayFast.packedGroup 4 0x7c1ce80030bc2007460285111b16004c00d8041006e14cc2968537007e001400340418052000c017800100624a3c1a8803f004a4b1a01fc02f006200a496f8001004600545ad802d003e3a541ce820f28360174a3a808a805300b400980310092006e01180011d2a00bc00f839d0006178400e8c050a22362c00a8b5b00620d6c9c0855f008a0f4c08892c70fae4a0c3a888d500b9001e01780010062080c1e280a30139000e00d802f000200c400192df005a001c03693810466075c1d18c6a8007006c00140078062004c00340038062004c001401b800200c400d85590ab6004c2be82332322369c635806b226e45ac1e8915e80370004018801b0b1e14b401f8013005a009c00a80492ad64b5ca2680bd068a183a00dc585005200c40178013005a009c00e80150056014c026803b00824e0496b81d3068a023400d404180a24ebca4e80a1068a010404f404d805e00c4a26804906a201641fd804c80a71614ab5804900a60d54042803a8053015c2c28031033600a40178013005a08cc0c4804900b3014c1aa93730075015e018819b0002163c296801300ab00b4024404f87f6013a002c165000901460be8004809f4f64002404d81f20012021c0430009011602b8004806f0114002403580b20012019c4b9000900c61f28004805f))) (q (ReplayFast.packedGroup 3 0x3c986804725ee168431686c105760b1400b860280170004009802f0062002496f80070006002c010928f0085002e107803d00710026009803100aa000c00080310012011430140098002000c017803127c60064986802b002a0074016806327da00cc02d938106b6001c00285e10046044400492830016020422d836d068a00ea005c01f064605641ce83d30fae1d4488d925f02b602a40274007800600bc0008031005a00949c992c7062a00d400393b70bb6413c08380c7055e004c7d0800a800f00c40178001000600949c992c7062a003402593e10a66001c009800a800f4e0499b40058052008c0008e95005e) (q (ReplayFast.packedGroup 1 0x2c981835106a6219427a928f0022003c96186c1261a011c04e84a30646056c1f68092801700ac0138009000600bc0008031001614dc20e83550022) (ReplayFast.packedGroup 0 0x1780010062000c002800700120cd496f820f002600b401380150056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36778 : (runProg 6 (evenMask 217) (s36778,get4 s36778 0) p36778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h26 h28 h44 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z6216,(R u1 Z3 1)⟩,⟨Z1117,(R Z4497 u56 56),(R Z7626 u64 64),Z1117⟩,⟨(R u109 Z2121 109),Z5262,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),(R (R Z5626 u26 26) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4138 u26 26),(R Z6458 u88 88),(R Z269 u8 8)⟩,⟨Z1376,(R Z4648 u103 103),Z1376,Z1376⟩,⟨(R u45 Z2306 45),Z5353,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3031 124),(R Z5717 u103 103),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4256,Z6662,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5089 u26 26),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z5448,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3295 124),(R (R Z5833 u56 56) u103 103),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z957,(R Z4369 u26 26),(R (R (R Z6975 u44 44) u70 70) u88 88),Z957⟩,⟨Z1834,Z5181,Z1834,Z1834⟩,⟨Z2667,Z5533,Z2667,Z2667⟩,⟨Z3531,(R (R Z6026 u64 64) u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,Z6270,(R u65 Z28 65)⟩,⟨Z1158,(R Z4524 u103 103),(R (R Z7684 u64 64) u88 88),Z1158⟩,⟨Z2175,(R Z5285 u103 103),Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R (R Z5648 u26 26) u56 56),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4171,Z6536,(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z4692,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z5381,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3086 124),Z5737,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z741,(R Z4284 u103 103),Z6696,Z741⟩,⟨(R (R Z1654 u88 88) u92 92),Z5109,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2529 49),Z5467,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,(R Z5865 u56 56),Z3321,Z3321⟩⟩,⟨⟨Z985,Z4400,(R (R Z7169 u64 64) u71 71),Z985⟩,⟨(R u45 Z1886 45),(R Z5204 u56 56),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2719 113),Z5557,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R Z6074 u44 44) u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R Z6374 u44 44),(R u65 Z69 65)⟩,⟨Z1212,Z4556,(R Z7780 u44 44),Z1212⟩,⟨Z2209,Z5306,Z2209,Z2209⟩,⟨(R (R Z2970 u26 26) u60 60),Z5671,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z507 u76 76),Z4200,(R Z6567 u64 64),(R Z507 u76 76)⟩,⟨(R u93 Z1495 93),(R Z4720 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z5408 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z5773,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4314,(R (R Z6794 u68 68) u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1735,Z5129,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z5489,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R (R Z5958 u68 68) u71 71),Z3373,Z3373⟩⟩,⟨⟨Z1002,(R Z4433 u26 26),(R (R Z7336 u44 44) u88 88),Z1002⟩,⟨Z1956,Z5223,Z1956,Z1956⟩,⟨Z2770,(R Z5583 u56 56),Z2770,Z2770⟩,⟨Z3651,(R Z6120 u71 71),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R Z6422 u44 44),(R u65 Z128 65)⟩,⟨Z1351,Z4604,Z1351,Z1351⟩,⟨Z2234,Z5328,Z2234,Z2234⟩,⟨Z2991,Z5691,Z2991,Z2991⟩⟩,⟨⟨Z554,Z4228,(R Z6630 u44 44),Z554⟩,⟨(R u93 Z1531 93),Z5071,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z5430,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3229,Z5802,Z3229,Z3229⟩⟩,⟨⟨Z921,(R Z4340 u103 103),(R Z6850 u68 68),Z921⟩,⟨Z1783,(R Z5149 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2614 113),(R Z5512 u26 26),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R Z5994 u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4462 u26 26),(R Z7547 u44 44),(R u29 Z1044 29)⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z5242 u26 26),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2787,(R Z5602 u26 26),Z2787,Z2787⟩,⟨Z3704,(R (R Z6168 u64 64) u71 71),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3764,(R Z6232 u64 64),(R u1 Z10 1)⟩,⟨Z1139,Z4505,(R Z7646 u88 88),Z1139⟩,⟨Z2136,Z5267,Z2136,Z2136⟩,⟨Z2867,(R (R Z5631 u26 26) u103 103),Z2867,Z2867⟩⟩,⟨⟨Z317,Z4143,(R Z6470 u88 88),Z317⟩,⟨(R Z1408 u92 92),(R Z4658 u56 56),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),Z5358,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),(R Z5721 u56 56),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4260,(R Z6670 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5094 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z5453,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3301 124),Z5845,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z967,Z4376,(R Z7055 u71 71),Z967⟩,⟨Z1846,Z5186,Z1846,Z1846⟩,⟨(R u124 Z2672 124),Z5537,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3545,(R Z6034 u70 70),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,Z6278,(R u65 Z34 65)⟩,⟨Z1172,Z4531,Z7739,Z1172⟩,⟨Z2179,(R Z5291 u103 103),Z2179,Z2179⟩,⟨(R u49 Z2908 49),Z5654,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,(R Z4176 u56 56),Z6546,Z459⟩,⟨(R u29 Z1483 29),(R Z4696 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z5388,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3095 124),Z5742,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z750 u47 47),Z4295,(R (R Z6718 u68 68) u70 70),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5473 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R Z5875 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z990,(R Z4406 u56 56),(R Z7187 u64 64),Z990⟩,⟨(R Z1920 u103 103),(R Z5209 u26 26),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z5564 u103 103),Z2742,Z2742⟩,⟨Z3618,(R Z6082 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z6382,Z88⟩,⟨(R (R Z1227 u8 8) u56 56),Z4572,(R Z7818 u44 44),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5313,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u124 Z2976 124),Z5675,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z512,(R Z4204 u26 26),Z6578,Z512⟩,⟨(R u93 Z1499 93),Z5058,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46) u47 47),(R Z5414 u56 56),(R (R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46) u47 47),(R (R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46) u47 47)⟩,⟨Z3176,(R Z5784 u56 56),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4320 u26 26),(R Z6808 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R Z5134 u56 56),Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z5495 u56 56),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,(R Z5966 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4442 u26 26),(R Z7363 u44 44),(R u28 Z1006 28)⟩,⟨(R Z1975 u70 70),(R Z5227 u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2775,(R Z5589 u26 26),Z2775,Z2775⟩,⟨Z3661,(R Z6132 u71 71),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z3958 u56 56),Z6430,(R u12 Z149 12)⟩,⟨(R Z1356 u92 92),Z4618,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2238,Z5335,Z2238,Z2238⟩,⟨Z3011,Z5697,Z3011,Z3011⟩⟩,⟨⟨Z558,Z4236,(R Z6638 u44 44),Z558⟩,⟨(R u93 Z1535 93),(R Z5075 u26 26),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R Z5434 u26 26),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3237 u47 47),(R Z5807 u56 56),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z925,Z4350,(R (R Z6864 u44 44) u68 68),Z925⟩,⟨Z1789,(R Z5157 u103 103),Z1789,Z1789⟩,⟨Z2626,(R (R Z5517 u26 26) u56 56),Z2626,Z2626⟩,⟨Z3489,(R (R Z6003 u44 44) u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4466 u26 26),(R (R Z7571 u44 44) u88 88),(R u93 Z1077 93)⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5247,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2805,(R Z5607 u26 26),Z2805,Z2805⟩,⟨Z3716,Z6184,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R Z6246 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4510,(R (R Z7659 u64 64) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5276,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u104 Z2872 104),(R Z5637 u26 26),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z321 u8 8),Z4152,(R Z6478 u88 88),(R Z321 u8 8)⟩,⟨Z1412,Z4671,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z5363,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,(R Z5726 u103 103),Z3043,Z3043⟩⟩,⟨⟨Z671,Z4266,Z6678,Z671⟩,⟨(R u93 Z1592 93),Z5100,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z5457,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3307 124),Z5852,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z971,Z4381,(R (R Z7100 u44 44) u71 71),Z971⟩,⟨Z1852,Z5193,Z1852,Z1852⟩,⟨Z2681,(R Z5543 u103 103),Z2681,Z2681⟩,⟨Z3553,(R Z6046 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R Z6290 u64 64),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R Z4537 u56 56),(R Z7752 u44 44),(R Z1196 u88 88)⟩,⟨Z2184,Z5296,Z2184,Z2184⟩,⟨(R u113 Z2933 113),Z5658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4186,Z6554,Z491⟩,⟨(R u93 Z1487 93),Z4708,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z5395 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z5748 u56 56),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4300 u56 56),(R (R Z6726 u68 68) u70 70),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5118 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z5479,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,Z5914,Z3339,Z3339⟩⟩,⟨⟨(R u28 Z994 28),Z4415,(R Z7258 u44 44),(R u28 Z994 28)⟩,⟨Z1934,(R Z5214 u103 103),Z1934,Z1934⟩,⟨Z2753,Z5572,Z2753,Z2753⟩,⟨Z3633,(R Z6094 u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R Z6398 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z4588,(R (R Z7831 u44 44) u64 64),(R u93 Z1286 93)⟩,⟨Z2220,Z5318,Z2220,Z2220⟩,⟨(R u124 Z2983 124),(R Z5680 u103 103),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4211,Z6586,(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),Z5062,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),Z5420,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3183 u46 46),(R (R Z5792 u56 56) u103 103),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4328,(R (R Z6820 u68 68) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z5139,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z5501,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R Z5978 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z1019,(R Z4446 u26 26),Z7390,Z1019⟩,⟨Z1996,Z5233,Z1996,Z1996⟩,⟨Z2779,(R Z5593 u26 26),Z2779,Z2779⟩,⟨Z3675,(R Z6148 u71 71),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4125,Z6438,(R u1 Z201 1)⟩,⟨Z1360,(R Z4624 u103 103),Z1360,Z1360⟩,⟨Z2269,(R Z5340 u26 26),Z2269,Z2269⟩,⟨(R Z3020 u60 60),(R Z5703 u56 56),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4240 u56 56),(R Z6648 u44 44),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5079,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R Z5438 u26 26),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3259,(R Z5813 u56 56),Z3259,Z3259⟩⟩,⟨⟨Z931,(R Z4354 u56 56),(R (R (R Z6868 u44 44) u64 64) u68 68),Z931⟩,⟨(R Z1813 u103 103),Z5163,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u56 56),Z5522,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3498,(R Z6010 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z1095,Z4470,(R Z7590 u44 44),Z1095⟩,⟨(R u45 Z2089 45),Z5252,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2817,(R (R Z5617 u26 26) u103 103),Z2817,Z2817⟩,⟨Z3733,Z6196,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,Z6258,(R u65 Z24 65)⟩,⟨Z1151,Z4517,(R (R (R Z7672 u44 44) u64 64) u88 88),Z1151⟩,⟨Z2164,Z5280,Z2164,Z2164⟩,⟨(R u104 Z2880 104),(R Z5642 u26 26),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4164,(R (R Z6490 u64 64) u88 88),(R u1 Z415 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z4680 u56 56),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2322 109),Z5371,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),(R Z5731 u103 103),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z696 u46 46),Z4276,(R Z6688 u64 64),(R Z696 u46 46)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z5462,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z5858 u56 56),Z3317,Z3317⟩⟩,⟨⟨Z981,Z4385,(R (R Z7136 u64 64) u71 71),Z981⟩,⟨(R u104 Z1861 104),Z5199,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2705,Z5552,Z2705,Z2705⟩,⟨Z3589,(R (R Z6056 u70 70) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3850,(R Z6356 u88 88),(R u1 Z42 1)⟩,⟨(R Z1200 u71 71),Z4547,(R Z7762 u64 64),(R Z1200 u71 71)⟩,⟨Z2188,Z5301,Z2188,Z2188⟩,⟨Z2952,(R Z5664 u103 103),Z2952,Z2952⟩⟩,⟨⟨Z503,Z4190,Z6562,Z503⟩,⟨(R u93 Z1491 93),(R Z4716 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z5403,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5763 u103 103),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4309,(R (R Z6742 u68 68) u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1727,(R (R Z5123 u26 26) u56 56),Z1727,Z1727⟩,⟨(R u113 Z2557 113),(R Z5483 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,Z5942,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z998 28),(R Z4425 u26 26),(R Z7286 u64 64),(R u28 Z998 28)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5218 u56 56),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2762,(R Z5577 u56 56),Z2762,Z2762⟩,⟨Z3642,(R Z6102 u71 71),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z6410,(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),Z4599,Z7846,(R u93 Z1299 93)⟩,⟨Z2225,(R Z5323 u56 56),Z2225,Z2225⟩,⟨(R u124 Z2987 124),(R Z5685 u103 103),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z525,Z4220,Z6594,Z525⟩,⟨(R u93 Z1527 93),Z5066,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2474 80),Z5425,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3207,Z5797,Z3207,Z3207⟩⟩,⟨⟨Z906,Z4334,(R (R Z6841 u44 44) u68 68),Z906⟩,⟨Z1763,Z5143,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z5508,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3458,(R Z5989 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4453 u26 26) u56 56),(R Z7506 u88 88),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z2003 u47 47),(R Z5238 u26 26),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2783,(R Z5598 u26 26),Z2783,Z2783⟩,⟨Z3684,(R Z6156 u71 71),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z265,Z4132,(R Z6446 u64 64),Z265⟩,⟨(R u28 Z1369 28),(R (R Z4635 u56 56) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u124 Z2276 124),(R Z5347 u26 26),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3026 124),(R Z5709 u103 103),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4251,Z6654,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1564 29),(R Z5084 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z5443,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3291 124),(R (R Z5824 u56 56) u103 103),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z936,Z4365,(R (R Z6877 u64 64) u68 68),Z936⟩,⟨Z1818,(R (R Z5168 u56 56) u103 103),Z1818,Z1818⟩,⟨(R u124 Z2659 124),Z5527,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3505,(R Z6018 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z1108,(R Z4484 u103 103),(R Z7614 u44 44),Z1108⟩,⟨Z2107,Z5257,Z2107,Z2107⟩,⟨Z2828,(R (R Z5621 u26 26) u56 56),Z2828,Z2828⟩,⟨Z3741,(R Z6208 u44 44),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z6218,(R u1 Z5 1)⟩,⟨Z1119,(R Z4498 u56 56),(R Z7629 u64 64),Z1119⟩,⟨(R u109 Z2122 109),Z5263,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),(R (R Z5627 u26 26) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4139 u26 26),(R Z6460 u88 88),(R Z270 u8 8)⟩,⟨Z1380,Z4651,Z1380,Z1380⟩,⟨(R u45 Z2310 45),Z5354,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3032 124),Z5718,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4257,Z6664,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5090,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z5449,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3296 124),(R (R Z5834 u56 56) u103 103),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z959,(R Z4370 u26 26),(R (R Z7017 u44 44) u70 70),Z959⟩,⟨(R (R Z1840 u40 40) u44 44),Z5182,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u124 Z2668 124),(R Z5534 u103 103),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3536,(R (R Z6028 u64 64) u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,Z6272,(R u65 Z30 65)⟩,⟨Z1164,Z4527,(R (R Z7687 u64 64) u88 88),Z1164⟩,⟨Z2176,(R Z5287 u103 103),Z2176,Z2176⟩,⟨(R u49 Z2901 49),(R (R Z5649 u26 26) u56 56),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R Z6541 u44 44),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),(R Z4693 u56 56),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z5382 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3089 124),Z5738,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4290,(R Z6700 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨Z1659,Z5110,Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z5468,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,Z5868,Z3323,Z3323⟩⟩,⟨⟨Z986,Z4403,Z7175,Z986⟩,⟨Z1894,Z5206,Z1894,Z1894⟩,⟨(R u113 Z2720 113),Z5558,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3614,(R (R Z6076 u44 44) u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R Z6376 u44 44),(R u65 Z70 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4560 u103 103),(R (R Z7781 u44 44) u64 64),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5308 u56 56),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z2971 u26 26),(R Z5672 u103 103),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4201 u26 26),(R Z6568 u64 64),(R Z508 u76 76)⟩,⟨(R u93 Z1496 93),Z4730,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z5410,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5778,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4316,(R Z6800 u68 68),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1736,(R Z5130 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R Z5490 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,(R (R Z5960 u68 68) u71 71),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4435 u26 26),(R Z7339 u88 88),(R u28 Z1003 28)⟩,⟨(R u104 Z1961 104),Z5224,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2771,Z5586,Z2771,Z2771⟩,⟨Z3652,(R (R Z6122 u71 71) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3918,(R Z6424 u44 44),(R u65 Z129 65)⟩,⟨Z1353,(R Z4608 u56 56),Z1353,Z1353⟩,⟨Z2235,Z5330,Z2235,Z2235⟩,⟨Z2992,Z5693,Z2992,Z2992⟩⟩,⟨⟨Z555,Z4231,(R Z6632 u44 44),Z555⟩,⟨(R u93 Z1532 93),Z5072,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5431 u26 26),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z5803 u56 56),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z922,Z4344,(R Z6852 u68 68),Z922⟩,⟨Z1785,Z5151,Z1785,Z1785⟩,⟨(R u113 Z2615 113),(R Z5514 u26 26),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R Z5996 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z1065,(R Z4463 u26 26),(R (R Z7551 u44 44) u64 64),Z1065⟩,⟨(R u104 (R u72 Z2072 72) 104),(R (R Z5243 u26 26) u56 56),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2801,(R Z5603 u26 26),Z2801,Z2801⟩,⟨Z3708,Z6170,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3765,Z6238,(R u1 Z11 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4506,(R (R Z7651 u64 64) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2144,Z5272,Z2144,Z2144⟩,⟨Z2868,(R Z5632 u26 26),Z2868,Z2868⟩⟩,⟨⟨Z318,Z4144,(R Z6472 u88 88),Z318⟩,⟨(R Z1409 u92 92),(R Z4659 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2315 109),(R Z5359 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z5723,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4262 u26 26),(R Z6672 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5096,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z5454,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3302 124),Z5846,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z968,Z4377,(R (R Z7056 u71 71) u88 88),Z968⟩,⟨Z1847,(R Z5188 u56 56),Z1847,Z1847⟩,⟨Z2673,(R Z5538 u56 56),Z2673,Z2673⟩,⟨Z3546,(R Z6036 u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3822,Z6280,Z35⟩,⟨Z1174,Z4532,(R Z7740 u64 64),Z1174⟩,⟨Z2180,Z5292,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z5655 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4182,Z6548,(R u12 Z460 12)⟩,⟨(R u93 Z1484 93),Z4703,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z5389,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3099 124),(R Z5743 u56 56),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4296,(R (R Z6721 u68 68) u70 70),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5115 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z5475,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,Z5886,Z3333,Z3333⟩⟩,⟨⟨(R u28 Z991 28),(R Z4407 u56 56),(R (R Z7237 u64 64) u88 88),(R u28 Z991 28)⟩,⟨Z1924,Z5210,Z1924,Z1924⟩,⟨Z2743,Z5567,Z2743,Z2743⟩,⟨Z3619,(R Z6084 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,Z6384,(R u1 Z89 1)⟩,⟨Z1254,(R Z4575 u56 56),(R (R Z7822 u44 44) u64 64),Z1254⟩,⟨(R Z2215 u47 47),(R Z5314 u26 26),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2978,(R Z5676 u56 56),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z513 12),Z4206,Z6580,(R u12 Z513 12)⟩,⟨Z1500,Z5059,Z1500,Z1500⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z5417,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z5785 u56 56),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4322,(R Z6812 u68 68),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5136,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z5497,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3388,(R Z5968 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z1007 28),(R Z4443 u26 26),(R Z7369 u64 64),(R u28 Z1007 28)⟩,⟨Z1989,Z5228,Z1989,Z1989⟩,⟨Z2776,(R (R Z5590 u26 26) u103 103),Z2776,Z2776⟩,⟨Z3668,(R Z6134 u71 71),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4122,Z6432,(R u12 Z161 12)⟩,⟨(R Z1357 u92 92),Z4619,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2239,(R Z5336 u56 56),Z2239,Z2239⟩,⟨Z3016,(R Z5698 u56 56),Z3016,Z3016⟩⟩,⟨⟨(R Z559 u76 76),(R Z4237 u56 56),(R Z6640 u44 44),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z5076,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),(R (R Z5435 u26 26) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3242,Z5809,Z3242,Z3242⟩⟩,⟨⟨Z926,Z4351,(R (R Z6865 u44 44) u68 68),Z926⟩,⟨Z1791,Z5159,Z1791,Z1791⟩,⟨Z2628,(R Z5519 u26 26),Z2628,Z2628⟩,⟨Z3491,(R (R Z6004 u44 44) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4467 u26 26),(R Z7572 u88 88),(R u93 Z1082 93)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5248,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2807,(R Z5612 u26 26),Z2807,Z2807⟩,⟨Z3719,(R Z6186 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z6248 u88 88),(R u65 Z21 65)⟩,⟨(R Z1146 u70 70),Z4511,(R (R Z7667 u44 44) u88 88),(R Z1146 u70 70)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5277 u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u104 Z2874 104),(R Z5638 u26 26),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z323 u8 8),Z4156,(R Z6480 u88 88),(R Z323 u8 8)⟩,⟨(R u28 Z1418 28),Z4675,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2319 109),Z5364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,(R Z5727 u103 103),Z3044,Z3044⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4270,Z6680,(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5101,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z5458,Z2522,Z2522⟩,⟨(R u124 Z3308 124),(R Z5853 u56 56),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z972,Z4382,(R (R Z7106 u64 64) u71 71),Z972⟩,⟨(R u104 Z1855 104),Z5194,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2682 49),Z5546,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3555,(R Z6048 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R Z6292 u64 64),(R u1 Z39 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4538 u56 56),(R (R Z7753 u44 44) u64 64),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2185,Z5297,Z2185,Z2185⟩,⟨(R u113 Z2934 113),(R Z5659 u56 56),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,Z4187,Z6556,Z492⟩,⟨(R u93 Z1488 93),(R Z4713 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z5396 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z5749 u56 56),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4305,(R (R (R Z6730 u64 64) u68 68) u70 70),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5119 u26 26) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z5480,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3340,(R Z5926 u44 44),Z3340,Z3340⟩⟩,⟨⟨Z995,Z4416,(R Z7274 u44 44),Z995⟩,⟨Z1943,Z5215,Z1943,Z1943⟩,⟨Z2754,(R Z5573 u56 56),Z2754,Z2754⟩,⟨Z3635,(R Z6096 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R Z6400 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R Z4592 u103 103),(R (R Z7832 u44 44) u64 64),(R u93 Z1287 93)⟩,⟨Z2222,(R Z5319 u103 103),Z2222,Z2222⟩,⟨(R u124 Z2984 124),(R Z5681 u103 103),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4212,Z6588,(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z5063,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2469 104),Z5422,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3195,(R Z5794 u103 103),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4330,(R (R (R Z6822 u44 44) u68 68) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R Z5140 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z5502,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R Z5980 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4450 u26 26),Z7495,(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5234,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2780,(R (R Z5594 u26 26) u56 56),Z2780,Z2780⟩,⟨Z3677,(R Z6150 u71 71),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4126,Z6440,(R (R Z244 u70 70) u71 71)⟩,⟨(R u28 Z1364 28),(R Z4628 u103 103),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2270,(R Z5341 u26 26),Z2270,Z2270⟩,⟨(R Z3021 u60 60),(R Z5704 u56 56),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4246,(R (R Z6650 u44 44) u64 64),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),(R Z5080 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z5439 u26 26) u56 56),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3260,Z5816,Z3260,Z3260⟩⟩,⟨⟨Z932,(R Z4356 u56 56),(R Z6870 u68 68),Z932⟩,⟨(R Z1814 u103 103),Z5164,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),Z5523,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3500,(R Z6012 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z1099,Z4472,(R Z7596 u64 64),Z1099⟩,⟨(R u45 Z2090 45),Z5253,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2818,(R Z5618 u26 26),Z2818,Z2818⟩,⟨Z3735,Z6198,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z6260,(R u65 Z25 65)⟩,⟨Z1152,Z4520,(R (R Z7677 u64 64) u88 88),Z1152⟩,⟨Z2166,(R Z5281 u56 56),Z2166,Z2166⟩,⟨(R u104 Z2883 104),(R (R Z5643 u26 26) u56 56),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4167,(R (R Z6492 u64 64) u88 88),(R u1 Z420 1)⟩,⟨(R (R u28 (R Z1435 u26 26) 28) u60 60),Z4687,(R (R u28 (R Z1435 u26 26) 28) u60 60),(R (R u28 (R Z1435 u26 26) 28) u60 60)⟩,⟨(R u109 Z2323 109),Z5376,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3081 124),Z5733,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z713 80),Z4278,Z6690,(R u80 Z713 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5105,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z5463,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R Z5859 u56 56),Z3318,Z3318⟩⟩,⟨⟨Z982,Z4388,(R (R Z7154 u44 44) u71 71),Z982⟩,⟨(R Z1868 u68 68),Z5201,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2708 113),Z5553,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3591,(R Z6062 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3852,Z6362,(R u1 Z43 1)⟩,⟨Z1202,Z4548,(R Z7776 u44 44),Z1202⟩,⟨Z2189,Z5302,Z2189,Z2189⟩,⟨Z2963,Z5666,Z2963,Z2963⟩⟩,⟨⟨Z504,Z4194,Z6564,Z504⟩,⟨(R u93 Z1492 93),(R Z4717 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R Z5404 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5764 u56 56) u103 103),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4310,(R (R Z6757 u44 44) u68 68),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1729,(R Z5126 u26 26),Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R Z5484 u56 56) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,Z5946,Z3357,Z3357⟩⟩,⟨⟨Z999,(R Z4426 u26 26),(R Z7320 u88 88),Z999⟩,⟨(R Z1949 u46 46),Z5220,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2764,Z5579,Z2764,Z2764⟩,⟨Z3644,(R Z6106 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z6412,(R u1 Z103 1)⟩,⟨Z1341,Z4600,Z1341,Z1341⟩,⟨Z2229,Z5325,Z2229,Z2229⟩,⟨(R u124 Z2988 124),(R Z5686 u103 103),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z531,(R Z4224 u103 103),Z6596,Z531⟩,⟨(R u93 Z1528 93),Z5067,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5426,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3208,(R Z5798 u56 56),Z3208,Z3208⟩⟩,⟨⟨(R Z907 u26 26),Z4336,(R Z6844 u68 68),(R Z907 u26 26)⟩,⟨Z1765,(R Z5144 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z5509 u26 26),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z5990 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z4454 u26 26) u56 56),(R (R Z7511 u64 64) u88 88),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u104 Z2068 104),(R (R Z5239 u26 26) u103 103),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2784,(R Z5599 u26 26),Z2784,Z2784⟩,⟨Z3697,(R Z6158 u71 71),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z266,Z4135,(R Z6448 u64 64),Z266⟩,⟨(R u28 Z1370 28),(R (R Z4636 u56 56) u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u124 Z2280 124),(R (R Z5348 u26 26) u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3028 124),Z5712,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4252,Z6656,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1565 29),Z5086,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z5445,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3292,(R (R Z5828 u56 56) u103 103),Z3292,Z3292⟩⟩,⟨⟨Z941,Z4366,(R (R Z6925 u44 44) u70 70),Z941⟩,⟨Z1821,(R Z5170 u103 103),Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R Z5528 u56 56),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3506,(R Z6020 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z1111,Z4487,(R (R Z7617 u44 44) u64 64),Z1111⟩,⟨(R u109 Z2110 109),Z5259,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R Z5623 u26 26),Z2831,Z2831⟩,⟨Z3756,Z6210,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z6220,(R u1 Z6 1)⟩,⟨Z1120,(R Z4499 u56 56),(R Z7643 u88 88),Z1120⟩,⟨(R u109 Z2128 109),(R Z5264 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2838 u103 103),(R (R (R Z5628 u26 26) u56 56) u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z314,(R Z4140 u26 26),(R (R Z6466 u44 44) u88 88),Z314⟩,⟨Z1406,Z4655,Z1406,Z1406⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5355 u103 103),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u124 Z3033 124),Z5719,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4258,Z6666,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),Z5091,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z5450 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3297 124),(R Z5837 u103 103),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z960,(R Z4372 u26 26),(R (R (R Z7021 u44 44) u64 64) u70 70),Z960⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5183 u56 56),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u124 Z2669 124),Z5535,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3540,(R (R Z6030 u70 70) u71 71),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,Z6274,(R u65 Z31 65)⟩,⟨Z1167,Z4528,(R Z7734 u44 44),Z1167⟩,⟨Z2177,(R (R Z5288 u56 56) u103 103),Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R Z5652 u26 26),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4174 u56 56),(R Z6542 u44 44),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),(R Z4694 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),Z5385,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3090 124),(R Z5739 u56 56),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4293,(R Z6708 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5111 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5469 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R Z5871 u56 56),Z3325,Z3325⟩⟩,⟨⟨Z988,Z4404,(R Z7176 u88 88),Z988⟩,⟨(R u109 Z1905 109),Z5207,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z5561 u103 103),Z2731,Z2731⟩,⟨Z3615,(R Z6078 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z6378,(R u65 Z71 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4564,(R Z7786 u64 64),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5309 u56 56),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u124 Z2973 124),Z5673,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4202 u26 26),(R Z6574 u44 44),(R Z509 u76 76)⟩,⟨(R u93 Z1497 93),Z4731,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z5411,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5779 u56 56),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4318 u26 26),(R (R Z6805 u64 64) u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5132,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z5493,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3380,(R Z5962 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4436 u26 26),(R (R Z7342 u64 64) u88 88),(R u28 Z1004 28)⟩,⟨(R u104 Z1962 104),Z5225,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2773,(R Z5587 u26 26),Z2773,Z2773⟩,⟨Z3654,(R (R Z6124 u71 71) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3926,Z6426,(R u65 Z130 65)⟩,⟨(R Z1354 u92 92),Z4614,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2236,Z5331,Z2236,Z2236⟩,⟨Z2997,(R Z5694 u56 56),Z2997,Z2997⟩⟩,⟨⟨Z556,Z4232,(R Z6634 u44 44),Z556⟩,⟨(R u93 Z1533 93),Z5073,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R Z5432 u26 26),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3234 u47 47) u64 64),Z5805,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z923,Z4346,(R (R Z6855 u64 64) u68 68),Z923⟩,⟨Z1787,Z5152,Z1787,Z1787⟩,⟨(R u113 Z2616 113),(R Z5515 u26 26),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R (R Z6001 u44 44) u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4464 u26 26),(R Z7556 u64 64),(R u93 Z1070 93)⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z5245 u26 26),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2802,(R (R Z5604 u26 26) u56 56),Z2802,Z2802⟩,⟨Z3710,Z6172,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z6242,(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),Z4507,(R (R Z7653 u44 44) u88 88),(R Z1143 u88 88)⟩,⟨Z2146,(R Z5273 u56 56),Z2146,Z2146⟩,⟨(R u104 Z2869 104),(R Z5633 u26 26),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z319,Z4147,(R Z6474 u88 88),Z319⟩,⟨(R Z1410 u92 92),(R Z4660 u56 56),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2316 109),Z5361,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,Z5724,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4264 u26 26),Z6674,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z5097,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z5455,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3303 124),(R Z5848 u56 56),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z969,Z4379,(R (R Z7061 u44 44) u71 71),Z969⟩,⟨(R u104 Z1849 104),(R Z5189 u56 56),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u124 Z2674 124),Z5540,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3547,(R Z6038 u70 70),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z6288,(R u1 Z36 1)⟩,⟨Z1187,Z4535,(R Z7748 u44 44),Z1187⟩,⟨Z2182,Z5293,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z5656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4183,Z6550,(R u12 Z470 12)⟩,⟨(R u93 Z1485 93),Z4704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R Z5392 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z5745,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4297 u56 56),(R (R Z6722 u68 68) u70 70),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5116 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z5476,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3335,Z5890,Z3335,Z3335⟩⟩,⟨⟨Z992,(R Z4408 u56 56),(R Z7250 u44 44),Z992⟩,⟨Z1930,Z5211,Z1930,Z1930⟩,⟨Z2751,(R Z5568 u56 56),Z2751,Z2751⟩,⟨Z3620,(R Z6086 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,Z6386,(R u1 Z90 1)⟩,⟨(R Z1278 u26 26),(R Z4576 u56 56),(R Z7825 u44 44),(R Z1278 u26 26)⟩,⟨Z2217,Z5315,Z2217,Z2217⟩,⟨Z2979,Z5678,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z515 12),Z4207,Z6582,(R u12 Z515 12)⟩,⟨(R u29 Z1502 29),(R Z5060 u26 26),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R Z5418 u26 26),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),Z5788,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4325,(R (R Z6817 u64 64) u68 68),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5137,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z5498,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R Z5974 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z1008,(R Z4444 u26 26),(R Z7379 u44 44),Z1008⟩,⟨Z1990,Z5229,Z1990,Z1990⟩,⟨Z2777,(R Z5591 u26 26),Z2777,Z2777⟩,⟨Z3672,(R (R Z6142 u44 44) u71 71),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4123,Z6434,(R Z164 u8 8)⟩,⟨Z1358,Z4620,Z1358,Z1358⟩,⟨Z2240,Z5338,Z2240,Z2240⟩,⟨Z3017,Z5700,Z3017,Z3017⟩⟩,⟨⟨(R Z560 u76 76),(R Z4238 u56 56),(R Z6644 u44 44),(R Z560 u76 76)⟩,⟨Z1552,Z5077,Z1552,Z1552⟩,⟨(R u49 Z2497 49),(R Z5436 u26 26),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3245,Z5810,Z3245,Z3245⟩⟩,⟨⟨Z927,Z4352,(R (R Z6866 u44 44) u68 68),Z927⟩,⟨Z1799,Z5160,Z1799,Z1799⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5520 u26 26),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3493,(R Z6006 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4468 u26 26),(R (R Z7577 u64 64) u88 88),(R u93 Z1083 93)⟩,⟨Z2083,Z5249,Z2083,Z2083⟩,⟨(R Z2810 u56 56),(R (R Z5613 u26 26) u56 56),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3721,Z6193,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,Z6253,(R u65 Z22 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4512,(R (R Z7668 u44 44) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5278,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2877,(R (R Z5639 u26 26) u56 56),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),(R Z4159 u103 103),(R Z6484 u88 88),(R u1 Z408 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z4678 u56 56),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2320 109),Z5368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,(R (R Z5728 u56 56) u103 103),Z3051,Z3051⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4273,Z6682,(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R Z5102 u26 26),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z5459,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3309 124),Z5855,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z979,Z4383,(R (R (R Z7111 u44 44) u71 71) u88 88),Z979⟩,⟨(R u104 Z1856 104),Z5196,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2687 49),(R Z5547 u56 56),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3559,(R Z6050 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,Z6350,(R u1 Z40 1)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z4539 u56 56),(R Z7758 u64 64),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2186,Z5298,Z2186,Z2186⟩,⟨Z2942,Z5661,Z2942,Z2942⟩⟩,⟨⟨Z495,Z4188,Z6558,Z495⟩,⟨(R u93 Z1489 93),(R Z4714 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z5398,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z5752,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4306,(R (R Z6738 u68 68) u71 71),(R u80 Z807 80)⟩,⟨Z1712,(R Z5121 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z5481 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,Z5930,Z3351,Z3351⟩⟩,⟨⟨Z996,Z4420,(R (R Z7277 u44 44) u64 64),Z996⟩,⟨(R (R Z1945 u40 40) u46 46),Z5216,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2755 u56 56),Z5575,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3639,(R (R Z6098 u64 64) u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R Z6402 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z4595,Z7835,(R u93 Z1292 93)⟩,⟨Z2223,Z5321,Z2223,Z2223⟩,⟨(R u124 Z2985 124),(R Z5682 u103 103),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4213,Z6590,(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z5064,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z5423 u103 103),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3205,(R Z5795 u103 103),Z3205,Z3205⟩⟩,⟨⟨Z883,Z4332,(R (R Z6823 u68 68) u88 88),Z883⟩,⟨Z1761,Z5141,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z5504 u56 56),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,(R (R Z5982 u68 68) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4451 u26 26),(R Z7500 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5235 u26 26),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2781,(R Z5596 u26 26),Z2781,Z2781⟩,⟨Z3680,(R Z6152 u71 71),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z256,Z4128,Z6442,Z256⟩,⟨(R u28 Z1365 28),(R Z4631 u103 103),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u124 Z2271 124),(R Z5342 u26 26),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3023 u60 60),Z5707,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4247,(R (R Z6651 u44 44) u64 64),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),Z5082,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z5441 u26 26),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3261,(R Z5818 u103 103),Z3261,Z3261⟩⟩,⟨⟨Z933,Z4362,(R (R Z6873 u64 64) u68 68),Z933⟩,⟨Z1815,(R Z5166 u103 103),Z1815,Z1815⟩,⟨(R (R Z2653 u56 56) u60 60),Z5525,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3501,(R Z6014 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z1105,Z4476,(R Z7598 u44 44),Z1105⟩,⟨(R u45 Z2095 45),(R Z5254 u56 56),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2820,(R Z5619 u26 26),Z2820,Z2820⟩,⟨Z3737,Z6200,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z6266 u44 44),(R u65 Z26 65)⟩,⟨Z1154,(R Z4521 u103 103),(R Z7680 u88 88),Z1154⟩,⟨Z2170,Z5283,Z2170,Z2170⟩,⟨(R Z2888 u88 88),(R Z5645 u26 26),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z4168,Z6533,(R u1 Z421 1)⟩,⟨(R u29 Z1468 29),Z4688,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z5377,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3083 124),(R Z5734 u56 56),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z722 u70 70),Z4280,Z6692,(R Z722 u70 70)⟩,⟨(R u80 Z1642 80),Z5106,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2527 49),Z5464,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z5862,Z3319,Z3319⟩⟩,⟨⟨Z983,(R Z4392 u103 103),(R (R (R Z7157 u44 44) u64 64) u71 71),Z983⟩,⟨(R u45 Z1873 45),Z5202,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z5554,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3595,(R Z6066 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z6366,(R u1 Z44 1)⟩,⟨Z1203,Z4551,(R Z7777 u44 44),Z1203⟩,⟨Z2203,(R Z5303 u56 56),Z2203,Z2203⟩,⟨(R Z2967 u60 60),Z5667,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z505,Z4196,(R Z6565 u64 64),Z505⟩,⟨(R u93 Z1493 93),(R Z4718 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z5406,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z5768,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4312,(R (R Z6772 u44 44) u68 68),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1730,Z5127,Z1730,Z1730⟩,⟨Z2574,(R Z5486 u103 103),Z2574,Z2574⟩,⟨Z3359,(R (R Z5954 u68 68) u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4428 u26 26),(R Z7325 u44 44),(R u28 Z1000 28)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5221,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2768,Z5580,Z2768,Z2768⟩,⟨Z3645,(R Z6114 u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z6414,(R u1 Z104 1)⟩,⟨Z1342,Z4602,Z1342,Z1342⟩,⟨Z2230,Z5326,Z2230,Z2230⟩,⟨Z2989,Z5688,Z2989,Z2989⟩⟩,⟨⟨Z550,Z4225,(R Z6598 u64 64),Z550⟩,⟨(R u93 Z1529 93),Z5068,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2478 104),(R Z5427 u56 56),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3209,Z5800,Z3209,Z3209⟩⟩,⟨⟨(R Z908 u26 26),(R Z4337 u103 103),(R (R Z6847 u64 64) u68 68),(R Z908 u26 26)⟩,⟨Z1770,Z5146,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z5510 u26 26),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R Z5992 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z4455 u26 26) u56 56),(R Z7524 u44 44),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z5240 u26 26),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2785,(R (R Z5600 u26 26) u103 103),Z2785,Z2785⟩,⟨Z3699,(R Z6160 u71 71),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z267,Z4136,(R Z6454 u88 88),Z267⟩,⟨Z1374,(R Z4643 u103 103),Z1374,Z1374⟩,⟨(R u124 Z2282 124),(R Z5350 u26 26),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3029 124),(R Z5713 u56 56),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4254,Z6658,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1566 29),Z5087,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z5446 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3293,(R Z5830 u103 103),Z3293,Z3293⟩⟩,⟨⟨Z946,Z4367,(R (R Z6952 u44 44) u70 70),Z946⟩,⟨Z1822,(R Z5171 u103 103),Z1822,Z1822⟩,⟨(R u124 Z2663 124),Z5530,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3525,(R Z6022 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z1114,Z4495,(R Z7622 u64 64),Z1114⟩,⟨(R u109 Z2115 109),(R Z5260 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),(R Z5624 u26 26),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3758,Z6212,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z6230 u64 64),(R u1 Z8 1)⟩,⟨Z1128,(R Z4500 u56 56),(R (R Z7645 u44 44) u88 88),Z1128⟩,⟨Z2133,Z5266,Z2133,Z2133⟩,⟨(R Z2839 u103 103),(R (R Z5630 u26 26) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,Z4142,(R (R Z6468 u44 44) u88 88),Z315⟩,⟨(R Z1407 u92 92),Z4656,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2313 109),Z5357,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),Z5720,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4259,Z6668,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),Z5093,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z5452,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3299,(R Z5843 u56 56),Z3299,Z3299⟩⟩,⟨⟨Z962,Z4374,(R Z7029 u70 70),Z962⟩,⟨(R u104 Z1845 104),Z5185,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u124 Z2671 124),Z5536,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3542,(R (R Z6032 u70 70) u71 71),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z6276,(R u65 Z32 65)⟩,⟨Z1170,Z4529,Z7735,Z1170⟩,⟨Z2178,(R Z5290 u103 103),Z2178,Z2178⟩,⟨(R u49 Z2907 49),Z5653,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z455,(R Z4175 u56 56),(R Z6544 u44 44),Z455⟩,⟨(R u29 Z1476 29),(R Z4695 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),(R Z5386 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3092 124),Z5741,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4294,(R Z6712 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5113,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z5472,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,(R Z5874 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z989,(R Z4405 u56 56),(R Z7181 u44 44),Z989⟩,⟨(R u109 Z1906 109),Z5208,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z5562 u56 56) u103 103),Z2734,Z2734⟩,⟨Z3617,(R Z6080 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3866,Z6380,(R (R Z87 u68 68) u70 70)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4568,Z7789,(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5312,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u124 Z2975 124),Z5674,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4203 u26 26),(R Z6576 u44 44),(R Z511 u76 76)⟩,⟨(R u93 Z1498 93),Z4732,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R (R (R Z2456 u40 40) u44 44) u46 46) u47 47) u64 64),(R Z5413 u56 56),(R (R (R (R (R Z2456 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2456 u40 40) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3158,Z5782,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4319 u26 26),(R (R Z6806 u68 68) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5133,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z5494,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,(R Z5964 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z1005,(R (R Z4440 u26 26) u103 103),(R Z7355 u44 44),Z1005⟩,⟨Z1967,Z5226,Z1967,Z1967⟩,⟨Z2774,(R Z5588 u26 26),Z2774,Z2774⟩,⟨Z3656,(R Z6130 u71 71),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3934,Z6428,(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1355 u92 92),Z4616,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2237,Z5334,Z2237,Z2237⟩,⟨Z2999,Z5696,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4235,(R Z6636 u44 44),Z557⟩,⟨(R u93 Z1534 93),Z5074,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),(R Z5433 u26 26),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3235 u47 47) u64 64),Z5806,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z924,Z4349,(R (R Z6863 u44 44) u68 68),Z924⟩,⟨Z1788,Z5156,Z1788,Z1788⟩,⟨(R u113 Z2617 113),(R Z5516 u26 26),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,(R (R Z6002 u44 44) u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4465 u26 26),Z7559,(R u93 Z1076 93)⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5246 u26 26),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2804,(R Z5606 u26 26),Z2804,Z2804⟩,⟨Z3712,Z6178,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,Z6244,(R u65 Z19 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4508,(R Z7654 u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2156,Z5275,Z2156,Z2156⟩,⟨Z2871,(R (R Z5634 u26 26) u56 56),Z2871,Z2871⟩⟩,⟨⟨Z320,Z4148,(R Z6476 u88 88),Z320⟩,⟨(R Z1411 u92 92),Z4668,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2317 109),Z5362,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,(R Z5725 u103 103),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4265,Z6676,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5098 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z5456 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3305,(R Z5849 u56 56),Z3305,Z3305⟩⟩,⟨⟨Z970,Z4380,(R Z7064 u71 71),Z970⟩,⟨(R u104 Z1850 104),Z5192,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2677,Z5541,Z2677,Z2677⟩,⟨Z3550,(R Z6040 u70 70),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z6289 u64 64),(R u1 Z37 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z4536,(R Z7751 u44 44),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2183,(R Z5294 u56 56),Z2183,Z2183⟩,⟨(R u113 Z2928 113),Z5657,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4184,Z6552,(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),Z4707,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z5393 u56 56) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z5746,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4298 u56 56),(R (R Z6725 u68 68) u70 70),(R Z776 u71 71)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5117 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5477 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,Z5902,Z3337,Z3337⟩⟩,⟨⟨Z993,Z4413,(R Z7256 u64 64),Z993⟩,⟨Z1931,Z5213,Z1931,Z1931⟩,⟨Z2752,Z5570,Z2752,Z2752⟩,⟨Z3632,(R Z6088 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z6390,(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z4584,(R (R Z7826 u44 44) u64 64),(R u93 Z1281 93)⟩,⟨Z2219,Z5317,Z2219,Z2219⟩,⟨Z2982,Z5679,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z517 12),Z4208,Z6584,(R u12 Z517 12)⟩,⟨(R u29 Z1503 29),Z5061,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),Z5419,(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z5791 u103 103),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R (R Z6819 u68 68) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,Z5138,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z5499 u56 56),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z5976 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4445 u26 26),(R (R Z7382 u44 44) u64 64),(R u28 Z1009 28)⟩,⟨Z1993,(R Z5231 u56 56),Z1993,Z1993⟩,⟨Z2778,(R Z5592 u26 26),Z2778,Z2778⟩,⟨Z3674,(R Z6146 u71 71),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4124,Z6436,(R u1 Z195 1)⟩,⟨(R Z1359 u92 92),(R Z4623 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,Z5339,Z2241,Z2241⟩,⟨Z3018,Z5701,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),(R Z4239 u56 56),(R Z6646 u44 44),(R Z561 u76 76)⟩,⟨Z1553,Z5078,Z1553,Z1553⟩,⟨(R u49 Z2498 49),(R Z5437 u26 26),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3258,(R Z5812 u56 56),Z3258,Z3258⟩⟩,⟨⟨Z929,(R Z4353 u56 56),(R (R Z6867 u44 44) u68 68),Z929⟩,⟨(R Z1812 u103 103),(R Z5161 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2650 u56 56) u60 60),Z5521,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3495,(R Z6008 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z1091,Z4469,Z7588,Z1091⟩,⟨(R u45 Z2084 45),Z5251,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2815,(R Z5616 u26 26),Z2815,Z2815⟩,⟨Z3724,Z6194,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z6256,(R u65 Z23 65)⟩,⟨Z1148,Z4516,(R (R Z7669 u44 44) u88 88),Z1148⟩,⟨(R (R Z2162 u44 44) u46 46),Z5279,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u104 Z2878 104),(R Z5641 u26 26),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4160 u103 103),(R Z6488 u88 88),(R u1 Z414 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z4679 u56 56),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2321 109),(R Z5369 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3079 124),(R Z5730 u103 103),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4274,Z6684,(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5103,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z5460 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3314,Z5856,Z3314,Z3314⟩⟩,⟨⟨Z980,Z4384,(R (R (R Z7117 u64 64) u71 71) u88 88),Z980⟩,⟨Z1858,Z5198,Z1858,Z1858⟩,⟨(R u49 Z2693 49),Z5550,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3585,(R (R Z6054 u70 70) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z6354 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4540 u56 56),Z7761,(R (R Z1199 u71 71) u88 88)⟩,⟨Z2187,(R Z5299 u56 56),Z2187,Z2187⟩,⟨Z2946,Z5662,Z2946,Z2946⟩⟩,⟨⟨Z502,Z4189,Z6560,Z502⟩,⟨(R u93 Z1490 93),(R Z4715 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2381,(R Z5399 u56 56),Z2381,Z2381⟩,⟨Z3105,Z5760,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4308,(R (R (R Z6741 u44 44) u68 68) u71 71),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1723,(R Z5122 u26 26),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z5482 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z5934,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z997 28),(R Z4422 u26 26),Z7285,(R u28 Z997 28)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5217,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2757 u56 56),Z5576,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3641,(R (R Z6100 u64 64) u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z6404 u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z4596,Z7844,(R u93 Z1293 93)⟩,⟨Z2224,Z5322,Z2224,Z2224⟩,⟨(R u124 Z2986 124),(R (R Z5683 u56 56) u103 103),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z524,Z4216,Z6592,Z524⟩,⟨(R u29 Z1510 29),(R Z5065 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2472 104),Z5424,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3206,Z5796,Z3206,Z3206⟩⟩,⟨⟨(R Z904 u26 26),Z4333,(R (R (R Z6828 u64 64) u68 68) u88 88),(R Z904 u26 26)⟩,⟨Z1762,Z5142,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z5505 u56 56),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R (R Z5984 u68 68) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4452 u26 26),(R (R Z7505 u44 44) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5236 u26 26),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2782,(R Z5597 u26 26),Z2782,Z2782⟩,⟨Z3682,(R Z6154 u71 71),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z257,Z4130,Z6444,Z257⟩,⟨(R u28 Z1368 28),(R Z4632 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u124 Z2274 124),(R Z5343 u26 26),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3025,Z5708,Z3025,Z3025⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4248,(R (R Z6652 u44 44) u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1557 29),Z5083,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z5442 u26 26),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R (R Z5819 u56 56) u103 103),Z3263,Z3263⟩⟩,⟨⟨Z934,Z4364,(R Z6876 u68 68),Z934⟩,⟨(R Z1817 u103 103),(R Z5167 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),Z5526,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3503,(R Z6016 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z1107,Z4477,Z7599,Z1107⟩,⟨(R u45 Z2096 45),Z5256,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2822,(R Z5620 u26 26),Z2822,Z2822⟩,⟨Z3738,(R Z6206 u44 44),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z6268 u44 44),(R u65 Z27 65)⟩,⟨Z1155,(R Z4523 u103 103),(R (R Z7681 u64 64) u88 88),Z1155⟩,⟨Z2171,Z5284,Z2171,Z2171⟩,⟨Z2893,(R Z5646 u26 26),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4170,Z6534,(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z4691,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z5378 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3084 124),Z5736,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z724,(R Z4282 u103 103),Z6694,Z724⟩,⟨(R u80 Z1648 80),(R Z5107 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2528 49),(R Z5465 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,(R Z5864 u56 56),Z3320,Z3320⟩⟩,⟨⟨Z984,Z4395,(R Z7165 u71 71),Z984⟩,⟨(R u45 Z1885 45),Z5203,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),(R Z5555 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3596,(R Z6068 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,Z6368,(R u1 Z45 1)⟩,⟨Z1206,Z4552,(R Z7779 u44 44),Z1206⟩,⟨Z2204,Z5305,Z2204,Z2204⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z5668 u56 56),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4199,(R Z6566 u64 64),(R Z506 u76 76)⟩,⟨(R u93 Z1494 93),(R Z4719 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5407,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5772,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),Z4313,(R Z6793 u68 68),(R u80 Z819 80)⟩,⟨Z1733,Z5128,Z1733,Z1733⟩,⟨Z2575,(R Z5487 u103 103),Z2575,Z2575⟩,⟨Z3372,(R (R Z5956 u68 68) u70 70),Z3372,Z3372⟩⟩,⟨⟨Z1001,(R Z4432 u26 26),Z7328,Z1001⟩,⟨(R u104 Z1951 104),(R Z5222 u26 26),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2769,(R Z5582 u56 56),Z2769,Z2769⟩,⟨Z3649,(R Z6118 u71 71),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z113,Z3885,Z6416,Z113⟩,⟨Z1350,Z4603,Z1350,Z1350⟩,⟨Z2232,(R Z5327 u26 26),Z2232,Z2232⟩,⟨Z2990,(R Z5689 u56 56),Z2990,Z2990⟩⟩,⟨⟨Z551,Z4227,(R Z6600 u64 64),Z551⟩,⟨(R u93 Z1530 93),(R Z5069 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5429,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3211,Z5801,Z3211,Z3211⟩⟩,⟨⟨Z920,(R Z4338 u103 103),(R (R Z6849 u44 44) u68 68),Z920⟩,⟨Z1782,Z5147,Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z5511 u26 26),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R Z5993 u68 68),Z3463,Z3463⟩⟩,⟨⟨Z1042,(R (R Z4456 u26 26) u56 56),(R Z7532 u44 44),Z1042⟩,⟨(R u104 Z2070 104),(R Z5241 u26 26),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2786,(R Z5601 u26 26),Z2786,Z2786⟩,⟨Z3703,(R (R Z6166 u64 64) u71 71),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4137 u26 26),(R Z6456 u88 88),(R Z268 u8 8)⟩,⟨Z1375,(R Z4644 u103 103),Z1375,Z1375⟩,⟨(R Z2290 u76 76),(R Z5351 u26 26),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3030 124),Z5716,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z618,Z4255,Z6660,Z618⟩,⟨(R u29 Z1567 29),Z5088,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z5447,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3294,(R Z5831 u103 103),Z3294,Z3294⟩⟩,⟨⟨Z955,Z4368,(R Z6954 u70 70),Z955⟩,⟨Z1828,(R Z5179 u56 56),Z1828,Z1828⟩,⟨(R u124 Z2665 124),Z5531,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3528,(R Z6024 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z1116,Z4496,Z7625,Z1116⟩,⟨(R u109 Z2116 109),Z5261,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,(R (R Z5625 u26 26) u103 103),Z2835,Z2835⟩,⟨Z3759,Z6214,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36778 ok36778)
