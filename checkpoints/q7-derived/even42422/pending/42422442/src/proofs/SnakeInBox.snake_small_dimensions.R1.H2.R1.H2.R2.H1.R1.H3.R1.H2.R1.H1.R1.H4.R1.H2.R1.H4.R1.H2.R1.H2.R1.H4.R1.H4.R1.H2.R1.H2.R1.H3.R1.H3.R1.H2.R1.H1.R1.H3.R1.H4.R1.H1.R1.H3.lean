import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35773 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375425) (lf 8781587005880947834894) (lf 286725)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 1116998268757852224) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1130517868833275972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 3277175) (lf 7231862349700968775702) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 783720896652492844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9298167937122211463254) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919587504) (lf 675621317093015572) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 7674728330355460833316) (lf 118208171532423)) (node (lf 1548443) (lf 918829986595897390) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 8121147481) (lf 6051171644292049518604) (lf 8121147481) (lf 8121147481))) (node (node (lf 127005875364007) (lf 112163272900684) (lf 8560226100085774745656) (lf 127005875364007)) (node (lf 11953940565910645915652) (lf 116553870327860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 9297942726354516951070) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 9298276011418640646208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1130537660177088582) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3211649) (lf 7231952421693516349462) (lf 5301985295)) (node (lf 135802102669491) (lf 1008900880973856812) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 90170356465700) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867123) (lf 1062931984559210518) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153937533927446) (lf 112161125400628) (lf 8781695104366632828964) (lf 153937533927446)) (node (lf 532541) (lf 918829986730311726) (lf 532541) (lf 532541)) (node (lf 778327) (lf 1130512367651176462) (lf 778327) (lf 778327)) (node (lf 136905775456441) (lf 7674512144379207122956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7046897713) (lf 1135019269370642508) (lf 1044943972181147718) (lf 7046897713)) (node (lf 15503909063) (lf 1117015860944044084) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1130534359360454692) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 9003056020057410568204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 792714904183635988) (lf 13221798021)) (node (lf 401453) (lf 9297978755151535980574) (lf 401453) (lf 401453)) (node (lf 12396716473473078771788) (lf 8855446073854818779212) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385))) (node (node (lf 1225023082331226124) (lf 963859941058854942) (lf 8707908120375079010326) (lf 1225023082331226124)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 127553751810152) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863588) (lf 1044926382142717990) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12819095703) (lf 138546787147828) (lf 8560181054193896308774) (lf 12819095703)) (node (lf 4228309023) (lf 9298113871936450363438) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 747682760227078164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088509751603462204) (lf 8781325796003048243212) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 24741897609229) (lf 1080980466318344259) (lf 1108013059601662040) (lf 24741897609229)) (node (lf 1044949476048404616) (lf 8855355989767643299894) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 1071947981182058534) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 7674521152677973508110) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 8560226080294565445652) (lf 11208417415)) (node (lf 3691421747) (lf 1080950779504345118) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1135030259721961550) (lf 16309182611) (lf 16309182611)) (node (lf 62129722499121) (lf 882782501905924108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704687637) (lf 864785690951942188) (lf 7305703376888051138596) (lf 5704687637)) (node (lf 532537) (lf 8265096202707324796972) (lf 532537) (lf 532537)) (node (lf 2056415) (lf 1130493675819008012) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 1062950676256882744) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1400995) (lf 954868685058244672) (lf 936845485422542896) (lf 1400995)) (node (lf 12953559225) (lf 1135007169977434164) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 1024097) (lf 747674509863337996) (lf 1024097) (lf 1024097))) (node (node (lf 130304007577765) (lf 1117015863829921888) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 9150593966940080570422) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 1071953478740197424) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 6789194530728616263694) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1098956382189322254) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 7895981169550786134046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 8855392024062220468288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 1062957274601717828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 94567463469188) (lf 3219847) (lf 8560027923010472411158) (lf 94567463469188)) (node (lf 31339772796967) (lf 783720898397323308) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 9150666047623862812768) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085497268139327664) (lf 828743704423890964) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963857191810515078) (lf 918829992434565166) (lf 891802892078989348) (lf 963857191810515078)) (node (lf 1564827) (lf 1080959575597154350) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1098963530625744908) (lf 15101305037) (lf 15101305037)) (node (lf 8121131113) (lf 7305550241306580729868) (lf 8121131113) (lf 8121131113))) (node (node (lf 1035923583015338118) (lf 963882476215304259) (lf 1044936275599753272) (lf 1035923583015338118)) (node (lf 13758931077) (lf 136347495546932) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 738671708655091732) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 963857187447668766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 1080976068271784012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 1062963871671484496) (lf 7449960527) (lf 7449960527))) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 8560117995003019984918) (lf 783713206178758790)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 96767426232368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329169461) (lf 792723703497883684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 116559171977268) (lf 7674638259462424887334) (lf 1269899)) (node (lf 499757) (lf 8855355985369596788782) (lf 499757) (lf 499757)) (node (lf 778271) (lf 1044920335231418382) (lf 778271) (lf 778271)) (node (lf 136905708437688) (lf 8781316788803793485836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400875) (lf 123151745400899) (lf 9076861042636729712710) (lf 1400875)) (node (lf 14027382981) (lf 1135043453861691444) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 1130500274633703462) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 5534689832924518449166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 9076590799171296296980) (lf 2617368583)) (node (lf 532529) (lf 8855301933377975222302) (lf 532529) (lf 532529)) (node (lf 16175079633) (lf 9298239989218691383372) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946225) (lf 1071986464089030764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422740499) (lf 1080950779504255006) (lf 6494001601647080685604) (lf 3422740499)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 130852286693486) (lf 761931) (lf 761931)) (node (lf 1135043461982748884) (lf 936845488643768368) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8191210140077751713934) (lf 954863182198366262) (lf 1044926379995103270) (lf 8191210140077751713934)) (node (lf 516127) (lf 9298122879135705120814) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 1139548161054572732) (lf 6789140486433576091660) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 59926403915789) (lf 1117009268907638868) (lf 9076897090125446414440) (lf 59926403915789)) (node (lf 5302231115) (lf 963870381587415094) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 882802294390292528) (lf 7449976939) (lf 7449976939)) (node (lf 3375401) (lf 6125057700878335901710) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1006739467) (lf 3195245) (lf 9076734914359372414996) (lf 1006739467)) (node (lf 16308920467) (lf 8265096195010743402526) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 8265105231896812109908) (lf 64327403610181) (lf 64327403610181)) (node (lf 7583965233) (lf 1062926487001071628) (lf 7583965233) (lf 7583965233))) (node (node (lf 116558232961156) (lf 94568939372588) (lf 8781442902787499622436) (lf 116558232961156)) (node (lf 16644513974) (lf 8265105209906579554348) (lf 16644513974) (lf 16644513974)) (node (lf 1728667) (lf 1130500272888872972) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 936856483760046148) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6778429477) (lf 1008911880586788928) (lf 1098975073886994480) (lf 6778429477)) (node (lf 565315) (lf 963875879145439284) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130504671606538262) (lf 7852630117) (lf 7852630117)) (node (lf 991297) (lf 792710506137124876) (lf 991297) (lf 991297))) (node (node (lf 6936768500368374268044) (lf 1135030259721961539) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 9298276005921082507318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 1130511270958104632) (lf 68726792429645) (lf 68726792429645)) (node (lf 3473717) (lf 8781442890692871716878) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 6051207677487115059220) (lf 1204359)) (node (lf 105015240155303) (lf 9297933719155262193694) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 8855401031261475225664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130538759554515012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 3539325) (lf 8560036930209727168534) (lf 918828891447050372)) (node (lf 65424633159703) (lf 8855220876281263800364) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 85221547507724) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 1071938084302340116) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 1008901984982138926) (lf 8560226089090658467876) (lf 7896026205551422750854)) (node (lf 2056371) (lf 7527136368864564609070) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 8781289767206029213708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825524773) (lf 1080976071694614604) (lf 9076861034940148318264) (lf 3825524773)) (node (lf 8412670172895966150788) (lf 1080980466318344244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 828752501791981604) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 8707800028486463782924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 6494001592850987663380) (lf 10000343173)) (node (lf 3288719405) (lf 1134993975837884446) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 8265096220299510841420) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 1130538760359821392) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95668115988614) (lf 819744752982736926) (lf 8560181045397803286550) (lf 95668115988614)) (node (lf 135801968418983) (lf 8855256905078282829868) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 107762542510148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 90169081004068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 156136825651212) (lf 123156241842228) (lf 7231952430489609371686) (lf 156136825651212)) (node (lf 16980123837) (lf 963865983540903982) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 6124994649384040972300) (lf 2072827) (lf 2072827))) (node (node (lf 11611234443) (lf 136347495546947) (lf 1098992666073038928) (lf 11611234443)) (node (lf 14027382921) (lf 8265006136212335362102) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 7674512145478718750734) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 828743701202665492) (lf 4765048839)) (node (lf 132503030849709) (lf 7822338308443889827870) (lf 132503030849709) (lf 132503030849709)) (node (lf 7718215763) (lf 1117009263874179150) (lf 7718215763) (lf 7718215763)) (node (lf 7584211025) (lf 1130538762775740532) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 4362543159) (lf 9298077842039919706156) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154291384394) (lf 135250333204598) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 66528440148023) (lf 1071953477465129008) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033958558) (lf 1008913531129298998) (lf 828759094365454384) (lf 15033958558)) (node (lf 12819292335) (lf 9150666020136072118318) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 137998642118676) (lf 1892547) (lf 1892547)) (node (lf 909407) (lf 738667310608580620) (lf 909407) (lf 909407))) (node (node (lf 90673421238057828838834188) (lf 1080981565829988419) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772246155) (lf 1135007169977630774) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 936845489918836784) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 7305649321597894688782) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11476787339) (lf 3285391) (lf 1107966880113164308) (lf 11476787339)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 8855446078252865290324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 738668413341433870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563219) (lf 1008900880973979692) (lf 7305739405685070168100) (lf 2080563219)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 1044949471886901328) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125355869642914) (lf 1080969474624847936) (lf 7674728341350577111096) (lf 125355869642914)) (node (lf 1614019) (lf 1135012667535654964) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1130517865746268182) (lf 15906709733) (lf 15906709733)) (node (lf 8389599345) (lf 7231952416195958210572) (lf 8389599345) (lf 8389599345))) (node (node (lf 8707709974640019669132) (lf 1117024662070427760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 8265060184905422045248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630956) (lf 138001058037816) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424567) (lf 828740402667782158) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 7674521155976508391444) (lf 1335435)) (node (lf 96218744414351) (lf 7895990176750040891422) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 9150593972437638709312) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 1062958374113345606) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5301723147) (lf 3441023) (lf 7674638250666331865110) (lf 5301723147)) (node (lf 93696104703966975552176150) (lf 918828887084269612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 85222084378644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 792716006916489238) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155861) (lf 1135014320159031342) (lf 9076734923155465437220) (lf 5973155861)) (node (lf 9224227824150015983770) (lf 8265006131814288850990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 1130500273023090702) (lf 6510338127) (lf 6510338127)) (node (lf 8120901689) (lf 6493920523659648335884) (lf 8120901689) (lf 8120901689))) (node (node (lf 7046897703) (lf 1117004865827602499) (lf 1062957271447437380) (lf 7046897703)) (node (lf 12027664488512300269574) (lf 1080981565829988404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1044912086343942156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 9002758786880050085908) (lf 11074117765)) (node (lf 7583703087) (lf 7896026205547059920926) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 8265105227498765598796) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 138004547862616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5436219407) (lf 918821190502998046) (lf 8781587010278994346006) (lf 5436219407)) (node (lf 135802505322647) (lf 7822284272944942678060) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 114359612276816) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028053) (lf 828753600028540966) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1288081172555022350) (lf 131948912074804) (lf 8560118003799113007142) (lf 1288081172555022350)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 698140415546802196) (lf 15101321425) (lf 15101321425)) (node (lf 8389566573) (lf 7674521151578461880332) (lf 8389566573) (lf 8389566573))) (node (node (lf 15771984011) (lf 1008922875703066708) (lf 9076861048134287851600) (lf 15771984011)) (node (lf 15637979273) (lf 918834384776822838) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 1044926383417786406) (lf 16175145191) (lf 16175145191)) (node (lf 3473695) (lf 6051207674188580175886) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 9002839851673342902292) (lf 13355786375)) (node (lf 131953275027628) (lf 9298077834343338311710) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309199059) (lf 1117010363385823310) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 738667313829806092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 94568939159596) (lf 9002758795676143108132) (lf 1220629)) (node (lf 4362543157) (lf 1080958476085739564) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 698139315498287116) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 891813890416492600) (lf 7986667575) (lf 7986667575))) (node (node (lf 352291) (lf 918839888039215168) (lf 882802289893998640) (lf 352291)) (node (lf 4362543153) (lf 918834384642424884) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1130533258775068692) (lf 1925283) (lf 1925283)) (node (lf 7986864191) (lf 9002749775282748817420) (lf 7986864191) (lf 7986864191))) (node (node (lf 130304007577771) (lf 1135024762163740739) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 8855401025763917086774) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1044931880975925296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 8781388847497343172622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155085) (lf 3277173) (lf 9076870022348193775636) (lf 1155085)) (node (lf 64325255864341) (lf 9298167906335885885470) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 9298239993616737894484) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 936826796946096142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447049751) (lf 1116987276527599660) (lf 8707691955289546227748) (lf 47832447049751)) (node (lf 1414164371881738282) (lf 9298239971626505338924) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794717) (lf 85221547114508) (lf 794717) (lf 794717)) (node (lf 8121147509) (lf 130851011412056) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368103) (lf 1116998268757762112) (lf 891813887195267128) (lf 1368103)) (node (lf 1613893) (lf 1008918473160097844) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413)) (node (lf 8121098337) (lf 8707691942095406694412) (lf 8121098337) (lf 8121098337))) (node (node (lf 26941189316623) (lf 1135043458626453624) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 954868679756595264) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1130534360702631992) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473723) (lf 7674737325460087685134) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 9076734911060837531662) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 7527046288075924013086) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 1135012667535769664) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 138001863344196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 3309943) (lf 7305649325995941199894) (lf 5167751181)) (node (lf 93091568025196665124454420) (lf 6715398563727063498796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 9150666042126304673878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 738671711876317204) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782210711) (lf 95668450787374) (lf 882795692824231972) (lf 118209782210711)) (node (lf 2056381) (lf 95662746533934) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 1130533258238197772) (lf 761933) (lf 761933)) (node (lf 66528440295513) (lf 6124958620587021942796) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 127005338427527) (lf 954875276826345507) (lf 8707800052675719594040) (lf 127005338427527)) (node (lf 97926681115943859833552900) (lf 117653516173364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1098963531296833558) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 7674737324360576057356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3391821) (lf 7231862348601457147924) (lf 1089541)) (node (lf 7010555477762724118670) (lf 819741997224329246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 954875276826361932) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 1130538759688732742) (lf 7584211023) (lf 7584211023))) (node (node (lf 43433863667727) (lf 3244417) (lf 7305739397988488773654) (lf 43433863667727)) (node (lf 105015777091751) (lf 1080958476085526572) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 137999716253732) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867093) (lf 1071939183813967894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153937533927444) (lf 112163272884276) (lf 9076861023945032040484) (lf 153937533927444)) (node (lf 4094074925) (lf 7822338317239982850094) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130517865209397262) (lf 6376054815) (lf 6376054815)) (node (lf 136905641238713) (lf 666609716570521612) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1333096279248781348) (lf 116553870327875) (lf 1071965570348023878) (lf 1333096279248781348)) (node (lf 14430036103) (lf 1135030259721961524) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 1130537657895387172) (lf 16577847527) (lf 16577847527)) (node (lf 3473689) (lf 9076842996352382992396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 8560081965106489327636) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 864777995108745246) (lf 7583703085) (lf 7583703085)) (node (lf 15101206733) (lf 9150593979034708475980) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149538950479886) (lf 1008895937332641822) (lf 9076843001849941131286) (lf 149538950479886)) (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498068) (lf 138004279656552) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1135043461982863572) (lf 1098969577671262246) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12819095695) (lf 864791194952532022) (lf 936839987864404006) (lf 12819095695)) (node (lf 516151) (lf 8265105211006091182126) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 792718756500865044) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 9076473701182937939980) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26941055082509) (lf 1080980471888609364) (lf 1108015258624950360) (lf 26941055082509)) (node (lf 127556637982856) (lf 9150503894947532996662) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 1130534359494672422) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 675618015336906766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 8707800032884510294036) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 1116979577060179998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 1117024657037197390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 936825697434468364) (lf 7584161873) (lf 7584161873))) (node (node (lf 10000416900) (lf 918828892922937388) (lf 7674638258362913259556) (lf 10000416900)) (node (lf 991289) (lf 8855392013067104190508) (lf 991289) (lf 991289)) (node (lf 1826971) (lf 747682759690207244) (lf 1826971) (lf 1826971)) (node (lf 136905775440055) (lf 1071957875511640120) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1466531) (lf 954868679756505152) (lf 8560226095687728234544) (lf 1466531)) (node (lf 12953559217) (lf 918839882200645684) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 792718756635082774) (lf 7315726437) (lf 7315726437)) (node (lf 1024065) (lf 6789194529629104635916) (lf 1024065) (lf 1024065))) (node (node (lf 103915728511117) (lf 1117015860944044099) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625468997) (lf 9298167919530025418806) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 1130534360165761072) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 7305703364793423233038) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1107963581578280974) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 8264916051025648255006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 9150539929242110165056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1130533261996294212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112159649513604) (lf 3416479) (lf 8707601875600417259542) (lf 112159649513604)) (node (lf 31339772698647) (lf 7822203208151649861676) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 9298240000213807661152) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 936830095480979476) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 918841538044854318) (lf 8560181053094384680996) (lf 963870386419851410)) (node (lf 2056383) (lf 1135002771930906670) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1107970729880502284) (lf 16980386013) (lf 16980386013)) (node (lf 8121131097) (lf 7674485122781442850828) (lf 8121131097) (lf 8121131097))) (node (node (lf 1035927981061849222) (lf 1008918477656555596) (lf 1107986671322464312) (lf 1035927981061849222)) (node (lf 15369674949) (lf 138546787237940) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 1130494776941264932) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 9076689873965052117004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 8560027921910960783380) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 1008893184392462366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1117004865827618892) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 1130533262801600592) (lf 7449927759) (lf 7449927759))) (node (node (lf 86871016292486) (lf 783715955963707422) (lf 8781478923887937257494) (lf 86871016292486)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 138000521560112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582389332) (lf 828752500516913188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 156134677839884) (lf 116553870237748) (lf 792724799788285990) (lf 156134677839884)) (node (lf 8389107757) (lf 9150503890549486485550) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130531059349127182) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933496) (lf 9002677717688710758412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154485291) (lf 123158389325902) (lf 1044949469739286608) (lf 3154485291)) (node (lf 15637995717) (lf 7527136373262611120182) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 828753601303609382) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 6051198666989325418510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 7231952420594004721684) (lf 4764852231)) (node (lf 925745) (lf 9150449838557864919070) (lf 925745) (lf 925745)) (node (lf 131956429430988) (lf 9298276018015710412876) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211049) (lf 1130534364192292972) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 138004682309742) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 96766150770736) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 963870386754863158) (lf 8781695105466144456742) (lf 15101075615)) (node (lf 12953575607) (lf 8855446057362144362542) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130512368053829652) (lf 1876131) (lf 1876131)) (node (lf 1139548160517701820) (lf 7231862344203410636812) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 90671650296583557193433100) (lf 1135023665269669972) (lf 9076870070726705397868) (lf 90671650296583557193433100)) (node (lf 99740291179273090748661770) (lf 1008906378532208694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 1130511270421233712) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 6493992582353198022670) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033287691) (lf 3244397) (lf 1044916484390453268) (lf 5033287691)) (node (lf 1089971177395601554) (lf 8855392005370522796062) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 1071933686255829004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116558232961156) (lf 107213927071788) (lf 9002803831672416895012) (lf 116558232961156)) (node (lf 136352328261814) (lf 8855401020266358947884) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056395) (lf 828747552983023628) (lf 2056395) (lf 2056395)) (node (lf 1117028513516142806) (lf 1062957273326649412) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 88255274414894044026257412) (lf 1008911876090257472) (lf 1107982273275953200) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1008911876090232884) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 882790749182656534) (lf 7315693637) (lf 7315693637)) (node (lf 925793) (lf 8560081960708442816524) (lf 925793) (lf 925793))) (node (node (lf 8707709976289488486564) (lf 1135030264486920288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 918839882334961728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930162339885) (lf 1130512370469748792) (lf 59930162339885) (lf 59930162339885)) (node (lf 3506485) (lf 9002803819577788989454) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 6124994653782087483412) (lf 1335431)) (node (lf 97318524477583) (lf 7527055295275178770462) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9150548936441364922432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1130517868967493702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112161729912964) (lf 3359103) (lf 9076545764274534137878) (lf 112161729912964)) (node (lf 93694038668630720082395158) (lf 9150368781461153497132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 137998105640972) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1098959682066612244) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 1008913530592428078) (lf 8707800041680603316260) (lf 3825393685)) (node (lf 1400987) (lf 864786791201767470) (lf 1400987) (lf 1400987)) (node (lf 1135030266232471756) (lf 747682759824424974) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66528305946681) (lf 5534689831825006821388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7046750245) (lf 1080976068271767619) (lf 9003083065844430651448) (lf 7046750245)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1130504672546062372) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 8781587004781436207116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 6789149498030877360148) (lf 11074084997)) (node (lf 3288719405) (lf 7527091324072197799966) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 8855392030659290234956) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 127553751547992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 864780749256523806) (lf 936831191771381782) (lf 783713206178758790)) (node (lf 135801968418967) (lf 9297978762848117375020) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 138001863737412) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320661) (lf 1044925282631090212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072875734794252) (lf 123151745310772) (lf 7305739406784581795878) (lf 1279072875734794252)) (node (lf 16980091053) (lf 1008901980485697582) (lf 16980091053) (lf 16980091053)) (node (lf 6510338137) (lf 1130534357884059662) (lf 6510338137) (lf 6510338137)) (node (lf 2056435) (lf 6493929530858903093260) (lf 2056435) (lf 2056435))) (node (node (lf 15772000427) (lf 136352529055822) (lf 1107999865461997648) (lf 15772000427)) (node (lf 15637995657) (lf 8855301946572114755638) (lf 15637995657) (lf 15637995657)) (node (lf 8121098345) (lf 1130517866820010022) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 666610816082149390) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 8560117993903508357140) (lf 9597689991)) (node (lf 132504104607919) (lf 7896125284738862252062) (lf 132504104607919) (lf 132504104607919)) (node (lf 7718232147) (lf 1135023662652096590) (lf 7718232147) (lf 7718232147)) (node (lf 7584210993) (lf 639588122027474956) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 747687704002871332) (lf 14161207443)) (node (lf 466999) (lf 954857684640317484) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 138005219180662) (lf 1827037) (lf 1827037)) (node (lf 7986896983) (lf 1098975075229401136) (lf 7986896983) (lf 7986896983))) (node (node (lf 1835200) (lf 1080963977066709046) (lf 8560118009296671146032) (lf 1835200)) (node (lf 12819292319) (lf 9298239972726016966702) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 1044920335634071572) (lf 1892515) (lf 1892515)) (node (lf 909375) (lf 8560027917512914272268) (lf 909375) (lf 909375))) (node (node (lf 90673421238059478307602444) (lf 1117010366271782998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 8265096208204882935862) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130517867491098672) (lf 16040943819) (lf 16040943819)) (node (lf 3440941) (lf 7674584203072756809742) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13624270987) (lf 3309935) (lf 8707908119275567382548) (lf 13624270987)) (node (lf 64324987412517) (lf 9150548917749667250206) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 9150593983432754987092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 747675612596191246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 7674674287159932289060) (lf 3691241495)) (node (lf 516147) (lf 9150593961442522431532) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1130512367516958732) (lf 6510321749) (lf 6510321749)) (node (lf 1117028512710705334) (lf 1062963870396416080) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1026915284114751620) (lf 1080969471201927232) (lf 8707746009480191049784) (lf 1026915284114751620)) (node (lf 1630403) (lf 112155421147188) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 85222218203158) (lf 16443580645) (lf 16443580645)) (node (lf 8389599329) (lf 7674674273965792755724) (lf 8389599329) (lf 8389599329))) (node (node (lf 8707709976289488437388) (lf 1135039058432458864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8855355995265201438784) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1044936279022436408) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 8781478919489890746382) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3293511) (lf 675621313871790100) (lf 1597579)) (node (lf 131403384971431) (lf 8264925058224903012382) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368015970476) (lf 1130533262130511942) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5301723143) (lf 3473791) (lf 792716003695263766) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 94563234906156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 137998642511892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 828744803935518742) (lf 16309182643) (lf 16309182643))) (node (node (lf 153935386165268) (lf 100066497314868) (lf 1044925280483475492) (lf 153935386165268)) (node (lf 1548349) (lf 8855301942174068244526) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1130504671069667342) (lf 794719) (lf 794719)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825606693) (lf 1117004870861127756) (lf 9076861041537218084932) (lf 3825606693)) (node (lf 12027736546106338197510) (lf 1117010363385823284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1062926485121859596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 6789194534027151147028) (lf 13221601413)) (node (lf 4362477615) (lf 8264961087021922041886) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 8855401037858544992332) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268718) (lf 138004682096728) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5436219405) (lf 86866653634590) (lf 9076734915458884042774) (lf 5436219405)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 138002669043792) (lf 8120901719) (lf 8120901719)) (node (lf 136905641205973) (lf 882796795557085222) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1288081174635470870) (lf 131954482479156) (lf 8707691956389057855526) (lf 1288081174635470870)) (node (lf 4362592287) (lf 7896161322331974303790) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1130485979774369812) (lf 15101305041) (lf 15101305041)) (node (lf 8389566525) (lf 675616915825278988) (lf 8389566525) (lf 8389566525))) (node (node (lf 8633859947400709554314) (lf 1008922871206674499) (lf 9076870055333542608976) (lf 8633859947400709554314)) (node (lf 15638077577) (lf 7822338321638029361206) (lf 15638077577) (lf 15638077577)) (node (lf 16712016103) (lf 1130531060959739942) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 6493929531958414721038) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 7674728321559367811092) (lf 10134610055)) (node (lf 131954281685166) (lf 954849988058923038) (lf 131954281685166) (lf 131954281685166)) (node (lf 14295916691) (lf 1135024762163740750) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 747674513084563468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 434197) (lf 107213926858796) (lf 9076545771971115532324) (lf 434197)) (node (lf 466997) (lf 1116987273641574444) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 1130484879725854732) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 936849886690279480) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 417827) (lf 918839882200670272) (lf 7674737344151785357360) (lf 417827)) (node (lf 11806208975238779568176) (lf 100060793061428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130537656821645332) (lf 1990851) (lf 1990851)) (node (lf 1720439936224313406) (lf 6494001588452941152268) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 95119232770189) (lf 1080987066810892384) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130531061630828592) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 9002749776382260445198) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3309941) (lf 6125057705276382412822) (lf 106501)) (node (lf 64324987297813) (lf 9150666011339979096094) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 9298276022413756923988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057660081) (lf 78074453098510) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 1116987273641484332) (lf 8781478931584518651940) (lf 100615985488019)) (node (lf 1564861) (lf 9298276000423524368428) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 137998105247756) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393833) (lf 1108015259832991852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691372583) (lf 1135012670153392192) (lf 8560181064089500958776) (lf 3691372583)) (node (lf 11953940565911115702338) (lf 1080976068271767604) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676933) (lf 1062934734277804054) (lf 15906676933) (lf 15906676933)) (node (lf 14167657960940944228416) (lf 8781478918390379118604) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 61026184060967) (lf 6420241643651337650206) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 963875879145553984) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1130537659237564472) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506491) (lf 891790797451083790) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1044913185855569934) (lf 1106053)) (node (lf 61026049777679) (lf 774706002561171486) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 7896161332227578953792) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1044942876092203076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 3449251) (lf 7674584207470803320854) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 7084333445201925619756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653250196) (lf 9298239994716249522262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919390896) (lf 747678911131074580) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 8560172045895129923620) (lf 118209782145159)) (node (lf 1564851) (lf 954858784151732270) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 1071941932861472780) (lf 1024093) (lf 1024093)) (node (lf 66528440295481) (lf 6493893502061884063756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 819750800901554310) (lf 954875282128011340) (lf 9002947957855609290808) (lf 819750800901554310)) (node (lf 14295867589) (lf 123151745400884) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041038983332) (lf 1130537656955863062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 891789697939456012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 7305649324896429572116) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 86866653511710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 963882476215320652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 138002668650576) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 7674674279463350894614) (lf 96217938911371)) (node (lf 105015777091735) (lf 1116987273641361452) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 91269868093478) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 1107967980832997398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302683) (lf 10939383860) (lf 9076897052742051069988) (lf 1302683)) (node (lf 499765) (lf 7896125293534955274286) (lf 499765) (lf 499765)) (node (lf 778319) (lf 85221681332238) (lf 778319) (lf 778319)) (node (lf 136905708437736) (lf 8559955859918876213260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1333122668064800806) (lf 117658683621454) (lf 1107994367903858758) (lf 1333122668064800806)) (node (lf 15503777927) (lf 1117024657037197364) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1130538757407031332) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 8781713105571002810380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8781442893991406600212) (lf 1105927)) (node (lf 4362477613) (lf 7822284265248361283614) (lf 4362477613) (lf 4362477613)) (node (lf 16174948557) (lf 9298167931624653324364) (lf 16174948557) (lf 16174948557)) (node (lf 7584211053) (lf 1130534363923857512) (lf 7584211053) (lf 7584211053))) (node (node (lf 149538950479884) (lf 1008913529518686238) (lf 9076861016248450646038) (lf 149538950479884)) (node (lf 9076653869361651826838) (lf 918828887218683948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 129752775065708) (lf 778333) (lf 778333)) (node (lf 1117027414004498644) (lf 828759097586679856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14966579343) (lf 918834390481076278) (lf 8560226090190170095654) (lf 14966579343)) (node (lf 4228243487) (lf 8855401021365870575662) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 828747553519894548) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 6125057699778824273932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 59926672416805) (lf 1117009266760155220) (lf 1108019656671527000) (lf 59926672416805)) (node (lf 127557309087880) (lf 9298077847537477845046) (lf 127557309087880) (lf 127557309087880)) (node (lf 1117024664621465828) (lf 1130538757541249062) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 8781325797102559870990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8781587009179482718228) (lf 13356032135)) (node (lf 12282388627) (lf 1134993975838097438) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1135039055815114830) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 76974941470732) (lf 7584161841) (lf 7584161841))) (node (node (lf 116558232961156) (lf 918828887084392492) (lf 792723700276658212) (lf 116558232961156)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 1130494775330652172) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 1098979473275912248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 963875884313002048) (lf 8781587024572645507120) (lf 1351717)) (node (lf 12953526449) (lf 105558351282228) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 1130500273559961622) (lf 7852597349) (lf 7852597349)) (node (lf 991345) (lf 7305703363693911605260) (lf 991345) (lf 991345))) (node (node (lf 130304007577741) (lf 1117015865977405536) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 9150666024534118629430) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1107982275759226928) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 792711605648752654) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8781695092272004923406) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 8855211861385427648542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 9298113881832055013440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1130534361507938372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 3441021) (lf 9076536757075279380502) (lf 918828891447050372)) (node (lf 30239992635415) (lf 7895990184446622285868) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298276029010826690656) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679251) (lf 81372987981844) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870385950048390) (lf 954858789453594670) (lf 9076689887159191650340) (lf 963870385950048390)) (node (lf 1466539) (lf 7822239238048180518958) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 698139315632504846) (lf 14832804045) (lf 14832804045)) (node (lf 8121131065) (lf 639588118806249484) (lf 8121131065) (lf 8121131065))) (node (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8707908139066776682552) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 963886874261880884) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 792723704772952100) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 936825694213242892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 8707601874500905631764) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1080950779504132126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1135019264605536332) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 1130534362313244752) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667109314694) (lf 89620801290270) (lf 9076626829067826954262) (lf 95667109314694)) (node (lf 135802102669463) (lf 7896026213243641315372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 101165472743480) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187077582389300) (lf 882795696045457444) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 156136825323532) (lf 117658683621428) (lf 8560081975002093977638) (lf 156136825323532)) (node (lf 1024061) (lf 9298077843139431333934) (lf 1024061) (lf 1024061)) (node (lf 15101321375) (lf 1062934733740933134) (lf 15101321375) (lf 15101321375)) (node (lf 136905708339384) (lf 9076464693983683182604) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7181033515) (lf 131948912164931) (lf 1062963868517204048) (lf 7181033515)) (node (lf 13356277897) (lf 864791189248278582) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1130504672680280102) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 6493920524759159963662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 7305739396888977145876) (lf 2617434119)) (node (lf 7583834161) (lf 9298023791147809767454) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 963886874261880910) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1130537662727225452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1116982328389730334) (lf 7231871364596804927524) (lf 12013707411)) (node (lf 3825655861) (lf 8855355984270085161004) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 134150821576820) (lf 778315) (lf 778315)) (node (lf 8121147479) (lf 1044931879700856880) (lf 8121147479) (lf 8121147479))) (node (node (lf 1573022) (lf 963877534855512118) (lf 9076861025044543668262) (lf 1573022)) (node (lf 12953575599) (lf 9150593962542034059310) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130517865612050452) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 7305649320498383061004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90673421184014633310388236) (lf 1135023662652096579) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 1080963973643878454) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 891809493645049904) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 6789140487533087719438) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 1071938082557329428) (lf 9597722763)) (node (lf 31339638579237) (lf 9150539910550412492830) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 9150548947436481200212) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107217) (lf 666610819303374862) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14228299908) (lf 954857689941966892) (lf 9076590807967389319204) (lf 14228299908)) (node (lf 16644571321) (lf 9150548925446248644652) (lf 16644571321) (lf 16644571321)) (node (lf 1663131) (lf 1130504670935449612) (lf 1663131) (lf 1663131)) (node (lf 1117028513516142774) (lf 936857583271673926) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 8781695110963702595632) (lf 125905692565637)) (node (lf 614467) (lf 1080969471201902644) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130511268676403222) (lf 7852564549) (lf 7852564549)) (node (lf 925761) (lf 8707655913298387664908) (lf 925761) (lf 925761))) (node (node (lf 8707655931444491223180) (lf 1117024659922944112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359031) (lf 9076590795872761413646) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 6493929535256949604372) (lf 1597575)) (node (lf 131403519221927) (lf 783713201815928862) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139599) (lf 9298122889031309770816) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167116) (lf 138001997561926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3383707) (lf 6789194535126662774806) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9297942734051098345516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 85221681725454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1107966881321369620) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 1116988376039227438) (lf 8781587017975575740452) (lf 5972877333)) (node (lf 2056363) (lf 7822284274044454305838) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130494775464869902) (lf 1826911) (lf 1826911)) (node (lf 8121032793) (lf 6051198665889813790732) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825606695) (lf 1080976073842098252) (lf 9076870042139403075640) (lf 3825606695)) (node (lf 56630687948871) (lf 1135023662652096564) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 9002947933666353479692) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 747678907909849108) (lf 13221568645)) (node (lf 62125695688749) (lf 819741998834958366) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510223439) (lf 9150539935839179931724) (lf 6510223439) (lf 6510223439)) (node (lf 131957436268774) (lf 138004279394392) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288457229) (lf 864777994370547742) (lf 8560226081394077073430) (lf 3288457229)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 108862054137926) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576213) (lf 1098968478159634468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 123158389325876) (lf 7674674288259443916838) (lf 1302559)) (node (lf 1564735) (lf 1080959575597367342) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1130537656418992142) (lf 6510288977) (lf 6510288977)) (node (lf 2056427) (lf 6789077436038792790028) (lf 2056427) (lf 2056427))) (node (node (lf 11745452171) (lf 138546787237955) (lf 9003056057440805912656) (lf 11745452171)) (node (lf 15638077637) (lf 9150449851752004452406) (lf 15638077637) (lf 15638077637)) (node (lf 13282196226605860044900) (lf 91269867700262) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 8781316789903305113614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 8707691946493453205524) (lf 10134560903)) (node (lf 132504104607917) (lf 8855355976573503766558) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 1008923970718318670) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 666609719791747084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161436819) (lf 783720904101576748) (lf 8560036937906308562980) (lf 14161436819)) (node (lf 8120639543) (lf 963864884029276204) (lf 8120639543) (lf 8120639543)) (node (lf 1810643) (lf 698136016963354636) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 1107982274484158512) (lf 7986896951) (lf 7986896951))) (node (node (lf 303139) (lf 1116992774085738550) (lf 8707691961886615994416) (lf 303139)) (node (lf 12819226783) (lf 9298276001523035996206) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1130531059751780372) (lf 1990891) (lf 1990891)) (node (lf 778303) (lf 8707601870102859120652) (lf 778303) (lf 778303))) (node (node (lf 97318390292645) (lf 1135024762163740707) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8855392018564662329398) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 96767425839152) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 738668410120208398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624500363) (lf 3482023) (lf 8781695095570539806740) (lf 13624500363)) (node (lf 31339638464533) (lf 9298122870339612098590) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 9298167936022699835476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 792711608869978126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838725143) (lf 1080958479508570156) (lf 828752497295687716) (lf 5838725143)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 936833944040112140) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 1071971069651173456) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125355399856260) (lf 1080971125838446656) (lf 9076680890955053170744) (lf 125355399856260)) (node (lf 1663171) (lf 954875276826345524) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 137998776336406) (lf 15638241477) (lf 15638241477)) (node (lf 8389533793) (lf 828739303156154380) (lf 8389533793) (lf 8389533793))) (node (node (lf 1433647) (lf 1135039060579942512) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 9150503900445091135552) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 1062950677531951160) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 9002839848374808018958) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 6125057704176870785044) (lf 1335443)) (node (lf 131403384971407) (lf 8855220868584682405918) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 9150666030031676768320) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1071965573368102982) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154370575) (lf 3506559) (lf 8560081966206000955414) (lf 3154370575)) (node (lf 101717107957927) (lf 954857684640104492) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 85222218596374) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 936831194992607254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533648916) (lf 105564055535668) (lf 1062939679261392932) (lf 153937533648916)) (node (lf 4362575925) (lf 9150449847353957941294) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 882790748645785614) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554793) (lf 7231790286609372577804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046832165) (lf 1135019267223158860) (lf 936857580050448454) (lf 7046832165)) (node (lf 12027736550504384708614) (lf 1135024762163740724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 1071933684510818316) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7305703368091958116372) (lf 11074183301)) (node (lf 7583703087) (lf 8855256897381701435422) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 9150548943038434689100) (lf 7583965261) (lf 7583965261)) (node (lf 131957436235950) (lf 138005084799064) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 149536802717708) (lf 954852741804097566) (lf 1044917583902081046) (lf 149536802717708)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 10402988120) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 936839991085629478) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635470862) (lf 136350381572148) (lf 8781478932684030279718) (lf 1288081174635470862)) (node (lf 532543) (lf 8855392014166615818286) (lf 532543) (lf 532543)) (node (lf 123709958095056) (lf 738675560972320788) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389501021) (lf 8559964867118130970636) (lf 8389501021) (lf 8389501021))) (node (node (lf 1417261) (lf 1008922877850550356) (lf 1062977062656868440) (lf 1417261)) (node (lf 127557309087940) (lf 7896125297933001785398) (lf 127557309087940) (lf 127557309087940)) (node (lf 136905372803301) (lf 1062940781927301158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 6789077437138304417806) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 7674737328758622568468) (lf 11208351879)) (node (lf 131954281685164) (lf 963857187447881758) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309215443) (lf 1080987063388209230) (lf 16309215443) (lf 16309215443)) (node (lf 7584194641) (lf 792710509358350348) (lf 7584194641) (lf 7584194641))) (node (node (lf 696341) (lf 819749701120606252) (lf 6789194542823244169252) (lf 696341)) (node (lf 8120639541) (lf 1135001672419491884) (lf 8120639541) (lf 8120639541)) (node (lf 1827027) (lf 698140415009931276) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 101164197281848) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351843) (lf 105564055650368) (lf 891809489148756016) (lf 1351843)) (node (lf 12953575609) (lf 954863182198259764) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819)) (node (lf 1024121) (lf 6789149493632830849036) (lf 1024121) (lf 1024121))) (node (node (lf 130303739125901) (lf 1080987063388209219) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 9298122883533751631926) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 1062946279485440048) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506479) (lf 9076536752677232869390) (lf 3506479) (lf 3506479)))) (node (node (node (lf 368653) (lf 3162487) (lf 6493992586751244533782) (lf 368653)) (node (lf 93089501971846011145191444) (lf 9298239963929923944478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 8855446079352376918102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506789224625) (lf 1044913188003184654) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171532435) (lf 1116999921515298860) (lf 9002839860469435924516) (lf 118208171532435)) (node (lf 1548467) (lf 819750793317351470) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393817) (lf 5460875833932270125068) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 9076689898154307928120) (lf 88859811120685952352403462)) (node (lf 11953868503918561476612) (lf 1117004865827602484) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676901) (lf 1130533258909286422) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 9076626823570268815372) (lf 3187075) (lf 3187075))) (node (node (lf 61026184060943) (lf 774706000816341022) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 1008911876090347584) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1130512371275055172) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522875) (lf 9076689875064563744782) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1138821) (lf 3178821) (lf 1071934784022446094) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 7822194193255813709854) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 8265096213702441074752) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1130531062973005892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 3187075) (lf 738672808166719510) (lf 112711552835717)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9298276023513268551766) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 792714907404861460) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 819742003734659206) (lf 864786796906020910) (lf 7674737337554715590692) (lf 819742003734659206)) (node (lf 1564843) (lf 1008901980485484590) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 66528440164409) (lf 6789041407241773760524) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1035927981531652258) (lf 954875276826345539) (lf 9076734934150581715000) (lf 1035927981531652258)) (node (lf 15369609413) (lf 131948912164916) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8560181039900245147660) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 7674584206371291693076) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 954849988058710046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 1008918473160114252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1130531063778312272) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 774706001822973982) (lf 828744800714293270) (lf 96217938911367)) (node (lf 135802505339063) (lf 1135001672419278892) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 137999850471462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305913909) (lf 747687707224096804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 5235040308) (lf 6789194543922755797030) (lf 1269907)) (node (lf 8389107765) (lf 8265060175009817395246) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 137998239465486) (lf 6375989279) (lf 6375989279)) (node (lf 1121531563521933496) (lf 8707529812508821061644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1333122668064800804) (lf 117653516173379) (lf 9076843028238220197958) (lf 1333122668064800804)) (node (lf 1035945575395639430) (lf 1135039055815114804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 792724804284579878) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 9076861010750892507148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 9002803822876323872788) (lf 1543626759)) (node (lf 7583703085) (lf 8265006123018195828766) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 9150666036628746534988) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 1130537662458789992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 1080953531370700830) (lf 9076870023447705403414) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 138004548092012) (lf 761939) (lf 761939)) (node (lf 1135041812513980628) (lf 891809492369981488) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966841503) (lf 954863187500105782) (lf 8707800042780114944038) (lf 14966841503)) (node (lf 516143) (lf 9150548926545760272430) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 6493992581253686394892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 59926672416781) (lf 1117009263874179139) (lf 9076861061328427384936) (lf 59926672416781)) (node (lf 127557309071496) (lf 954863182198456374) (lf 127557309071496) (lf 127557309071496)) (node (lf 1925227) (lf 828759098861748272) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 9076473702282449567758) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9195012228) (lf 3309929) (lf 9002947938064399990804) (lf 9195012228)) (node (lf 16308953267) (lf 7896161313535881281566) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 1135043453861691470) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129454063665) (lf 1044912088491556876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14228299922) (lf 918841537910636588) (lf 8560081973902582349860) (lf 14228299922)) (node (lf 12886417590) (lf 9298113870836938735660) (lf 12886417590) (lf 12886417590)) (node (lf 2056403) (lf 792718755963994124) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 1107986672530669624) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3557138469) (lf 963875879145463872) (lf 1044931877553242160) (lf 3557138469)) (node (lf 869299194305118384) (lf 954868679756480564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 828747553654112278) (lf 7047258181) (lf 7047258181)) (node (lf 991329) (lf 7674638245168773726220) (lf 991329) (lf 991329))) (node (node (lf 130303739076749) (lf 1135030262339436640) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 9298239977124063477814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1130538758212337712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424565) (lf 8560081961807954444302) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 9076861011850404134926) (lf 1138823)) (node (lf 97318524510375) (lf 9150359766565317345310) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 8265105220901695832128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112161729912970) (lf 3506557) (lf 6789149499130388987926) (lf 112161729912970)) (node (lf 65424633258023) (lf 8264925065921484406828) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 9298276037806919712880) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679219) (lf 1062930885047582740) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870386419851398) (lf 954870335063883822) (lf 936838888352776228) (lf 963870386419851398)) (node (lf 1466523) (lf 8264961095818015064110) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 698140415144149006) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077785) (lf 8559928838321111941132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3288653861) (lf 1008918479804039244) (lf 8781695115361749106744) (lf 3288653861)) (node (lf 125908377247941) (lf 1008922871206674484) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1130500274499485732) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8560226075896518934540) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9002749779680795328532) (lf 9463472261)) (node (lf 1450033) (lf 1116979577059967006) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 7896161338824648720460) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 1130537660848177232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95668115988618) (lf 86865915314206) (lf 7674737329858134196246) (lf 95668115988618)) (node (lf 100617327796375) (lf 8264961094718503436332) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 138001058431032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434528969722038816768052) (lf 936838891574001700) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156136825651220) (lf 117653516083252) (lf 9002803832771928522790) (lf 156136825651220)) (node (lf 12953559213) (lf 954858784151945262) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1130533258372415502) (lf 14967038111) (lf 14967038111)) (node (lf 136905574121656) (lf 6051207673089068548108) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 11745468587) (lf 131954482479182) (lf 1071971067906162768) (lf 11745468587)) (node (lf 15638077639) (lf 7896071254737473241142) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266164902) (lf 1130511269750145062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 6789068429939049660430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 7674674278363839266836) (lf 4764917767)) (node (lf 106114751783085) (lf 918821190637289502) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1080980466318344270) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 1130538762373087342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1116979577060089886) (lf 7305658340891777351716) (lf 14161191059)) (node (lf 66524279136309) (lf 9150503889449974857772) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 138005084962932) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 1062946278210371632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1835166) (lf 1008906383028650038) (lf 9076897053841562697766) (lf 1835166)) (node (lf 12953575583) (lf 9298167915131978907694) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 85222083985428) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 7674584201973245181964) (lf 974959) (lf 974959))) (node (node (lf 90673421238059478307651596) (lf 1135023667417153620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1116992771199713334) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1130512369932877872) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 7231862345302922264590) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11476770955) (lf 3244399) (lf 1098959680724205588) (lf 11476770955)) (node (lf 31339638579221) (lf 9298113863140357341214) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 675618018558132238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 7231952429390097743908) (lf 1237015)) (node (lf 516157) (lf 9298122878036193493036) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 882790748511567884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1117028513516011702) (lf 114358336815184) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 94569074278532) (lf 1080969471201902627) (lf 9076861030542101807152) (lf 94569074278532)) (node (lf 680003) (lf 1116998268757737524) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549)) (node (lf 794689) (lf 9002803818478277361676) (lf 794689) (lf 794689))) (node (node (lf 8707709976289488486540) (lf 1117024657037197379) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 7896125303430559924288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630988) (lf 101165472350264) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408183) (lf 7674674275065304383502) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 6789077440436839301140) (lf 1204363)) (node (lf 131403519221903) (lf 7822203200455068467230) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806791) (lf 8855446067257749012544) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167084) (lf 1130531063107223622) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154239499) (lf 3408255) (lf 7305703369191469744150) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 864785690750517292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 137998239858702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 738672811387944982) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155863) (lf 1135002774548742190) (lf 9002947946860493013028) (lf 5973155863)) (node (lf 2056347) (lf 7896071250339426730030) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 792718756098211854) (lf 6510338135) (lf 6510338135)) (node (lf 8121032761) (lf 6124985642184786214924) (lf 8121032761) (lf 8121032761))) (node (node (lf 7046832167) (lf 1117004868713644108) (lf 936856480538820676) (lf 7046832167)) (node (lf 12027736550504854511682) (lf 1008923970718318644) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798631) (lf 90170356072484) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 9076734909961325903884) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 8560036929110215540756) (lf 10000375941)) (node (lf 401455) (lf 7822239229252087496734) (lf 401455) (lf 401455)) (node (lf 7583965263) (lf 9298113888429124780108) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796782) (lf 129752774836312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435940877) (lf 918823944785068062) (lf 8707800033984021921814) (lf 5435940877)) (node (lf 135802505322663) (lf 864785691690139692) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 138001997955142) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028069) (lf 792724803009511462) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288063580368977934) (lf 131952334995508) (lf 828753596807315494) (lf 1288063580368977934)) (node (lf 4362592311) (lf 1116988373153202222) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 1130538755930636302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 7305586270103599759372) (lf 2072701) (lf 2072701))) (node (node (lf 15772016811) (lf 138551552344142) (lf 9076843033735778336848) (lf 15772016811)) (node (lf 14027366537) (lf 9298023804341949300790) (lf 14027366537) (lf 14027366537)) (node (lf 136905372803303) (lf 137999850078246) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 9002677718788222386190) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 8781478922788425629716) (lf 11208302727)) (node (lf 105564995961004) (lf 9150503881753393463326) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1080981565829988430) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 675616919046504460) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 8707610890496253411364) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1008900880974069804) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1130481581190922252) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 882806691161735224) (lf 7986798647) (lf 7986798647))) (node (node (lf 319523) (lf 1135007172595253302) (lf 9002839867066505691184) (lf 319523)) (node (lf 1581121) (lf 864791188308672564) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062934734143586324) (lf 1925315) (lf 1925315)) (node (lf 7986864223) (lf 8781388846397831544844) (lf 7986864223) (lf 7986864223))) (node (node (lf 97318390292621) (lf 1135024764781297750) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 8265105215404137693238) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 138000521166896) (lf 15772246187) (lf 15772246187)) (node (lf 3506477) (lf 8560027918612425900046) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7453250302387237781643) (lf 3195253) (lf 9076861015148939018260) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 8855446048566051340318) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 9150666041026793046100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 828740405889007630) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 8560118002699601379364) (lf 5838921751)) (node (lf 417835) (lf 9150666019036560490540) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1130517865075179532) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 127552476479576) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284114751620) (lf 1116998271643877440) (lf 7674737348549831868472) (lf 1026915284114751620)) (node (lf 1728707) (lf 963882476215304244) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1044920335768289302) (lf 15638241445) (lf 15638241445)) (node (lf 8389533761) (lf 8560117989505461846028) (lf 8389533761) (lf 8389533761))) (node (node (lf 26941189349415) (lf 1135043456478969976) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1130533261190987832) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440955) (lf 9076626824669780443150) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 6493992585651732906004) (lf 1597587)) (node (lf 131403384938639) (lf 9150368773764572102686) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 9298239982621621616704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 1130534361642156102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5301854223) (lf 3539327) (lf 9076590800270807924758) (lf 5301854223)) (node (lf 101717107957911) (lf 963864884029063212) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 137998776729622) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 82472499609622) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637652) (lf 105557613084724) (lf 1107975676206186532) (lf 1261056277933637652)) (node (lf 4362575917) (lf 9298023799943902789678) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 1130511268139532302) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554745) (lf 7305577262904345001996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7046897701) (lf 1135019264605519939) (lf 9076734941847163109446) (lf 7046897701)) (node (lf 98531217821735768159698950) (lf 1080987063388209204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 1107962482066653196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 7674638249566820237332) (lf 13221666949)) (node (lf 4362477613) (lf 9150404802561591132190) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 9298122895628379537484) (lf 7584096337) (lf 7584096337)) (node (lf 131407344877742) (lf 138005219033176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 149538950201356) (lf 954849988058832926) (lf 1107967979624792086) (lf 149538950201356)) (node (lf 9076653869361651925158) (lf 8855301941074556616748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 16845439064) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513108) (lf 91268592631846) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546511) (lf 138549404860468) (lf 9002839861568947552294) (lf 10671546511)) (node (lf 4228309039) (lf 9150539919346505515054) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 8707538819708075819020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26941055131685) (lf 1080980469741125716) (lf 1099005860212703320) (lf 26941055131685)) (node (lf 114362498449544) (lf 8265060179407863906358) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175145189) (lf 1130533259983028262) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 7305586271203111387150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 936830092259754004) (lf 13355835527)) (node (lf 1466419) (lf 1008893184392675358) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1117015860944044110) (lf 14430134419) (lf 14430134419)) (node (lf 7584194609) (lf 828739306377379852) (lf 7584194609) (lf 7584194609))) (node (node (lf 5704687637) (lf 864785697394393132) (lf 7231916400593078714404) (lf 5704687637)) (node (lf 8120639541) (lf 7896161321232462676012) (lf 8120639541) (lf 8120639541)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 1044936277747367992) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 105558351306816) (lf 9076689893756261417008) (lf 1368227)) (node (lf 12953575601) (lf 1008906378532012084) (lf 12953575601) (lf 12953575601)) (node (lf 8929278100447367282850) (lf 747682760361295894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024113) (lf 7674593209172499939340) (lf 1024113) (lf 1024113))) (node (node (lf 97318390243469) (lf 1080987068958376032) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 8855446061760190873654) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 1130533260654116912) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522863) (lf 6494001589552452780046) (lf 3522863) (lf 3522863)))) (node (node (node (lf 630797) (lf 3252619) (lf 6789140491931134230550) (lf 630797)) (node (lf 93091568025198314593337380) (lf 9298275992726942973982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 9150593984532266614870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587536) (lf 1071934785767456782) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985488007) (lf 1135001675037114412) (lf 9076626836764408348708) (lf 100615985488007)) (node (lf 1548459) (lf 864786790262145070) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 1130531059214909452) (lf 761941) (lf 761941)) (node (lf 8121147497) (lf 5534662810227242549260) (lf 8121147497) (lf 8121147497))) (node (node (lf 100617059360903) (lf 112155421147203) (lf 936849883469054008) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 1135019264605519924) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 882782498684698636) (lf 3195139) (lf 3195139))) (node (node (lf 25841409253391) (lf 6715389548831227346974) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1080969471202017344) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 936856485035114564) (lf 130307900154029) (lf 130307900154029)) (node (lf 3350935) (lf 936826793724870670) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20544448809090a0df41c0911707ca158439191130cf2171493292e6a62b3abc0338031204e443c963c115210948f62cc805102ae001c004802f1e9e02d47e9813f0152041c91e81f5050e4b1c40d531382be47f2988c6e505854c3e3b084c2890b008c01a92b12201120624084d509094c3608b910ea6170cbc0f453098dca12b2983c11525f94ace243848b25660432982d2c925614c0e879910f02324bf2963d2c702f94c062ce85c4a5ff0c3411152fda04e4bee0188066a5f300bc03352f785fe088a441c81b11061b6a97ac2ad05d54bce2e485f2a3ab17248ea51158ce64452978c13f01554bbe1099242a5db15442a98020a47b0dac1ce84872479100e20183f909dd4bae24e84eea5d300dc04542b78d2a0c62158c2b1056e0c62930c6790b89217e444885f0a81221e30a86190e864982441c85111051e163c2880e90fb221c43e52e78b3a44543a79118a5cb11e436252e386ca0bb2970c74f22294b7e2b885c4a5bb173430c52db83f618ba96cc2ab03154b5e34886eca5ab1e6c3da52d3836e0c62968c5a124894b3e0af818aa59b0dac2ca848b07394b2e10a924283c71a2c36d41d783c6075c18c52c9a3fe2052963c8510f894ade40d92b70b694b1626f8408a58721443e2886702fa4b062da81f50c82096a95fc5550c6d4af60f2840501194aee2d186f52573155431f52b790a2219a95ac81310c54ace1569118a5630da42b68469070112be09f810a895b12b426e84aea55f115c25552ad8d2215fc2af52ab88d60e02954c03724fd4a9e1b2814c858b1654249839c85870b0c18282c4a54b00240028106a547001408452a18d221c7c37851fd80ca47f2087c02f00ce003c046410b821e0044085529f85ae1b2294ec15d007205ba364c2e305c22dba361c0cb01c5187e36485470d85186e30f85450c354a6e221850908251f5643a87d4a5331a943538c0c82ef160c0bb52978b9a18da94ac06d01114a4e34886c0a36b1a442bf86c0a30b0d4415e4713a30a46d438991aaa523151431b528d886e4a328dad18523011c4e38991b4a51f208c445882aa51b02843139000a36310dc21f843d184d46168c291b10e2245fa8c2c71b0e1e4612379c06d01191bbe377854f0de54a2e0af818d8b5606321f8c34d07e14a2605681b100da07c2943c3710a0e14241c847fd85f220143fe4899852e22643f8c8850fe14a160f581f30362022a941c6ed0dd60aec2545281855a12a293fc06d011549f6094808aa4f7116434e4877911221da93cc06d015549de0b081b1004149d666686fd197949ce009855ea4e316641cdc36b073549be1b58051073921e64388878a4db057c2d3855ea4d703340715269860213ba91dc0112475499e0d782229bf737ec13a8d5a906f221441b46978abe1ccc34b84eea4cb166c2e2437f86d20dfa1cbc36b072d204e4438812a4bf1ccc92f526386d2159c1bf526183b20c6292fc69309dd497606580e481270f2427a83e8811f023c0038092a4b710ec06052598a1a0e142055257868203cc09d5255868a028c09e52538b8649462228688a49f1af435a855e87e306bc127822887d70fac26483f0892f125c926c7890f6d492e3af875d191129de3af8a76a493492460b875f183549263b6876319151d2e288874a81db1cc43a4874b0d2215e42af40e781ce0024076478182ba00cc2c081748eff000c3c0877e874f018c1d3524790ae1e8644287a0874f0dcc25285a9074d49160af82a90315490e0af85a1031149062b985c4a47f04fc91ec1092477005c055523984ce0c6291bc13f246e02a28dbc03f01d11c16382917f23021c0c8c347058e0a46ac38391b68e0b1c6c38291b2a46f005c084487b86e2057402080208f0b1e1443d52359a6634c4277523390a2203a918c13f015d488e09f922280ef04a403b42118422083c18c484390e2210a917c073015548b62d285ad044948ae3b5876115f148a628284f915e9489e1a68366a44b1e2c3dc52238156005c08352218b9a18d290fc5ab031548760af818ca437034408352198196041a90bc1af04514856286847ca42716a4908c373074d483e1b985ad074d48360af85ad0319482e284844308154826197836690532254414486b90fe21aa903c6910d7d48169028c8b0c162bd2902c6070c262bc2901c5090815228e43f88a2a4031cc43a551ff911220228fec5ad031520f6435887f101520b63cd88548f171e2c41647d191161f423c4c789107947ee19791e2907f2024444883ea3f31f9c44287aaa3ab15048ea8806a3ef20244448864a3eb049409480aaa3e7168c31a51f1835e08928f7c5430dd947b62a785550c6947ae2a185450c6947a68e9888ea3cf0c3411651e582c2058c18c51e3835e07ba8f0c7310666184c3a651df800e02aa42ec78b0f3203023d4c8030f37222c3d4478d8f1a1e6a41dc8030fcb222c3f247df86ea0ddc27747c38a0a04ba3c8c7911076125a31ec261052d18ee44387c2816318ec2a6863c815f02bc00780b08f1f1e3c3ef477d8efa21742a051dd8416226c3edc8750fb51f6644a87d8a3b7032c01051d988ae11fa8ebc05301551ece44a87b28f77216c3dd4893912a224a8eac88710b9474e3c687aea3a301f409891cf81821e563d4888b0f29473603e807f159d10e61e68408886710cc623842d18c510ce21984391855) (ReplayFast.packedGroup 6 0x13492292c125f6016497c80b71e5e4d2608a8f14a5cf04d40a652c180b24bec02c92f900924d242c78567016e019c78a836500124d04086880723fe0a1c31d8865258205f2922c3ad009a016497c80b71e9544161d68059009a491488292e726974be49a4c0b71ea54b9e03380310ace163c0cc9021268247fc43292e6a68f1fe43d35105a20a066487753458e32437299fc50708f94c1e2848408a6070f541ee808d25fb079488e52c9a592408408a90f4a047408c08a9102a3a300a48e841e38dee1c847ee829103c54bbe2b68380a5cf198c2da52d1a1ca123c87652c98226045c81452c38b1e166488552ad822e4422950c493223d4236843848b21194a7e26e853ca507167438e923c910b221487b90cb032e437293dd2c9073949c6272840aa4c7015c440510d891a123c88652619062202a92ac8630b69491687a911b0332434a91bc3cf00ed488e1ef837ea43f02e405b8f46a41b43bc1ef8f48a3c316341cd51218cce195489051d187be498a88cc72f0d221cb288ac02508d60f7c1be4895a1a23f72445d1ed0dd5221e20c84171fb1221644290e7032a4352442c19903424322440c21510ff169c0c448758af2221a438c5ab250521862d1932290b70ca48e84851806e4cfa427c05b246d212e02d92229093014c03346498c924452423c57124c120161b892ac858b0dac16247ff86ae4a7a049c42d012505ae0aa816a86f70da41bd437d86d20df21c1c369070505f60ab817c873b0dac1ce439986d60e621cfc36b073d1ef640287bc8f6320143d847a590b61e923c3c7ff0f0d000e42880029037214440d482590ea20923e6c8750f991e6643a87988fcf22143f347cb910a1f2a3fbc88b0fed1e0e44587829047222c41147f9912a1fe23f6c8950fd9098e4388262908b21c4440483190fe20c22a0c8610a81134642784d0903f212426847fb909613423fcc84509a11fde42384d08797207c1e542f98ff60be23fac7f705f11f863fc82f88f071fd417c42638fc2098a001c78300051e1e3c38002a22f16640288419073520260258808a21f015497c417782ba05da883c73324f5440602892708e971cc43a550f38a4e4952871c0612489035e09380d68d3b1ccc34e41bb82c206ea0c4c15f0311061e0af818687a70dd41e9417582ba05d20b8c15d02e105ce0ae8172830b057c0c2439186e20e422ecc7350bb11d2639887488e8f1cc43a347458e621d12135c16304d5118e1bb846282df05740b74149824a05223a6c7310e994346030921e9fa701849684eaf80ba4bba407c0652419121628891e08317012c0288fc8809b1214883818b1d5e013402a804b101d18be22b84a6890b18bc757804d00aa121498b93029107190431a44859d5e013402a8485101f3f4c4418066890b01348688485032e438c0cc90f31d5e0eb4880910f00aa012497e880f050e4b9a407c4850ace163c0ab9341101e0d94961462fa22e443a29fc53f0c5d445e02684850e361c0c38790f32232445c25285a9055a4a82842c46501d107ce02b815f042606220f6c1ed05fe07ca813c6e50e5501368878eaf009a015c9839084809b4214868910f022a409c026818b1d5e00c49a1c05900cd4cce32185b4909b134417c933310994d0601592aaa67f038c997c0170111062e0c5932f09094cf62e6861483173abc24285b10316421499dc0552673019c99bc03507790ae615c8141020d1f16018933483171214883910f0b1a0dac75785b1091a04541ce9027103600c4428806710ce0ef4008818b0b6a159488b847901d1062e8879337090a441c2c6836b091a0e7440d88510f8a045c87983650316055c320825b03ea05f414382e6a66f062c242819721c54cd602a80668f5f1ebc17c933390b61fea0c5d0d103163abc813933180624b1e02b806683173abc868805702be4cc49969119221e4b1c0c55331a1e60464887532f8e2a443a996c05725b11f1e3ff87c6a6570a7418c5329806a019a993c053264b019c00380aca5c3015499252c785524b1a0c5d2e103154c96086800900cd4c8e34886f4a43f057c15d921ea47f015491f51dfa3be019a990c77f10294b862d392e0a63f057c15585ab030d4b660af92d8906b222c41a52e58e3e4b92955c3690ace4aaa3d4c7a906b54c661b59318a63b079412e438186d20e020c6c06102be0aec0c6531782be4c5a98dc5070a794c66246839ca3fb057c15591fca62f0aa48fe531580be4842972c6910afe4b9296cc5ab25b14bae032920e89431284975530d80be49e2444c357029921a644488688d5f15b423786ae90df21fc4375115838e15ac1f292f2a22704fc0844883800e4bc23f9c8950fe60be2242c48511060164757511186ca0972441c485008a4444883836b22263abc02a805700a642148688fd30b32220c986910f091a0e7440d88510f8a055c1b282eb050e05f40fa8205222a096a441c5990dee1c84391910f2232445c24692cd0d160a44441530d80ae43440298fd321c607e40228055210a16640ab836b221e12341ce881b10a21f140be828705d14b9e1b282e6a567029c0a6523d8d221baa889ceaf21e6015498690849e9f03941c2808a9013164420e839a890b444475783b31d5e4444883836b2606019c88783b90012008c018802f2202409c7a7846b262a4b4495990d100a2166491e839d21c6)) (q (ReplayFast.packedGroup 6 0x19c008836501de0e4c256848d1f56403c0238fd11faa05f40fa820504b6472c22486732372471c20c81930e2a316489187810e493f562988031050e0bac37b93549fa33f3c1b281529f9f045c8c84fab80a63eac02980671f9e45340298007004600cc018912320ee15bc0c991c707660eec8e191a9237211ac1c088071026440420b80ad042e472a7e7c05304264c927dcc05308253eae994919a9eaf014c97d4f4da5f23e9a44ac1932246104e0198066881b103426b8412910f087c43f453fa11a123495040498092015c29f8887241e3f42443c53f0092015c0268067004600d401780311f9e3c047d583df01763f2c4408fd9110e16447ea846b06fa201c40983971e96122c44a8fb89e97013c98c486f8d62157a31cc68b25621b6c422880c8a7f012402b804d0c720ecc2d083b9031207d497c80b7243e4bec0338f4d1e963d447ab8f15004610642c8880908d6205440b91ff10de0df41c0843d0a7d420608c8f1483bb123483f406f83ba1744037507b8faa1f82812c6670c9a43a2811c3bd006a4b1a80ec5ab031140460db855e8c73012402b863926713f7695b839a9faf11e41c84fc98a9a18527abc05711024be47ab46398092015c907406f80de06ea0f1d10d2105062e9a091f70b69012631c8fd50c7201247e5804d01763c048878fb91f9240447e88599031612341ce8819103a21143e3901d1fae06547e681e3046e05f414382910dde3f7280ec6391f9201240cb8fca9117168c44550119f960ecc0cb8fd68c73013405c804d009218e4872907d243e3d3e08a802f25f24d2480f4639a21e487a1ccc59b0ae219ac2e240498c7201247ea86f70e324b8c7e64049809a3d3c1d983b90092433c86990cd0832012c812907b091a0e6440a91ff016e3d1401792f9001e004408a901d0116039404483d508ca07941bd856b21ad025e246907a80933d3c1dc83b30c720134808910922060dac2cc9117102a20748ff87c7016e3d4401792f9221e003c00890872606012497e9028809347fc0248157018e00ac3bf837f012e15ac0be911d051619e40f2911121e940461dc86f7009a408c2cc9117102a20748ff87c7016e420486c90110062019c0078011009a445c40a91ff0dee4214045808901ca0f540f2846506f615ac84592e3022e43e2842cf2f022e4b8c7a450118dee166488b881523fe20743e380b721b242148088117022a4b8c8105085816e445c40a91ff210943660248055221e4cd40048023021a4ac41438f5902fa15cc10292ad1ead42067a5910f2102045c97190eea1ab00bc97c800f0115408e1d986f70e324b8c8784f4f8c72408c88a90d321aa0e4c37b87030e1e3d3c1de90db21b20d9497292f5203a045483d5115a22a446c37b92e3033243d288ac3930dee0ef401a93350e2a422408b92e321ed408e02686392046442402c934ca047013438a910b00b24d2a7a7d0d521a61c6c8654639809a3d3c1d983b920463f247ea8fd11f9e062c2cc86391f7212341ce8819108a045c7e692e303c7078c3918fda8c73166402a910f266a3c04004802300620f7c0868fab050e11ac1be88070c76204c0be910103ea221c2cd86730c724a5c12d82590baa0d8c0f85023809a408c869902520f602dc7a2802f25f2003c08b90cb06ca054c0a692bd01154096887934ea0473d3c0269025222e20548ff9023222a02dc7a8802f25f2443c0078011210e4c0c96492fd81ca022423281e525fa0dea964d029259200ac33c837f25fb15ac88e52c9a0524b24015836506fe09742b592fca22b44549aec03126b7019c9a4c01101c544560269117102a47fc40c884320460ee420c8599222a02dc8429011091a04549648535098611a4817872318b14ab63399264a41b0d947a45011a02200ac235837d07aa0f7408781e5211542169a49084a22b20743e3881523fe012402a910f266a00240118031021a4ac4143817d040a02dc78a8f591eae11ac2b9867324ca0df439181192419421679791152021408e02691171032210c1dc9103016e3d2c01792f9221e0044840848d255a130c8429022a55b14d488151058ae6167438e85c4a04b3d3c1d99109220a00bc887908325f2003c00892ad21e20d9408a902501ca022c0a9814d0a1a14b429e52bd8a5a142429e51059e9e0ecc02680b71e993d3e7a78fd51e9e441402692bd07794d6609a92c38a62053a960c5670b694af601a90d32236442496191171026019c431800f26a2447495e92c09e9f44141de80351e9e3f247e892c303164cd47dc806700223f44246839d1032210c02681151f5614d49aad085098540b652e80f3179140ae8f686f49e9f44141de804d1e9e43548678419009616341cd881310c64d4486b80b71e8a0794202810e9e9f44141de8035009a4b0c8168067001e004402a9089016e3d4c08a8f4f205540b601a8067001e004402a902ca6a7142c3a2502d809a02dc9aa9353022a4d6488b848d1032204c4218863098611949a880e520594d667a68f4f20494d4e8419353222e4d5e2b18659256d4d5629a804ca05b40b495e8f14a6a73cbc95e908aa6a3158c32c85b4a20b013402c91051f924be49a7c0b71e8944161d68059009a44147eb8fcf0b1e159c97c8f0123a247fc43285b50c9a3f64922c5a52421441602c804d220a49149a6d2f9258302dc7a8524580b2) (q (ReplayFast.packedGroup 6 0xc0418981ef09da049c18484db025204946ee8ce71bc2363468e81c908220dc4010815f044a369c46b82050166345a473c301062607bc27684db11d2377467388e71a3a103c67184109a3b36340e48cf507c20f946e88dc919c70edc65448e799ce3774180831303de13b409384db0252057443d8021082237241f2807d11cd242e6718cd519be07e40e288d691ef049c0948d1c91d34f04180831303de23dc093812911d207140e38cdf02ba00840e38129024e071466f887b09b613b42088ce306260c248fa822319aa4f140fc85ed12154f16671831306020c2426d822319aa07e490089189a3b05cc0ae8549004123a6180831303de23dc9e093c509b613b420891f511d133d6093812911c6239c01048eb91d60f841ee8cee91d733d41f28dfe91d30c4c09383090252049411188d71152008447488a51a3a238a454c12511d6239c4548d1d814634741f28cd4a78b0c0418981ef11ee13b409384db02520dc443d802111d24f1420788e3086201fc67a53c79942063c65253c5876a4f0e9e1819d032e36229e1cd99031e36e29e0c301062607bc47b8127025236f49e0802102ba4f0a9e0c301062607bc47b8dbd27824f0e0c78d9ca78315240b948f789da049c26d812902be00841b88549082223dc68093c102e636729e0c1c3278523de26d84ed06e210449e081c511ce01fc47b819d19f923de26d84ed06e210440e288e700fe33bc1ee8cf50ce2197c47b53c18a924f040e393c380fe239a9dfc301062607bc673812702524efc0af8021033a15249e0c17319bd4efe673819719c5235e093812911ae2354010511d838a337a3e7c0f502710a3e0d581cf223a1f3c44987d90eb60a3c10453bd810604c22fbc5f70c06157a9ddc42d09ea020c0989297274d4ee62bd857908f54ede29786e5020612aa9dac7350ba613ba9d9c16102be088a9d8c4f925914ebe07e810100414eb628d84f90fed4eae22b847ca75306d411453a789ea4da29d2c6010bea157a9d1c24101894e862a785430d894e7e1e383bf0b3e48429cec60708214e6e27c9396a73316e41d083bc83a7139426f84aa839b074c17881cca72f0ca403e8130a5bb19b496e53958b9e0f4a267c44f096e11d21ebc5550d8d08ae26783d708e5089e1158307044d4e4e11881ab039d4e462ed9200a71f181c204538d889e1fe2105c62d04154e2e2859200a3bb18b48ee875aa71316ac0c353878d520a029c2c33124014e0e26a84aaa70301740c2537f8fce09fa9bec32302ce0b74142537b8afa05ca3c7c20b0f1e10929bcc7492402448e2bc91230c311f763ee820aa6ef01840c2536d86460984165816704fa4db40e953758afa05c23eec7bb0fb94dce17b827ea6e31f5c8e98132a6df05c42c0857d0e994db63f387d2a6d70bdc0df827ea6d30f241f6536782f21b2c161536582fe4612001c0030a814d8e30285f90abd4d2e199934aa6c31ae49aa535f89be103a9aac333269f142c3a4534d87920f9a9a5c50b25f94d262d38186a673017411448398f6220e2994c1e9264b15f40ba532188ae12a298cc17b05294c0e1e48424a5fb182490052f5a44a1092815c5a320551f86130817b0fc21f6c10452f18b461baa977c07902ca07a2971c6cf0db2320a964c0db025d4afe1a6822884e709cc3f952bd84c21fca0e8c27303a14ade94b83e8a55b0c8c27d808325570384099478f8f1e20ba950d22302354a5e41287aca4f716040b8525b87a613ba911c79b0f3d483e0f491db836618528b7c03d22dd472e01e816ea38f15dc0b851c381020274119813d24b646e63cc87b8a35315dc807519b80b6476a8c8c7f9106611da426c44f109945be06780e2a29b11bc9774efb8f161fea443c05d110d00960128efaa2471554362511d8fe61f3c0e751158a9e4afa886c03d210d440e18c90f98d2a09aa2c1c583008205d2251c4a3242115162aa85450d8943be01e8fd8a1b7016c97850d987da435e41287faa19b15bc1bf50c58ade488a846c3cd0bb1422e09f805b24f1421e2bb8174a10716b40c450778a62054a807c03302e5207e41b881e9fb316040ba4fd180ae104a7d3c4d30955011e2bb8172804b0094023489588d60e02012c02522de22548918f4d80664cd244ac19d031e066c8e3914d1fa64642023c0472352016444a8f4c808f3e9c8e1802522de3f448e38047032e4532023d0c5091a403c0238fd1238e16341ce881523fe015c7ec91b9076e466c9a092fb20ed3f668078025017245ba7e8d00f004a45bc1dd80b923713e9e44a8fa71f5700bc4244895912a403c02990c5238600948b780bb23720ec41db83bb25f646a48cd91c720ee013c24680290b1a49ec9554895804a02d48b740259f56403c8438fa71fb2470c7e8914d076e466c44a9077210e3e9c0128fab201e498c8e590832352202440a91ff25560eec8e350879fa24534842c05725f1420e7e8914d00ae3d341d88fab201e3f6605b91b89fa3470c44a90771f56403c7e891c70772466c015846b07760ecc8dc91a9222e20548ff838106fa15842b783df22463e9c0198fd583be05ca7e8d1c3112a41dc0c9912300664cd408a90c4818f031c034802506d64c847a54fcf806605ba44ad1c30062225499a90c4912b00c4963914d1f9e46a402c83b3112a471a7e7c031258e45342cc8fcf1e9620743e388191086) (ReplayFast.packedGroup 6 0x38a41dd8cc499df34b426d84e91b9211ec67784ed1c52331471b8d2d1c120ec470c858d0ace057409381291aae00ac44a880710263d2c6bd8055004215240ba4dc98f023312696c4ed1c520edc6624d01824a4a9a43dc313060204a4045808f007207aa276ccc509da21ec6ce83b91c8234b472480571a0134b666284ed0772390443d8d9d02be34060c98dbc89db10ac26d84ed081237246808129198a00bc045487b9b92340421584ed024e136c094803910f6372468093c51a5a4f2405c8ddca79300e409481df01114f160298cc490f721ec204927c9b93331405b8dc91a59431698b80650b5a43129e0c06105520612841c529027938762da91f723a1372602991f49a53106c20c8e1c9a4b01948414c95a5b212aa648cc95192202dc65c4cdd824a05323bfc125029d0d6600980150b360d621cfc115193102ce1ed87f880d301a4059839f016a32421cfc0b3192202cc0348027008a0c041848125017632e464a805f00ba016c65a8ca5193a16640a68367197a12343bf881d0f8e08dc1cf817d052233423bfcca50b320e721cfc0b3194a01a4013800506260c049e38197198215dc02387210b3a07bc33b85c4816701a4013805500a602cc66e80b51a1d03c608a8d408167009c0028d0900d2014c07880b3022a3432078ccf9016a3492059c127016a04540718cd880d3009c022831309c60c24274812519ce02cc68b8ca900aa015c02c8d631b4e088c6e68dd50952055c2cc848d00d201ee50c80a114b901a61b58069013e0e7c40a80f100f61dfa059c0531951009e05993c1006200cc6948dc9004e04940d0819d2786364469e8d97115204546ae53c180ce02ca694cdc919fa009c8fa80b51a514efe2be92ed806605d26e4cdc9077602ca88ec19d0099431696c84ab24213926093812906e200d40104dc989c6136c0928ce38a7a053a059c0b31972324405d802691d717342cd866b0c69193e358869c86b315c418784e90b9a0e642af87230e421a720b8c6b10e9102ce3278cc11b92009c0598313060215c433b817103d2324447583af196a33242c88129024e21ec658802906260c0418485c5016a32f464a8ce3044a4b3c1438e4919a2434439086e5193a0d9c656848d0ca60d646084e498b8a1bdc2458639199a37fc8778cad02323262475ccc90252049c43d8313061216842cf859d11d63294112803d03f632646688cb51962138c26d84e9197a129c23e846b09162cea702c30106120d9a6ffc7230b8905c60598571004e37fc0b893c69bff009c6e480b30ae219dc6ff86170a9a0c4c18491f5045206226ffd1c70cee15c418084db194238140cd8dfe9c0b16849e34dff995a171439187489b9302cc2e6866d1b82193c6604dc18b3618d26cac00d02e9363606d8b009a3b169431a464f8c9e32f2689c5a70c69193e01381270252193c658887b1a1706746504cf5807e1b0a327c0270e2a193a677c127007a0392327c1a10ace32446568029033a065c6508ca50c9e4d049588c9921de3332327d2d919a2162c27184e9100e47fc40988650b6a193c66485a721c632742558f4b242232d266fc5cd24d9009e0138301061204941b3814c8f830dc41b983c2804f009c6ec8127024a337c084810705520ab46d387c109d2138c2538373024e04a4010815d19e9337e6ea8d6319de337c684c12701c533d60c98d8c99df33bc6ea47c183261f02677cd63195200c466fc1151a85242e6c681931b4d0e0e03383c0804f339c276812709b604a41c1802700420dc46e4890b1ba2102c1ef8dd51ba2138c26d853d0a6a263a485c3bb1951009e0138dd491ef1ae43a440279952009c1d98dcc804f32a4673815d1b1a009c47b88070772372486283bb1ba123de0af8da700a216640ae8d8d024e04944098f4b259a0e746b18de5090e044415681911b8d23ae093812925d923a6172814c87070e0c65448d78b3e0efa1c1c8e9070510462a6861c870737240198d8d0ade339c1dd8dd107be01f41c140b38166235c2088dc911d300d4654441191ae339c6ee80b3082207243e0cd8d006632a2208c4db09da0de420888d719ce37741f280b306020c4c0f787c1007a350c06d8a988f83235c6738ddd07ca15ac0598ca90707363401180311a86036c0b587c1246603741c148d78166235c6808cc50066367405d8e290776067472048d781660c0418981ef09da136c27488e911ee00d4018841108fa242c46b88eb07760674702490b838e0f9456380dd016a47d468648f781660c0418981ef11d247d405a8c9491d702ec6ff48e989da136c6488035006600c42088d1d19be067467e83bb11d6336467784db09d233e423e846b158d239e1f2837e90db21b4919837e91af235c02080351941235e65880331b2922a615492a481670c0418981ef11ee239c180831303de049c18484db025223a44858d1d19ea02cc112815f004222a403f8d05277e33f490089010e9e1d7439c8d0b11fa1c7468448a980fe3402059cd1d0252049446b80b31c9207f40548d2c8167235c09481250166049c0948d1302be00841b888a89a3b347488e8d00921723a44738301062607bc27681270612136c094841106e200840af822519c6344c46b8d1d1216340268ec1c3038e3672689cd1303fa07e46e04d1389da138c26d84e91a2607ec91a4ce38252049405948e991ce)))) (q (q (ReplayFast.packedGroup 6 0x8a2958c3cd079e06ea93ac03b078d40468f29011063149ce01c8046a4d300e494a51c380ba4b628a6c05d259d444e2e18686a19b0dc41b983bc9faf027409e413781f204da7eacc9d1861392699d83c49013218c40988089c8300ec1c84e37802e0432719c3c7077a01649084e2980ae061270cc09f0a4e04f2704c0a10862030a6ffc0811beb10c49b44de5836642326f0c0a117093776170835a9bb300e47ea4dd581f2148c09d4dd189ca10226e6c505272d371e36f86e30abd36f61688d9c9b7310c46d54db5835e07aa6d5c0812745369e31886330abd3676124835a9b330d148e143f38a220fca115c4c90455365e19493ba9b070c8c9b5494d8b1225326bfc5a11bfd35ee21693a68f9f148c3e74d778a224e726b7c325259135ae02d9112912b00ac44a426382b6098a1e5c36d0795358e1948d42997b0cb465e4d5f805a4332423c02b2299128e2d284a2858b1684423404f809e0b1201fc57f007d355e198938a82ef01040bb43f38e620ff41f992692401354e9b981ca9a87140c9de4d3d8a061ea49de4d0f89fa0374196812e9a171b7c37185f69a131424223853c863f0c7c122835a9a0313fc9cb4c9d8a06327267cccfb19f213ba24bc4970275338e09e91b90185334629180f5027533361e484fb09a132f628281309973182c0f74cb59f8e32c62458fc29943184c3a54c9d80fe04c264cc6210d090a26144820688030fdc20084ee853715e466f429985360bcc14c4a3f819a43e201fc03f1fad25362b19332929700b42b78380915339cc73a81971cf92076739818f1ce11f1e07a80f7147d0d66093812906b11abe2e68d1c8c73182c04545c780ba49e22cbc01524e50d660ae80390041031e27683590b2e031c0348ca91982079c68545978b2e079c01380050ae205d20f3c03903cd165e063839f195232840cd8cad1fa6171c1cc8cc90b2e1d3c66845c7818e066c6568c9d09c613a439187210956333466885c70cd6343a2e3c0c7197a123c27184db0c72171c65c4639875e0ed465a8cb1009e0b1401693048b8f14f4334853518f9165e1898309263e4ce496c439fa78e32a21acc4ed129a031c33c85710b2e3314668839f0b8e0d646874597873e031c2cb8c9d00c2434466885c7a596343a2cbc0c7195a045c65e439f818e32f42e38c9d073e031c2e38c9d194a32f433c857109c60c2418784e90f8e33bc66284ab058e33442cb8291091e2f6431c894b06b233243118bc88c73031c33c8571198a334465e8023007e32c431c82e88b8f031c65285c70d5e33bc3e3c03d11511abe0638cbd0cf215c409384e309d20494662910d19a232842cb86af050e1f1c6588d09005a00140848487094e167c2e286398dee1c8c31c8ccc8f8f049c01f80e28d5f138c27481252432042c03184a68b8f031c6528cbd0cf20c0426d84e91932171c3578cef19421f1c666847f08da09ec5c887490ebe2e523e3c0c70ae233146688597197a138c274872307560e6465a84a7076a3324028848b19724b3420b881d18b2315c31287c70d9e05f2357c0411151171e0638c99197a19e465885c70d5e046465646af818e15c4662872319a20e6468745c7818e32f464c846b00560da465281570cf215c4666856d2562201c40688791a023314668859724ea1a2c35786ab0efa09ec39b85c719c63282680c0c719de07848e3494d89da34040638d3d195a25346604d3d818e22a401e8cad1932046465e4d29998232940cc8cac9a1f1d3c6644cef994232940c88cac99cf2ffc3b48c6299bb33746604ce383c2185a66ecca5032632824a6c19f1941079e2be81e702e5031e671894d00aa031c09384e309b6049488780270212242c0a7853d19ba4344694494d818e25340188ce319cd25366718cee9297049c094894b129a0082671c4e309b604941dd8ce299df031c6878cee9a5334a46f98d99032236e2694cd29033e06646c44d299b22064c6d54d0f9a1e34a4696cd671a8a04546f74d298066067c6ae81131a79343e6bb8d53022637ca677c0c719cf33bc6f98ce7121636640c892c71b71339e0638df319ce37640ca8db899df031c6778ce71a1e369c0cc8dc69a1f06840cb8daa99cf015c6734cef818e242c677819f03264b1c6d54cef9b2206649638d88818f0c4c18484db09d2031c6808cef00a6015c02c80550446357c6b18d0f1ade065c0c781f91aee35741ac910d0f0235fc1dc8d391b06120c20e8d6b1a2f11bc5974cef9a02339e97c802699bb138c27483b1094d33163909300921700cc45440f18cf215c430c40c7818e00bc0028cdd06ca009a063cd01264a031c033805300ae01644858cc501de138c27484a91a1203c40c78048998b0d642b8805900ae014c0948069198a1c842ce85c524fa182c0444cc589c603bc27484b106120c4c1118dd11a2e37346d38de11bca34a410284931661242e9e1890b1bb1031e03383bb0762011402980571a1203c4662857d115205cc0f380c71aa6045471940c782ae163c0cb8d1719ce37546e680c71a85331666281151b2e064c7194cc59aa6064c69e48a983c24dea078c0f11b6913b609284ed1c5234b47048cef1b3a00b42b78cc507760ec471b8e411c3216340c9819f1b7a37d44548d7b1e9620548ff88951aae00c468448a991524cd26e4c03101c933be6778033198933be6778e4109da) (ReplayFast.packedGroup 6 0x5094a92941e911f223c8e98d6eaa4f04949c0818500c2052400884e1220554960bd951f059636b418c90f92836548e004801100cd548631287e0aa3f1d7c5cf543d8d76157a53ccb4f068e29e29e9c505065a50f465e4a79a88e2d3c9f193d314f154760f781eb2a3700e47ec5519813a29e2a8bc5290275545600c800b0115510ea2186cf0db231fa689c5cd1a25544e76486631d9954467ba87151eed543e00280e493bf27943b289deaa1b006c0068088aa1714a41a4813aa943528493c50838692420aa84c2e105a62ec2a83cccf0e72331aa82c3a10789540e3cc93a2aa030254a5253f1a7e21ca2a0bd24b282e3232a7fc225044e06d48eb54fd8f421edaa7dc45729f30e1490a54f784822bd207fc0ff26c953d612494f384822af2378c5ab0de151d62db9474a9e31d8c4b45155a2aa43740e48f628b8f08a42e38224a76702ac9d954ef80a649e230bc57d0c2d53b636c875aa5a71cd496954eb84324612a74d4cf1d89539e22b94e58a1a0e1423d54e38ae217142a6861681f703fc07d8020a9c353640308222a9bf0d0470c54dd8482092c57854d9a9b208a2a6dd2950112003c0da93a929b3088ca6bc5a7259d535603e8af2a9a701f403f8acaa4c3498422054d180fa4f5a9fed41d27f9533e97c802f001e0222634c4bf18d1533605e809529314ff69fe8c1aa9971d8c55e51ef8d2247bc35f54c982f640c2a63c45f09dd53163db94c38f42047aa08c35328211e3e1a380a10c5a149421883c90f1d50763b1941ca98353047eb46278356189a24bc523096e125a53bca7714f153063dd82f8a3bb14948ee54bf810217b40e654bd8f6e1e8408d54bb913a1d6aa59d4b3159552e68dc80bca96f0d3c0a754b5a78a073aa59cdf515ad05e60bc82be841b0d1c3ec87ed041952c6168835aa95f016c08354ad85c6048aa55c07d295306ac0e554a780764a52a52c52f0291528e2e1872ea7af4f5c57a4c19a8063062a50c005252950066e6940084170d1c050820a9abf0f746af549f8a1a1022a4ec2e30241526e2e1872ca93314bc0818148a92f16a437646278c4e1f72a4ac75f15e10a261448fd6a9274f140e542898f6a1ee43c187db051144b60cf912ca87b1ec4a1e5405a80a3732a48c07d15e9523e75c8ea7033e3b02a46c4dd09a611f2a45c4e709b211f2a44cb4f151e4f44a43c07d290b1eb4a41c7d5039952063d3947f868e1ecc7eb547d8f5a01f4a3dc1ab0faa072aa3cc23704822a3aa3bc43101420302a3ac5ab0e4d51ce3ca80c4a447488c091546989fe51a2a38c2490496305aa31d4631d9951be2dc8682a8db13fc190946981ba04ba980c0792602052260cd469183151ae0298057044551a63b28c16a8cf092411b8b18a8cb13fc09192230259518e75481931d6d518606e84cea8bf0d34a2ec24f06cd516e2a885570c695166006801f01c9515e97d803100220392a2ac14f069e0d9aa29c5a70c6d51462d085c4a89f4d247148ed0a89b003c0c2544b8c121a02a13c59d284e1bb2a24c07f0259511e11b824b169551061968c9ca78751043db4cb9865a1f0a51dca3b1fae1ed43cd832d197a4f0c03c8cb8a88b1b6407b8ea4892f113c24b544397c21b345eb54418f420482a1fc23702f63adaa1ec8910e8118e631c81e8996b32d47df543b995632bc0d08cc2a87339d472e80b71d9150de02a8106a86b0c340f4543390d617caa18ce711cee067c73e47a38f321e8aa17d41f05a639daa16c05300ce001c054542ba54a4cd2a14c46309dd4f1e9e38cbca84f151c2e254258ebe2d2a950c32d25421f0aa11c7ed0f4d508612a941f8ebe2f7aa0ec75d1831506e0bd82d31d71506602a810ca82f1d9464553d3991602747eb862527a61ee2a0ace2926923b8a80ec0572039504e11482230b4e4a2e02b92ce8533015c9454293964e05ec5df42098fb21fb4104874f0529083610682f7040e082404a874f05320522106c293052a03bc3a78149012a0832a06c62d2819504637281030581495607982968daf14a492b46d58daa1b5c3be9254a81f00140c2480fa712203c0c2806109595036050820ca8130364a04540b813e149c67153e3a7c62f8aa04c0790255501e3d4812aa80b4b547eb54038ed21db464454019a0231d29ffc5a30de94ff63b48c8ca7f7176c3a353f98c1607b29fac43727e94fde21e8c38a7eb386404f885ca7e74b5464e53f18d960a525e9caaf1a022f4a9f7caf11a0231c29f5c5110a1e4faa9f6c07f239d4fae1908fd5193a340456553e98c0e1d2a9f3c60b03d54f961908c9ca7c705ec5a753e1993a310a9efc33b1c314f7607782bca2e30f948b853db89a64d7a9ecc73503660c629ebc75d15e53f5e2948fd6a7ab373457853d38fb6083242ec85d0f714f466e68a8ea79f3734557420185ee080414a413d868a04f2999c0a726654f367f09381224d4f2e0508233279301f46e693c78f5a1e6405e53c58faa1eb29e1cc9d177d4ef60308188a59b4b343da53bb896e31ca41ec83d0be54e9e3ec87a6853303bc14c539d874e4d94908538b870a10326ffc5010bda37fa9bdc1af25914dce2e681eaa6d703dc08f533b80f232f299cc30d05fe0c4c8085333814a0082982c8ef11e6157a4edc9db13be157a3eed0f3068a1f72980c09501794b363cd8dcca59738cc002803524220f12964c225229a)) (q (ReplayFast.packedGroup 6 0x3fe34f8726819b061c9e880cd045e094c07f8ba315ea5244645832505b6036c0b3812b0f5a1e643e687d52746069c32c81cc81ff061c0668253045e4f4453c82db244e1eb43d587d50fce52541939192819b4f4490480cd030e053c9e893f106960d9c17e80cd244e1eac3f387ad0faa0c9c16d80ff0482464e0b3807d23260bdc0e540ff81fe489c3d587a127ae036c9c59411024603bc574848d05821b8c9ce8ed925f641329f8c34b1542090403e8dcd2a3e4f1c3d680950f325264062883b05fa0bfc07f8223170a060420c92111eca533c76353d1830e03341a5832f28b94f3e0d791e3279b07ac9e5c039210d1e5e3e58796a6db1ecc8414f5784824f220c3c18726da2e8c06d82db169e322c3128c61016202847ab5387991231f406d8d6f0976488a9b6d36d2a3e50943af9386a717036c950538781b602c462e80a10c5a3d5e7f990571eae3b8a9b6c2db2a3d4d9e3168ff2947f15cc2e2854f0d81061e51f822f04aa061c5d18b4f15ea52449a4c32524973d7490ac7d723a6378606d812a830f28fc12a832d045e03346f092270f4e1eb444987d90faa061c7ae834705b6036c95080ef15ae18b4292940d26ce1d6a0c3c2db030d37861178de0a27f11149c54a3f947e44fc904cba305b643da8abc16705b63b147e790dca27f053c51f80cd06960d9c17e9479227e455ca6894e91ec5455ea3c80cd227e0cb4a088de1244e1e9c3d687ab11261f543d081871eba2ba41a380db15ae4a84091862d091e48520c3d2270f561f9c1968a8f030e036c0b38739050944fe16d8de1960e2a846f093c89ebb059ca554a3f819a0d2c90440cd819a054a3f4c0e1270d0336066832f06c63d740668363065e1fa418d82fb227e455c55793cf0482059c03e87ad0faa072c17b9525147d455e06682fb0fd20cbc1b1913f0596455c76280db26ba40ea913c5051add485656b85250eb5464e0b382890e7209fa8abc0cd05f61fa41978363227e09841658505063609041a193d701b635bc3d387ab0fda1f9c140827d0d3e063c9f8513f9542090403e95251ec6536c0178ec48fd31fa40a9513b8d761cba3f4c0cd065e0d8c3f48f5d97462f8c16590f68fd3033419794792a4a0d8c18d93cb2a4e51e47ae833f0fd1445619284ff01c204ba87bcba329ee2bd4a4881671ec64a7486e50cb8062038a6eac3411ba906ee2a186c0819b054c066834d06ce093c0dd8ba31b232f8c57a949104c20b2c192816701b628ec09541bb819a0d341b3824f045e20ec0dd952514f209846c8507b81a209aa6c8d49502ce28fe1938a3f1b9929e65508b9f00fa37343d6879927461cf621b8b84851301f4a428dcc83772d7c5ef8aaf279e17940b39486819b03340a941878e7a2c1a066c18717462d3c5f18261059608dc19f83250376033412a8af52922059c0d58203a0f6072a066cbe317460b2c5a7823703760d7c192833f27c6322c53c812501b618943f081a9282a36b4819913d0632033488a826a83774f8c5a78367279a0d3ca8c4187830e51e40dd8b5f155e2c3c9e7832728f906ee0c381bb0512549410193cb28f21ce46c893d729a2036c9b64d919eba09646c8817b227619e43974f5d960e2a3c9e88261064e059c51fc0db14771eac3f3827c840751e451f93cb2a4244fc19f9381269254b47fa820323250a26a3c8367066a0d3c144940522ae1ce439e87e982f654b49e691270406513a39eca8f02ce52220c3c18728422c3c1b38307066a0d3c51d941e830f06eca92873d0fd2515412a835f029e0494a1287392496061c0bd8dad283644ec0f081d921960c6413d9033006249aa0c3d389030e16843934d91a8ea061a3f4cb07046e05ec3f482552a3d1fa65838367279a0d3c04e8a2a8e7b06eca929521046e05ec8ab913f04aa4e240c385a10e4e492a0ddc1bb0e7a1a7c3f48b5f155e2f8c9e7832702ce090403e87ad0f564f4c3ea87e70bca354c5ef95091077094c91347e98e7a49ec0dd869f0fd253d4a848d9117462bd460d826102ce0c8c19b835b107609fa6c8d5090d3e52dc19382612a52532a3f4c69f069a0d9c11782531eba0984165952b15ea52446458167064609fc7a48d911b261fa43f5808f0faa474c0e681cb280204ac32e86570352036402690f706320ed487c80d5242954ae34f834d06ce094c7ae832705960984a4a952982ce54a46e64f5d97462e7c550807d0bca4f4a0ddc1bb02a528fe0bd8b0704c254aa0ddc73d28f251541af9525029e04949e581bb1eba0c9c51f9527955e2c3c9e7947d82ce51f27aecaf529224f8c0b38f5d253a432a51fc69f147e54820ddc187030a549c2a6800f037528fe0bd83471b5a54b40d48319147e036c81953cb97464f2c583552d864e09843fa87e10fe21d3c98c552b864e2a3c9e881672a534dfc3d5540597462c1c5158aa1068e50129e5caa127962e12a92c2d305b62d7a144c2cb160e28ac5508329013a06ac144473d8e7a054aa5bc76316d51cf6a2f94b706ce08bc12a814f2a4a06a40ec873caa432c1c19382cb04c2141406d8d6f285f47e4140473d8e7a2e8c5a78be319160c941a395208e7b50941a3941f0e7a38a49c49381030a01840a4942f0a5e0284a228c548e7b05eca8f83270596098489d87f30e7a1e9c6b75525824a549ca928ba317c64f8c16580db1b5a40cc51f8318aa4b) (q (ReplayFast.packedGroup 6 0x36c0738e8921aa3c6c06d80e71d123f5403f87ab164e30c43d0862504fe048c82b80ef096e498c9888c388347061c19794170f962af43af8be30596092c19780db0e7a29dc1a781a3035e318421b820d00f2478c0f4857d02ea00cc01e8e86841b51cc6f041a381b61d7c5f18343059609841928b4f27c618943f0889903523204297820d0f4e1f2409592ef034503360668c1685bb489421242958dd212b2066c187065e0c9406687311942310403f8503193a1eb43d587990f421f9c14a87c319120b740a78125069e1f4ca2381af01b6048c18c870b04be0a023e9cc8905ba0d3ca4494cd270d1f0e1928187065e32846208c9d0f561f9c3d688250f4e140c03f8b1911ee2f7c638826105960d0c07087f304fa06a40b281eb0bb653a214ac325030e0cbc0668ca1188232743d6879900fe08bc1278b4b28ee3172066c187065e505c6458505019a08bc55e941f04c20b2c1a187e90f86053c6388a3b27161e9c0c780ef01ee1fb414a94b718f903366458505282e061c19787cb157a507c13082cb068603340b28a3a819b0b2c1308c8b064a0cbc066835d0f86053c9c587a70f5a03bc07b87f30f3231f40d4852f260207a23e5c3650199061e0c3835716d6061c18e833d06ae5374a01876d24922bc40b382d706b6200c3cd87d10eda2bc49f7807d27d61ae4a0081cc8f2f1a8c5c7421184220afa3c6d27b26ea1d1a39ec3430a5203cc147d4bd02750a2616d8eaa85071b9408441a7850607343e987d70f961e340d3866327450a0e32b865d034e1e5c9d14187830e51f4a0b8c1929ba0a0c3b294d515e60c940b3828927c2310c3d685e729050a2619283310e96176c90a81cc85070cc46448af1064a01f416e8167050631046a187ad0f561f543f38d53039a1a7c9fd428395e2059c03e83310a221d2c3a485db0d3e07343e987e701b64df20c3d4dd0506061c5b5875f17460cc4550807d11ee2e3c68087ad0f321cf4062427f81ba046a0c3c2830ebe061c6c88153066223dc13f8aaf15c2098416584ff222a51e43d6869f104a1d1c3a485db0a22534ca59427f8646059c19888f729ba01f45d885db039a1f4c3eb87e723a604c45e984f104c20b2c3a4869f04fd061e0c3828902a60a3c0a74bb186621d2c3a3808f24f63d5432e844b00990a3e19888f705ca1cc41a8812523ca039c14788f315c20c9406d82db28d23a243d594cf0f423c6c091811b29a612dc077820315d20604988428f82ce0b6c073807d01b6408494e8f1a85130a0c3af828f18350a0ea6e8b9f182e2bc419281670506322c14793d5283e0a243d5826105961ce49bf428395e201f45cf8325066223dc63893ef01c21eb43d587d50fce07340e585db05ee0a0a147c2e50199061ea6e8187051e1d945d094d5169a4d24579428fa9ba2e7c5788b4b064a01f4925418784b25374aaa875f030e2dac5838aa117460cc458c8625068e48241478b5e830f061c0a74b1986622af61a59486830f537412c95550ebe061c87b93d12a4a2af458c8bb1064a18940d587e0aa4b0d3c198836711ee5494073955726ea556c3a4851129a6023c78c8f4704f63dbaaadc69f2ab6059c06d901eaab72abc570955984c251e2aabc74b0e8e534c04787231eda195c7b550f786a6054c1989486830f2bd460d8b4f064a06ac3128347030e1f8487b82e517c555565cf8c1715e22d2c1928f5d0fae474c9ea93ef1916554e19888f6aaa30c74140554f88ba13baaa6c6dd08ba129aaa5c69f0e490c4636e86e126c5035e22f80d7062213ba34bc5a90d2d495606f84ce8fe31b5c36787b70fe24952aa4c1ab06461e0a92ac261059a4952aa3c62d084955161938740a573153c95c554381b20a02aa0c7e50501081e166828082f31ed43dc87830fb6097c0bc8206aa7f497c36353f3a7e638620b8c33302e14ece00c8013276554f61998318aa7707fc3f955398afa1852a3cc32528f24452a9bc019002602a2a9ac017002202b214bc2cd052d54ce225903eaa631a9c63a536b89764daaa97c3250fe947e68fc8d6eaa5b09843d7552b8632059412f8a3b864a036c51d8d6eaa5300dc07147e9864a44548fc87e8aa4f1a6c22f826aaa431824a8e8746aa33099c15f54f788c21a7244cc34329961b6407b8898a6471cb4991872ea9eb01fc61c54f180fe2de2a76c0170012022aa74cc5d1bea3102a6dc017011551f6a3e8ba08f870c943e18c8a9bc30c946f054d1859a09f2141c7470d3e0a0a7eac325222a3f52a65c52129d90806100875aa987176c34f8740a96f1b2ca55c52f255d52661998ca0a92b07bc0d9863ea92353c44f35489869e0ba41b3548785ca0d9a47bc50f11ed51f63b28b9e884b0f242188424a8f30384a1747c381b61f0aa3ac6070e891e963d2889ca8bb00640058088830f01f40c3544f8a0637d2a12c5db270950862878748a82b47e4095486f86621d22101c5110e961d242fd860d10dd061e0c38202a81b167c2af54058d721d12a00c5db0e894fc600280ac840701f4194820302552dae5b5876d173d09be1a99498840709d41378202830f0c8c0c353d784c21ebc6a147f58fce1fd29e8c34706862c3a9cec7af02550a3e0d5807d0652073c14787d7098a474c9cb52098bb6179c3a58b78a327027c3e74a79a9861eaa136c1bf0fe5061e3d387ad0fe61f5417b826d0395) (ReplayFast.packedGroup 6 0x219467cc7090b6921de019952301d1177e33b839319f2190471a8d7507850dee2b3868b0df616d443291ff10ee0e041bd86ab0bbe331a37ece391bb21bf292ec1a10332375ca298db69aeb00cc70185670b2a1364273878108f638f437d85b510ca218c8ff8813108e013c6a8925d1ae933e633b8cf91c6955d639c8e4699f31d3c67c8e3a9fbb34bc705804b0ace3f72a29c735042a514a67cc6ff0b2a1cd4058863503ea169c67c88632aea36bc2b385b50cae19946df86171b5155d637f8595032e541c2da86572ae7375c30b8e38aad7331c30b8caaaa0f159c2b1956a99f3204c31d85951b6e01440be86d910d9326e01e817490f31ccc39890ef29161afa37ec3e519f119de1dd86fd0cee1cd46e085770e6a1ccc0ae8ccb10f2157c006908690f316743a78cd28dfb0eec66385770726138426c84e7196615acab99575199e21e42e2859d08f632fc2538cd308d21bf42458c6c90f3333c65985770e6a1ccc26c873109ce057443c8cd30b3a157c23d8cbf2a0e11a44e74879999e32cc3458879221a326a43cc6f7199e211c237880d10f2541c35555758aee1ccc39890ef1936522c65f86bf0e46046465755738aee1cd439984d90e6205743388ccb0e9e334c2ce855f2ae643bc941871d27561afaab9c731199e541c2e189f90e1632faab8c4eb09b2102c0f38408aadf0c54181816f02ea15f40f7556d8dee1bec6a18e0e8be7172432185f2aad7382c30b8dcaaad3329c0cb8caaa81b05742bb940caacf19d431a53ef8e6a1ccc1b993ee8bbf177c000885eaacb1cccab1c5ab0dd5558601e925caabf1ccca4b4d438e661cc46a1555d9c421bec7114d6ba47635aaa06c7350e660dcca06555b8072077c37946178cf61cd439881e10c2d15a62b4846907ba0dea930c58d0b1e36c22b2c5670aca383a6afcd5f07ba4982aabc48b0b2a1b6a949c71d252549c6286927109055556294834721e618b43dd94baaa8f037453c94688c4f028c31355438dca041a937c1df02ed21b62cc926e8c930f94014886d0c9105ae016816aa0af059c82b55338ec62db2a98c4691dc954960c88ebcaa3f139426b847aaa1f0d1404e851d19c553de2959320a9e3141c94f847aa9d3143423d54dd8022543aa6ac12d105a14da962c509258a14f2a69c3310e8d533628391d8a99732e496a813aa98b35bc96a8cd0a97b181c87b54b786624fa2a59c1670099523e2dd83bca90f0c94097548580ba490a24cc6cd0931512e12a944aa893140ca24541d8ec250725b5c33316d504de1a081369aff15cc6bf53b1864a4ec2134c26929ed128e03184a2a9070c4c06385db060207ba3f0c33f0fc14de62859378a8fb06740c79144a8e31b942535447865204c2a1ec3350631507e0d0819b1d65505e2d486f4a80b15fc1c854038676334209ec09d02795006a1c80b50172398a9fdc0bb1ca54fc6007800501114fbe2d6855ea7c73b2c9f18e7a9c83101472053eba1a2129a0dcc1b90bb149269248e7a901320244a64ef79dee065c75f53e3816a3992067c0cf01c94f860c78ebca7ab05749ea407180e20c6298cc4f910b5492e98c924aa7ab05840f553d18afa18729dcc5db018d4e1e05d8e64a6ff1b3c36c8c12980b12f425c8c04a6fb12f425c8c6ea693397c76280bb1db534f6194823f1a793ba67318ef307ca3ba298cd319032e068475c53199d82065476f53018a96156430e500f8afa403a208c54308214bbe9dc861ca2e345c48c152ab8f36358a720c57b1c814a4694892ab1d56064ca4752aba5220664a4752919d663b7c0c8948ea4973adc76681991d892a161248a84a49302e47774a85846e09045425225a26e46240c990f500663b7290ac33f263113de27b84f509e630da904c4b9098212f46364e37801e38da8efc6b3287946c62ad85490d8943de2879404a0af020c2f394851ac5414e1a28cd0a0130d948104c89824a32240a44ff582ee4dd494e840c9fc7136ca1280c69faf143c92787489fab036c39e4f55a4ca166c9484de1897603d4a628cd09b231a7caa143d78af20f5c30a429d86320a741114d5381ea4f0a6a1c5810d811e5e3cb953117451e5e3528796994332843868719201132867f8870b1fe92f4ea9b8bd30abd322e2468fe299130c64068c2b301a131c635480e11d25317602991de98373f640ba857d0e8d3066017927e982f001c9f84bdf800e00140554bd38b2e006c0544bb1a066414c0c9902096d7183c35b87469697439438a90e681a3034453bc69904d51f5ea8187ac8fa7149405095468f97143c90047c9864a1f2210cc219058d1f2627f92aa859715e436341a7a66a41f20c3c16704960b6c0d340cd819a2e7c125818716d6547c3b28ba3174252645bc843d29322de419788f7171e13eca7880dd018a1e5409641a380c2486a066c187019a0d5c124833d063a500c3b69249066623dc16b8c7106b6200c3cd9114819b03340d182cb24911f0e0c98ef08597061ca4c8bf1087a51c41928c9d00fe51ca106c3432995068e0c3832f0eca092c0d18ca1041a0b2c1978ca111ee092c07380db236254ca106c187065e068c650824b0eca0834165cc4305270c9403f843d28e63272106c187041a068a13fc3471fad083619788f7049e328407380db05b608341b28e891c5243548198f1b00fe0a4a106c32f049e0b6c17288f71942))))) (q (q (q (ReplayFast.packedGroup 6 0x18ee015804b0aca11041ef881b0b1a0f7435f86411bbe331c41881a1032e10646fb8dbf1fba4cb43c080250df63932025c02b0aca11041ee83df0d7e19040be957103c2390c6818dd92ab616046978e4d0c76012a35fc17d2ae201147218d030de647ac6ec4441805615940be957107261cc422080450d7e390c4228ddb0cc231241e087812ae921160228e43108a085c0584845a8a636ec2b58d2b23d6445c6ec881519fe47fc33b46bf82fa0e4c1e08033109205f422095710cc600ac42291eb1852376420c86bf19ad2116220802b0de7206c39a8315061618d405885a704451106015856502fa55c432088450de6079c0f08cff0882206c66b48318b1a34bc2c38d190b4e068464b8d1b265a1e048718d371a6a344437d9357009d206e443881b1f72329a40dc1971f7232aa40bcce9032e3392379c8450c8215940be95710d121bcc22088172ab63ee4649481799ae1bf464b44418ace163420c804b102e206c418886708821d9c2da46f38e62390c67f803903be376437985811a56391c20c873918592116320817d072602dc35f88451a551afe2b280b723a21afc8ff886510e5225610a85a70c7d21ce37b85650ace16346a188731f7233e466748738e1234d235fc58d0cb3159c70e45879a5634640cb8d14805705f4ab8802b0b0e392c0f381e11a0e02ec6f146559342170c3ae899a8b0f00ac665856507ba15ac2ed8655005605f4ab884eb09c2136427385871c8a1a0c7dc9235009620548ff86770dfa341a2c3c6410e6a1ccc0ae857710f210642c3465580560e4c0be85652ae21cd439984e109ce05740228e4b07ba195472285770cb2378c33089950abe16742dd8e4f188e1b342538c3a8cb3332c2bb8dd91a0e13ac27084d909ce3ee405b92348cab1594015817d2ae2011472583dd072616c432c8c2908320f042c3cfb91a6500ae0be85652ae2105c32a802b112a0114721864d185205f4ab885650726195420b802b112a01141e083df1a061bf48428586808b1cd43989538805705f4ab885650caa1afc2b281e70afa00ac1ef92ed192500ae2b281e702fa55c40f0839b0ace0e4c1e0802b06fe47fc022439b99fe02ec6ed402b8afa079c01580291936336a022c4170b2220541cd804508251afe0be95710aca19fc32ac4170e6a1ccc398815d0aee1afc2af898107ba0f7c43987350e6218544d78d030caa37646ef46bf8aee105c39a87330e6216842dc8615112a36fc88088150b0e47fc6ec8d0300520f7c1be837f0b7611942b686bf1c99161e18a830b044a161a44ac3dd0c8e30a22c3cdbf1bbe19540fd8b348acb05f4ab887350e661cc40ae8e010aca381c2bb85871c1618543358e0d082e199c439c895136d161e2b28e0702fa380439a85870c82191c6e08e0c8b0f05f47008c6d1c1a105c6368e0d0b22161c439881b073601144734c6d8aca381c2bb87330e6a166c2cb88e7882632ca2c3c5651c0e15dc0be8e012ae21cd4399815d10f20f846788dd91b96239c2c3859b0b4238346d785c925b5239e39a87330e62157c4db89af112b170c3ae89b290f330a44c086678b72157a2b2c17d1c02163443c8d1f0096206c43385651b96199c65941e18e6a1cc42be81e10c39199e48587811c16383c38493508acb06840cb86671bd232cc6d7878100ae4b642b28e112ada16d243cc5b102fa0e4c422cfb90781012e025841923c1202639987310d7e1c8c71281191bd91c4639a87330e6205742bb855f0b3a16e430a80248dfb077c08746778052239a30bc44f103e133a2efc5c3219911b62c0887883e7522c363417d8cee0e4c1e1878102fa19dc26c84e708f607cc43b8d551e9a04546bc41f382fa139c26c847b006616342b281f31c1e11b47a593351b0911b640a91ff112a21dc6ad41f38aca16340be84e709b211ec1c984e10e1e07cc077848d1e9612a440c881b1086219c2da846d0cca1cc46e58469261e31ba236c5650b1a05f47a5881b10ce16d427384d908f6185c43b8657022a35620f9c46d1fa205f4387856509ce136423d858d006605f439a85df1e9a35840cb81f310ee34ec9a091ff10ca16d44a6864123e636022efd3351ad911b67e8817d09ce136423d86fd0bbe11a42368d6d2ac235222efcfd10dfa13841c9817d09ce129c38784d908f600cc33b87110916177a388d3351b0d1bf6270839302fa139c253870f0b1a136423d8677091a3d2c40c88450dfa11a42ef46fd9c2236bc34582912aad177e3928c6c83e7359430b8d7c82fb177c0be86fd1aa237c471f87110332068465f8db71bae16ac30b926303e638e471d88091a4d354633b8e3490e319d4a2946fd8cee38d40be86fd0ace541c0d08de88dfb05f4438886523fe380c6f88e3d0b0243bc6a8802b06fe1bf40d08dd68dfb13ac27084d909ce185c37e48718b1a05f46f88e3d0b0221e437b85b50c82192c92e8e3a8c7715942c6881b10ce33e20bec5df0cee0e4c39984e109ce38d47018e3f0b1a55dc71e8d752ae605f46a88c9b0a861bac94086ec82fb0e4c39984e709c221c46db8051108e201c31d8813220221b4243888b0dde38ec143862d02f955ceabb8e3d09ce136423d8e031c6a159c37b95791aa2211c8ff88650b6a195c3329572aaf321dc1e155778e3e350a6bac6411c0638d42b384d909ce0f0c3c0847b1c7a21dc6a8884723fe) (ReplayFast.packedGroup 6 0x3934234804f02fa159c000842b2ae20f7c8e891ff10ca220c0ae87330e6a0dcc2d2855f0b02393402c85b50b1e36fc931804a862f0dcc000842b2ae21cd4399815d0afa07849f7855f0b4a378c0cb8dc283fb0dcc39a873302ba382c706857d0b4a157a0fdc001085655c40ae81fb1c1615f40f093ef1b96065c6d741fb8b1200043268567009e16d443291ff23a20164215957102ba077c0f3857d03c24fbc40b41dfa5f2340a027c373000210acab8873302ba1bdc23681df0e1e1c0c7268e51008a013c2d4936283bf0dcc39a84eb062e138426c815d1c7238f42be86fb0d2e38fa0bec4d909ce522c877847a82af011c000842b2ae2390c0f381e10735011e0ac8046809705749f78581262616b4908804b02ae1c3c8138c3482af375c0d08df08097138427393171929011e023837300021cd4399815d1986332c65985a50abe1604667804b02ae4d4443291ff0ad232fa0abccc30b1e162c6538cd300ca220496c943a80971c3c65f4047800217243238159198632cc2b1858907ba012c655804719264744403880b23fe21ac43285ef26a202dc64b8157194e084c692415799660da40ab877d0d4207cc6674047800232cc6ec8581199e011c65f404b8002056465983dd06d2330c2c486470c42176c2159571062a0c2c398822f03f61a0c5948c4900960894a1d805f25b207cc6698ccf06f61aa45bd415980664d0a025c22f0c420c5418582291a4a2ca40fe8586808f11042b4400180560004023804b02b2385a025d40d077632da023c17d0002012c32b85b10056011c0ef8e1f1bd606840cc854083bf0ec466581df2875011e1f183b11996077c655846f008d0f8e0f9804b0ac600ac65b8e2107c647fc4328e150e1e16d42c59261265a388a2a0cdcf10e236c20efc7350b4a559a0bec00102fa15042c4804b0c86158c2b2886523fe32ac659867703be324a2b2c04b0ac616d437b8d430e12333a2a0c02b0762150470a41df83be4a722a0c04b00561e041f18e21088347fc3878865129905f6000817d07621104659446f89c2139c8624441800205f402586430ac6176c32484411926546c66783690b1232fc234837b19a6065c8fe8ca6888308bc2d8943a83f707d40fd8d25194d0f8e0158dfd09b2139c3c08e21108e352c23d887682fb00ac02585631bfa192467981971b62421465b404b8056012c70d857d25da32da0b6c1971b61056e6e08e1e8097503402581598762330a025c15d00964fbc2be83b1198d012e02383b12ad5011e0cb83b1194d0006015815d2ae2384ca068e27000238ac2be81e127de374c0cb8db28003012c700802b1c265034713856703e638bc02380011bda0564716894d10ca47fc33b8cf703be06846e94159800237b40158e13281a05f471340018056384ca068e2703e638bc023804b037a38042b3816d1b664c4c0329317050e0aac6b88e310d16162c0008e2d1102374c32d85b510c621f436d848f1c4900062c5868b0ace0da42e48643129a219443187590eae21a48ff885f10fa17cc2f881590002056c36d83d907c61cfc426838082db00ac70981f31c5e012c700844102da4d0c65d4441a81a389c2c781570ace0da41b9873509d61ccc18b84e109b2057434b8c9b0abe38c46a685a50d16211c8ea8e2c83e71ccc398858121de07ca025d571253a33dc0278e2b009649ec717417d834206646e98cbb24c636ca027c7350e624f42025ce0107ca1ce434f8e0109b21cc42738e2508f611a461b40478e1e3892015c17d2ae200ac220804f008e4a7467b404782fa55c42b2802b008e389c0258441009e38ac2c6836b2396159c33b91ff10ca48cc1f28e2f09b21cc42738d4d090611bc5638983186e17842a085e50d4216d2220c1e703c232ec019956e809f06f42b2817d0056011c71385671c56013c71685c90c86110467b83e5107a19da220c02b02fa011c713803903be374c0cb8cbb258e36ca027c02b02fa38ac2b280471c4e012c71785670b1a110467b81df1ba606840cb865b197637b46d9932d0b4e38c487186fb1ae216d495a804e888300ac0be80471c4e1cd418a830309c20c2c03c81ef112a36cc0cc8cbb1bda00cc7dc933502924a9a025c7811975011e015817d0aee011c8778d4d29162022023c5770e6a1ccc0ae80470b4236542af4047805605f471795710aee011c2208e2d03c2374c2ed8565062a0c2c26c84e71b6608940fd910d1a9a120c237890f0e9e1c42023c577005615940be8735062a1ccc18584d909ce0574715804b1c5a16442e480470abe16742d08e311b66165c67b927303be374c11281fb19763ee43c0910d1a4638bc6a68483083a345a2cbc1570ad60dac33b880710261df4369886c808f00ac0be8e2b009638b42e485650ad615dcab8800d008e06f42cb8dd919ee0f9433b89811016188ca194597805605f4715800d008e0c541818596809700ac0be8e2b0aee1cd418a8733060605742cd855f001a011c02586730b2f07bc015856502fa136439884e7221a546c6a684831c5e11bc39c89ce80971cd46e0402b8aca05f4ab887350e660574015804b0aee166c2cb855f001a011c2208635062a0c0c398867303de18ec1ee86548c774be466344418e6a1cc433586148097159422083dd07be012c72181e719fd012e025802b0aca11041ef881b0c76079c67480b919ad)) (q (ReplayFast.packedGroup 6 0x1fae28d86488fbb1d9c1cd47cb8a3214da3e0c0dd1e411df600081ea8eb3036403c812c8eaf007c18b876b132a1cfe06e94488e23000418a8303049e07aa37ec33106cd1bee07a8fc288df093c23746f389f2192236dc0db04c228ec80a818f2025163e21f858e8d7f51a406e92228d434aac42a4697866618ec30487cb23611a2e19992008cef0d5c83b4667897a14dc41694688cc3248c6b188da8c9314dc41693b08c4f0b4c0b385f184c228ea1bac0db023d04f63d9813c863f170c174401f926a189c06685f106ea0dc400f832512da0cf416c831f10061e6c0958c9d00f235dc4c7464781c6120a31dc3330c121d1a2adc33325f913b628884ec8aaf445441c8474863f007c4b6835b045e007c4b68627019a155c2a88549001a156c00d823b063e244c98281af29320ccc304808b03dd189e00f896d126a0b5c4f58549002a00342ad80670c4e279436082ed0d4a3b92313c015001a019c06685ef8b861f022d9c803063d0dde0d580a30fb908e61b28ea8846b10bc9b4401f8be2155c2a88549003e0054006855b0c8e244c11a862706ee276c2d982e501c606244a88239299116ce1bb86270c8e244c31d89e50ab615242a8855713b617c42e282390b66410a1bbc01f001a038c2f78627046a191c49a837712a209843244377926a17c42a88549002a00341728175031227941bb8661208e40e40c7902e8cc315242ad86c10d8a196e28786558c124e12324c627046a0b243238913126a0c942f88551002a1924140827d06ee2794172818912a205ec818819d0b8640da324c2350c8e244c49a8549001a1fac8e9865513ca0b940ba89510c920cfc0d4952e8cab1f9c44687eb23a624d42f883770caa32e46b789eb09e24e1232ac5ef126a0c942ed860913d614143a046498bde0cbc3138935064a17c40f581e90c1201e44f58505026517be31386470c910dde1b883770d3e1a9435389eb0bde26f2326c7f504f919262a4800d02e623cc48989350be2007c0b3823101c6407a313c365046b033411a822f0c9227ac3238913126a0c942f88255296e23cc4c78f5d00fa140c9b842358c9227ac1988647122624d419285f1046a0334304938509e2196c09742358c9227ac1988647122623cc326855b0a9215442ab89db046a0d9c4d5834f0c4e2312326c647122606ac32489eb066224d419294b706ce263c19a834b1ac654b44a846498c8e244c2f8875d13ca192465c87a70f66195417d864c8cb71e9c3d9865586ce0d3c13f88c48c93192412a80cc8c9323cc03e8647122606ac1178505126a0c942f881330f5a1f540b381ca8c8f0d3432386490c9b24d419285f10a92007c006864d06ce0cc419789eb11e605cca868505197201f43d8889101c63c6c78c8f1504ee07143a0464d8be215442a48015001a0b9431d806702ea4b3c7428e87031e3a0a324c2530199191e4f286470eba27aa323c331126a17c42a4801f001a006c0ba89df296e094c4c7864311e602440b3808301c63c52321c6091b6918ee00f800d01c517ce07990168be3036c49a45ef8a1e120a2f0c50f08f9172611b89188b6b0d2c15e45978b861a222c8c42510521e9a2c7c435135d0a8e06e94d483f707ec151458b8f623332276c37506e24e3a151c4ed0aca142c151830127724802151c731054515ae12791fa89db161c276856586e60dc42b583be89db155c2a484ed08861852276c5570aa218d400a800d0b160a8c09291f509da110c93e83bb0b1e2654465807f0aca33522c7c6451991162e22183bb0b1626bc3af89b68b17155c2a886350b1627d42c7876312e9163e4ca8015001a006c0a580ab1196022c04f807f19ad162e3118cca8b0f0dc41b983c30ad7005400680668ad314ac25345678d8e1cba2b2c09f135d158e0ce818f2291062e0c5915c8a8314ac254446f869a499a236c50b088314ac29e43e389263cea1cdc76113f10dee3b5876113e90c5e4e1876b13790a8e1ba83770a7614e427741fd813e420a0fdc373002a00341b8844900ce0efa0f9c07f256d07863d5883708e5077e4cd842d136506860179274831745ac249909a82fb162c2b38703031505b6151932a82b717342e8822882af150c2a68618809f142c437404b98f21d8c60440478dc2129a022c4a90ddd00ae21a8c2a8003160c000842b2ae200ac39a873302ba011c2bb940d1bfa32dc02580451c360f740278e1f10f23ee40ab404f8e6a1ccc2cd855f132a1cc432a4045805650346fe8577000210acab887350e661cc40ae81e7008a33cc1ef86550ccd012e0158047281a012c6e78001085655c43208661008a386a025c0470056503465b91a9037a37f42bb8001085655c439a815d03c2376470d8cf30ad60f7433b880b10d6012c320864702b5012e39a873325e6387c2cd8673132a157a023c02b008e32dc70b8033009e33cc033802b0096386c02b926102f9013e027816c82fb00040158dfd23a247fc432935103e61c24710416d8056385c6e78fd102d9055e20d8d20809700ac6fe8567000210acab881e703c201146798dcf0c8247448ff8865016a34840b688871c3e16242da81a11bd607cc996955c808f0004215957102ba011c0ab804b198e15f40f093ef2ad1012e02c81fb062e012c0ef404f800210acab886fc809707ec0fe83171c720574399873506e6392c2d2855f0b02) (q (ReplayFast.packedGroup 6 0x51c0a8891d05a6007400580e306aa240c19b832102be05040a181f712520374a369033202e3ebc3d3828d2a7507de47b81c38ec624fa0e0c14d02a3051c169801d04ea057c0b0801302c6054418c834f069a041c456890301e605ec847415182a21cc44ca893e82a3004c00e8107115a03cc6b4414781b6007400580e305a6058413a81631a8e0c6419a815f20660574810832504c2154c2ae8147038205443f48cb90ec21e9c3d587b30fe61f9c36b82810d3e070c45e88c3299a1bd439441c382be07dc81941c185a6007400580e301b60574810815f2066058413a81631a8e0c640a38335064a098447b81c10d3e1d24278850b1ade1e9c3d988930fda1fcc36b81c303ef0d3c1aa8143120e07fc7d741c3866a057c8198013003a041c45988c3202e0d3428d8291040222aa0e0c32501b6098414094790fc625843d9834f0dae22f20a8c013003a25ec1a781070be623420a3c335064a036c130816102ba1d8c3b7876d028e1e9c3f188011ade04acaa8835b09e201e434f822f03861d240f488fe828f1d8c1ab8335064a036c13087b30fe61b5c0a387ab0f361f9c401955106b61a7c0fb81c10e92142c0a88355122107064688355122d051e19280db1ade445409584f10a0607040a388f724022614476860b137d051e46889e7133a27cc0a38d08932b052c145c76112610a0e16682d1123909d60058013003a04940718283020e265413a88ad01e6359c69c81191ae509d600e8013024a0a0c0838d2d02be05744cd82751aba0a2c6c4499b9a820a2c69c4995803a004c0928283020e002c071891b01b6351469c81171a9d0a0e184812502be004c00e81630505190e1288642931f22b404e8902930723e44c0c8d90d4a23fa4bac0db11b10a0e15e8283057d25b649f82d912f5254617d82bc929b01f447c429784c20a5a49dc4d70bb124d621793029247167c98a4919a87250049fd8e7892273a7474581131db521a611488690445243e31e94d89107157c441859b077918f6007800501150b3e07c82cf0da20d0431e49018a0e0e1490584e508f916462c88c9c91fb410480a848d207923ce2b9920691cf117c07e84aa918b133c4628cd091b711fc67a847a9197142c295853d0d720dec1d493208aaf13fc0708556892f03d424b48c5906e1eda44ac58d25810036036803700192236199817116d648042fe855e910b168c90085cd01d9220e2e685a50abd220605e8795026121f62e187248c5f14ac317400d801a466a43cc00d1fad21de00691de81f7003407d4311801a0c42101c00d040521ce006933290e30034808486f801a4ce2435c00d1a1521a60068cde8537003414d4867801a4d8a432c00d1b4d218e0068dc6909b00349d74847801a4e922fbc00d0bed21160069276907b00349364831801a493a076c00d01d9157e006855e80430034010482d8cf24c7240dc81b200e10648d1481b882e106c7fd4817806e4a523fac001102e1fd46c948178002067c0cc8d8a808b1384273955f0089202e39984d90e62139c360861f0afe11f23fac19f032636b213cc0010fea364c6d182791a7d1fd66fd827704f6351a324c0010c92363c67481c91bbd1f762d0928a8efb00040ce81971b151d5e0ce818f1b751a5e13d8cda8cc3000465181c5198d192600086610c92367a330c1c50386340a324c1c719c1163e0c78ca68acb1594316862316891596598862518ad15462ce86ea89db150c375437b88ae11ea096c0dd02590dce7f1831886b3059c0e64317801a0d6401341fb80124a8a0aac6912a31007e00f81551f1a0f747bf415587c20f948cb401fa35a3e6c1ef9198800705542b7802d000500360fd815306e6003427681fb003e0dec3be9553293213e43ab83170f3612f442a85498a3614da1b9c00d03f6163c00f401b8496030a00ac34d049e47c2006c00d0a9215940ba801500ce1544276832f04aa2af4324921d03f6007c00d85c328960dcca31464989da0cbc55e801b0aa20d349bd456583f6007c3ee869709db205c00a800d09da07ec4058817296e0cc43fa81fb003e1594215880b102e52dc27c881b0a6e21543cd86490cc1206e28d801e8feb007c26084bd13921fd42879390902f07ec00f877d03f6007c27c880b0aca10acaa98317097a1dac3f5893a9017159421581fb003e202c480880989f22022405c1fb0ec2007a404d39700fa1f5a403c34919a11f7e1208ce284572214115819b033a063c89c422b8456064489647c1869253023bec7670ed627c22f7c3150ef9177e02693e11d91161e1b292908737063c0ce8ec086e30c0c18a800103d108ae893819322a5006e00d81fb003d077e22780dd04561fe200dd0770a62053c3b381df0b0e0dc4a2d800d00360494045839b0e6217bc40387df0a1e51642ef91cd0f8227222efc5870bbe516a403c4d3270a176c2ef87f5933623f46cb89b28bdf516c304938509a617ba1cdc5df073517be2c3945b0e621f7c28785ef0cd643322f7c3310b0e14c4a2d94d30bde0954a2a86890e461a5a2f7c5870a62516c2f794550d121c8c8d845efa8b6152400a800d0ce6019c440836502e64a420efc58706e2516c3b385df03bd172603f82a3897a0a8a2c3d45b0ce2161a276c0670bdd0e0e12081671e8d0dce3b085c886e3516c222945b06e60054006837109da1d9c1cd85c30705) (ReplayFast.packedGroup 6 0x517401341c58a9615740ae86c10db6071c0e481c50e1a3d220e4c5db02ba1c348aa41c782ba07240e390dd0e1b1ce438689f68db71b6c0e481c721d51b6e7ac81c51edd191e460864706c2258436d854b0aba1b040af815d130609e24b0c361028e1b6c494c8ff120f1d8447746db8016006448380890db5241e0ae81c9038e3aa236dc15f02ba39740e28eab032a3d12323c16102c61b6c18c44e5920e27dc49f86a713951026005801d0a1a0e1420484e50c8d241e48389290d4624f24a9c1971d6509e675a82791da524de1cd9462925b434c0cb911a920f1a9435489c49183031c8f288c10fd2007400580e302be057412089751d06063c74248c18fd20d840af815d116f3b1475481911d6d1fa6005801300cd1b6e005801300320224013463982c2058c19793d527720c622dac93713da1a944f9428393c224c435289e684f3063c7614275865e002c0b0815d0032095431c93d483871d8c141416b838625ea0a8c00b003a038a0a3c1510a96002c0b0801d0aba058c0b5814b01c6051c36385b506ca0d8c1af8275063209e4494893f115a0d2429480dd299603bc079892d123516d60a3801d001605ac071815f002605742da892901ba1b6c0338e891d06064474246db8016004c1ae836100ce1b6a2dac01d001605ac07180130b6a0d741b0806701b61b6e0af816102c605741cf83191956163c69f45b5803a002c071800b0026019c06d815f02ba0b6c755903b031e40ca0a3c01d001605ac071814b02a2057c00981630fd2042445b890711a2230428281470db622c417285b48db7057c16680f70db5051e1b28363125a051c45849258a0a0d24a624907803a004c0a587e9021215642a9800b003202ac9088067124a0d741b0836505ca4ecc31f8943120e03cc4a984430116009c64f91e492a70efc48c83852a29250e2249112924b002c009801d02960424033892d0aa6157437a949b124924b60af81630b69249648380f3059a3a6a483c9570ebe254a45bc01d00261fa4084800b003222b449680f50156249404f80671cdd1fa6283852b08ae1fa429e83a908f91fa62958013003a4c84aa1862e8f7f50bc65c433b8db20a5a0b5c151029a14b40b5896d12f60c8419e8d9d10061e6c9f2899d1a120a0e3b689f282d705ac3b189610a0e0534296853d0892070e3af897082d705440e1814d02d60a0c19d8763127e25b44eb83250be712dc35f428382a2070c0a6816b0ec605440e1814d02d624fc4b68957064a51b419b879b100636720b5c465123a25ec0b584ff0d521eac41b84cf12ca0cec4a1828304c21fa219dc15f02c60d4c08186e5058d070e0a880df038624720a8c1510016007407185f3026a0cec3df80db116d22f616d8fd4916f1cc40b081630a7e22dc66c814d06620c641a5835d028e251a45bc07d00fe23b4a4c89848f7f0c9409a873102c2058c07094690f7e1e9c6a7814d0f660cc418c834b06ba0d340a3827f12091efe29f81350a161cc4a3484b70f4e1ecc0a683311aae22dc295853d029a15642a5816102ba110c224861903d21efc1af827523c922de09a81610026058c00c80ab134a027c70c8d0d28790cee28586b908fe0cec94f481386320d7c0f443fdaaa6053219dc3fd067517ce00e800b01c6054416d853f0a1617cc06d8f1b00fa01fc45b94991026229245bc8b711c6052c9a589590eda26422f9c5f3117a0cee28586b908fe0cec26e88c7889214f245ec5f30a7e0c94398816102c6057445e807d00fe22dc4718985024a0ccc88a831903d21e6c0a58335045e200c1ad8958917b002c00980670a7e036c72a45f38a7e142ca4c81ff0be6204e29687e3888614f21fed0f70d720ff424045f3914a231c06d807d048e4a9c78c453f8016006404494992a290cee2ac854b11ee43dc199861883ff142c68484470c0e4d7a0f1c53f03c644220e0c0ef2a1505ae88a896082a305ac0a882c902be058c0ff86e5057e50440e088ac83ff0b2448d814706620a0a0e0c16b02a20b2417d833503821e9c3d9881302be4c44077951682a324b40ff8151125205ac16488ad067607043d387b31baa246c1a490830be60d444c741c182a224a40b582c90e6205840b187e30632070448e834b1027051c48d47e382d60b2413a41c19a024f940e0433b89fe0bec199833111b2247419d85f30f6a1e6c9cb45f38a46057c0b18dd502764f7448d415182d60b24005801d01c605420b5c1ff115a05ac49680f5003a004c084800b0ade1ae449480e9096e037480d416b83fe002c00e856f02d61ae4074416b8a16080449481ff01ba05ac2f9949906661efe005816102ba00640a6808b06ca07a22f9c0dd0e62002c00c88d9029a022403e835d066233648f2456f809e0532100c6b923b107fe285852d0296247429e84490eda24da0e0c8d9293224820b5d05102be40cc0ae90211a8a142c0e092010016054449487310ab2152c00c84b7125a14ac29e844908860e4430c83d3209606f4277856f02d61efc409886d209a12740fbc3af0e590706005801d02ba0c6c199833111b22474071815112520374a3690210f36200c0e0874320aa071419e835a8383007400580e302a224a406e90590a16414439784b708d224b4825852b076a14f20a8c50b0d721204397847f076a4a7a0a3c275028e054448e81c123ca1cc40e141c18382)))) (q (q (ReplayFast.packedGroup 6 0x137492c940929f1230628786b921ee18042fa87490e4a0bf42db91070abd22c62e0913a915b14041e484d0915714b40a648a584a2478a44fc443293d04360048005021921be0f6858308191ffe1a8830d04ce21a224cc5210931102621a8408825b13fc09647fd8a0e1102100c50f04011fc629788e68fdf0cbca2f437b8a0e0dea3e5c57325251f0629481388c930c1c32445ef8aee4bb2181c3030bdd1e0e0af93ee8efb17fc6f2470d8002368236dc00119451b560008ce084130d0c104469d8d9e1b5214ec35105391a5e198937885ab0b549b54661868e4772324c31510dd190e133869c8c73349416145b588b611f20e1c7312a7905ae0e1816a8b0f057c0ae853f9d56063c75c44e58c7200720ffc3330c85058e0b181fe881308cc050931886e70c9464e41ff83fe054a167c2eb25210a467b3865d1ed907fe148814702c625dc0ff876512e1058e29f873102c2058c19882cf06be0dca0ffc53f0e62002c0b0801302c610240ff814b0662355c167883b2a6e19ec1af806719220c62204c53f081207fe148853f03fe25649a588df123a2574224843102ba52ca204c365059d0a460a387ff0521100648a827f11990a46148934b06ae14fc0a3815d0ed2253447c893d02ce0bb47a44291828e0a4219ac0db1e350c269f693e4859f05840ae833103d20072148c7690eda27b2145c1c513cd0a0e06d82db254109ce197815f002a093c1a693d50c720e6436d427182be05742c3426da70614f20fcc1f10cf607a20e4c07d00fe238a0e3c44f0aad07160a381518ed21d8c4fb41378326329a088c51128e903ae3b0897a815301f40954091886a1f2a00ec151069a0d2c2a5855d02ba024400e873701521b0407588dd12362414118816721d503ae2a5855d003a1cdc05486c102a20d2c2a986ed01220d340ae80eb11aa240c48a81670d9e4492075c54b0aba1cdc360815f02f644bc8a782310d9e23e2054c01d028e241c00e814702a20d340758111028e0074054828a8223051c00e8151069603e63b0894e81d71d84488401d82a20d3c00e834d11562294456834b116202a60af815d046205ec0b390c8803b02440a8834d003a03e446a401d803a002c009806702be50fa00ec0eb02a20d340098019069e02a41a5800b003a057446e8957123606ac1199553064602743e08fcb01d209c47d640eb803a05441a58013069e041c1a6801901520cd42a9855d0dda03ac46e8955123608cc04e82df06ba3f82075c15f013a044411980eb11b104467ef8fed05223eea07cc34b069a2414481834f0026007408380f301f21ed4a8540f986960d3448282cd04c20c8c19a87e50f06360c1ae909481d71fc447c409182a20d341a5834f066a024407588ff127e23444ab8137122d03ae3b080f9028e05441a6834b069e0cd447788c3129e244409b8930812303e40a3869f02a20d341a5833505f6554c3a48511012223bc4a78911126226e44c5826103560c8c3d792ac81231a7c07c800b0032054417d87490a220244aa9834d06960d3c19a8111003a002c075851b038a22b44818d991241071619181c5121a251c4c281ab27ad0716191815d038a24144a281ab255a020c07087a704e63c520e2c32302ba09840e28909222a038404187a71e2a09b478c41c584c20c8c0d587f30f4e4452088c151069a0d3c46c88a511aa23b4a40911481f31a7c07c804f022223e43b388ee822303e40a8834b069a0d3c19a8111127a23344aa8915026f0984aa487b504fd044634f804f05f61d9c34f89310d4e50844dc40f98d3e05441a6834b069e0cd44c184e5038a4c0407c89f7127e23444ab891704c255243f78767059e0a0c18489d681f307141a5834d069e1d740e381c909ca15742a986ed0d3e0cd40af8013003a24f448a82612a921ed43b08283061204444e980f90db204dc84981f9213d0c26286830b0612115c1bd852b080107160e285b50ebe1d944fb41c5869e0d2c1a68335038907264aa86a51235071e46686a5115907160e384e50a0e07120e3c4e50d3e071c2228408838f071c22481c585061d840e241c78aba154c37681c7039217b4012864912aa1b644e9876108820a0a324c6a50d9e246a0e4c1c91241071e4fb893f11a2255c48b83230a52098436781ab0ffa227c64c875a838b1d9c4fb4151838e0714330800b0032054404486490bb61c3434b875d12791a5e0ae807d27a61a5c670470d8e6224fc03e80db19b5071e0e28731038e19860e28731028e24a40e280130e1a176c32492f90cc232aa386c1c5028e1df436d87210e1a1cc40ae88f513ce24fc3b5874f02ce23044f948f5838a051c3be86db0e421c342ac85530a9615740ae87610ebe1d3c49889db02ce23066cf866b1b411df60e2875786060d9a386c15f02ba379c6d2818f1b891b6e0af815d0db6376c6c781931b511b6e0af815d0efa1d5c6cd41c791fe1d7447c41c5801605840098163003207141988319018e009c2ed874b012107160e281610026058c1b081c6838b071438688f511fe1b6c47c81470eea23ba36dc54b0aba1bdc4c086c10db51c36386854b0aba170c36088f913061b6a386c15f02ba08aa36dc8d902a225d4323c2df20b1071632388c102be05740e2822a83931a944cb41c58bb651740e283b90776170c20681c913e6179c4ce41c98bda17944c841c78632) (q (ReplayFast.packedGroup 6 0xdb468787a70ff2149445d412f86d625f44af852506d20dbc1b685050ff22084097895b086210a2097c50506de0db43fc87a707aa0cb42828cbd025e01e406c80dd10e510a603f83e886d70f9c1b581c1116a14b41f5c50b0a790dae0e083691aae052c2ed88bb06d64d2ca5b88a71172020421883eb104e1ec46b1436b8296070445d88c9086e052c0e088c906d60db42928623083e20ac3cd8765119e554c4579115117d0f9e0e0842b088611241f384951aae176c0a588b911761494214449586d60db44ad895f12e61494311841f0f2e20aa1f3c36906d60db424a897d12b6257c1f38972892b0dbc1b5836d092a154c4cf89930a4a188c20f85051df5154e0a5836906d60db446988c907cf14042f186230a4a0f9c947841e892b26d43af89ac83e70da41b693e50a0607ca0e0c7fb0a520dac1b681c10856110c441897e8383070428587fb0a7a14ac2a98495105e262224ac5530382142c29e852b026a20bc4d38879092920be2948349105d1256294834906d60db404f8e190f721edc3c58789084210dc4e884b70929154e0e0850b0a7a14ac26f84dd0ff6154a435d3f1273d154e2948349026a0dac1b68877013e38643dc87b70f161e24210843710d626244c38553092a554c25d899890d721ac4e08879a96e053243bc97f134621aea4c94f910a24962417ccd1096e21da2a9c52906de0dac4c4895b130e03d443c876d093626644c986cb0aa51fee0e0850b0ff6112429e852b105e027c4d38529069203d42818884905f14a484187b50f2f140c3cb47fb87aa14a41b5836d10d6230441787fa9183027c3fdc7fb135922ce86b83e88ff714a40e0836906de0db43b6876512be26c402795530d3e249c4d180df09f64642214c36f06da140c03f90d8838310a40e0842b088614a43fd41c1838222cc07a852908520dbc1b685050ff21e9c6b7892e916714a41a484290a0a22123dec05925f10706295853d09e213543fe8429038214a43de875d138d1ef61b7836d0ff21e9c68741c18a5610a41b7836d0a521fe426887a70f7a495c45986e5038212aa459cd0f129122161b7836d09a21ef409d44298852276429588850a7a1ff4284888d939a267c06e84f106d20db403f94490f5a20941f48431136922161b5836d085626d42938883813e20be210882f0f7a420a214c0f50a460dbc1b5836d069233443dc87b70f161e2424d874f136a027c21448798a46500c25d88778f6e1e2424a487392c624044ad486b90d610c421b899290d725fc21e89ac90cf14243f147fb8a0a0dbc1b684d10ff61ec43c58867288225fa433c36b06da027c210449586de0dac07a849490cb14bc990486385b6048a426c84d01420274530484d966a027c50e4805a7fa1dbc9fe87611009211e2b1892c90630adc0a448058ece30823fac1af05fa09940f588a5007200823f4c1af04a2547214bcd6f28460a5a3cbc36d06de1fda2fdc5fb01f11c362e18445078d03963cb8ba118e61aa46464037806e536c07246d58c1615aa31bc1ab04661e3a2fbc6090d09161eaa980e68abf123c24590a28abb3b740c88eb0860b0c148f34559a14642b424590a6840715e42e780f88017002c101455380162302006c00b0019152e005888289cb002c44244d980162232200c00b10f10dde005887681f7002c07d431180160c4215bc00b10e50a2e005886a84eb002c4334273801621920b1c00b10c50586005884c82bf002c423415d801617da0a8c00b1009051e005883081db002c07640f98016157a010c00b0041007615b8748802718b41bb400b82c60544005801d002609d426c40138016054400e8013028e09cc11b88ec8027002c0a8801d0aa6152c0af815d051608ac009814704ea1712009c28b001605440b0801325f2161c00e832f06ce0d2c16980f912ad0a2e00581510fd232ac1ae84e4833706540cd8ea684e3045408c9094838b045474c416b8a5648420b0c00b02c20574985801c81d70b5c69e40198a563422005c0eb0032002c1298163038a1002075c16b0032002c128825311be257407589691b9a1e9c3d687b3104a07f46ff88b312b207262968d0881d70064005825302c603aa0b5c0190016058c129897b01d60a2a005c1c9019a058c0b585530a96002c00982708033154c2a5800b002600642ac855d019a09c603381470b8a09c22aec0190393058c0e445598032096a26cc1c90199006600c825502c6054620080eb09b225ec0a3815089b31d8c145440181d652420e4c7610ed627ca00cc16304ae0d8c476835f0ab2154c00580190112072431b84d923ca100447f89f300fa189468344018392100226cc1630a9615640e4800b003202242a9855d024a2f4c4688401880208163b080cc8393002c12b836306be0d940af801302ba07248f2806719dd072612b800b003202241af836309b2058c1b288ed0ab2154c0af801309d602b431f82050cf219f420781c919ca1b540c88cec840b1fd43868dbb040a34aa26cc4d909b64792200c2570296051c3ae88f9259a1002476c9170ec21d7448881471229234648b88ff11a201f404e8cd482a305443ae897691cf141c463470d8e1a37e40c88dc291c70d540e140eb8ede03aa2c3c5871d8923760bb803d0901236698993ea84070cc410148d58d0e173434442b5856a0abc18c48cd8dbe099c16048c389be) (ReplayFast.packedGroup 6 0xf9a1b6c44702960cb441c8d0906da222484187b50f36373468788c315bd0db650c8a5d14120db40d58dcd274e082a470c75d15d90f9e19782550c161a14344859b11ca18fc44485d5210607bc1f387b49073095441c487782d220bc284832d0296110c29e88770ebe315c0fe87b50f36343c4618c6a905f20bc4708169105e51043d3814b11ca23be3d981fd0eba3162476c5db018e15c419787ef035e0fc400a85f90b42453407c873302d923963ae8a7291c31d7461e48d38eba2d1a455c09d046e2202417c1690a0a20bc0a58b7714a635bc3d387b303fa3092417c8ab02d220bca2087a70f5a052c3d987d511a623840fe8ad5035a0904a5f48e18402237636b81fd1791234ea2087ad104a234c5048dff14b9234e51494410f5a209403f82530a0a0cbc3f781af04020b2451c8261147605940f58a5d0bb637d2417c505105e2c940a58a53013a420c3da879b1ade2dda417d4410f4e1ecc0a5882f11a50806197820091a751043d3882914321f4c52e48ab9156234c45788dd288201fc3d387b30ebe29c4a8586d717b20b943f7861b011e2bac2f688df9ef2045c7cd48d3915e21dc3af88d3168923763af8c3a91a709fc3af87b506d630ea468c0db01ba2e32467c4fd0d525512465c25311930cbc30581af0daa4f3434448af829605a22d8c1690b6222bc5f78509088e154a460c35502911e563ca80be915f51043d6882500fe14144578b170eba304c4608abb1bfe2fea460c25117f637d42ed88bf8892165a457cbfb014201fc2188237115d22ee1a080f311730374a6548afa39e32f2455c75f0eba320a444c09d013e2cc2441d083237202fa42ec85d210521de3af8a70903f0ef43e6c5a91c6516c63af8c10834b0e143864169834a32040b48763181d06963b081690ede30520b4c169019a05a40d28c8104a614145cb8d6f0f5a20943ae8c7f0b620cbc0d787ef157a31541648bd704c228ec0b281eb03d2176c30580791bea30e22d8cb9704a62ba42d88ae906c2090440f45b184a62af43138bd6834b05a46408b43019a2e5c2828d6f0eba31fc3d587e70f5a1f343d387ed0fb2036c196887715d20cbc12a8abd28aa2f5c164823702f6098490a81a505021b2c2d8954a90ef08cc0d5820b18a921ce22283850d0e1a763198e3282d31d840b444718ece30f2104c43f087630ea0d6c167170505a643b81690412094c27c8b9d27621eb44128471035a0cbc0d787ef157a316c1648bdd04c228ec0b281eb03d2176c30580791af630fa104c43518b506b6577807d173a1f5c9d84169829e04bc2388b490c8227541a784f910e60cbc12a8367157a0b245ce8bdd046e4ec40bd82610f4e1eb41048a3b0fda1f340d68169242a1a740d248778ed63212439cb4915de102462d48398c16494a419c09d068a08dc671482f84fe07f4598481f972e455c57445118ed61d8464244d181e62f6a238c7670ec2321a217ca730d9e28e21b7c23704822a321b6ca09046628621b4c2750fe903fe07f87408147146c21683c921e6028c31692f482df05bc93d88dc8403095455e412f825e13e41b6836f040220e428d87f9106610bc3d8851109a220bca5b899906d2358c47d86550c76143c34f89c708e214d440f48398ece04ba417c20110ee04ba200c331080120ae2df86888a2304bc3b78201105604ba100c20109a304bc3b0842f0f6204bc9d88940840308043d8842f825e13e41b7836d0a361342100c2012aa604bc217876b138252dc4c38373125510be88a812f0ed624e40978201097a52dc09784f906da0dbc28d87f910664eb442a83690a6e11c434f863b085e4e5c472442f887604ba100c511025e13e41b7836d0a361d8443987f912fa1e9c100882f12c6220c217482f8a1e52f42ad895b1ac62382217c42f025d080609784f906da0dbc3fc87a70402258c417842f81ba10ba100c12f09f2080448f80d9290d20be444812e8c9f099c32745118ede04ba1f7c6e10dba03e2097c82f025e22bc4f1883912d60dbc1b687630eda27a44ee8511131a140c3fc87a7104220cc4998503025e0fbc478855b0c76143c34f88ab13750fbe281812f06d20db404192ad07de26ec45ac5db21ed1446097883912d61db44ee876313d220bc45789e306de0db4a5e85110c0e26ec3a284ff12661a7c3fc88b4915f04bc41c876912d520e609788b9137622bc282850313d220e44c648af86da0dbc41787f90f4e04bc457482f825e20ba45cc12f06de0db427f8933222a1e9c41787f8916b20cc45548af9ade24ca455c36906de038423b48a78a5e05840a4488d836606c492d48738ede21ca444c4bd12c52216a8f840a9107259c259896290ef1d9c3b589ee90e71dac4b94839aaa652dc4f1876513b920be29289a8885f0da41b7836d09e610ba415c76712f1207e1b4836f06da01fc45947fb8a564aba3cbc8cb0d72236a217c81f08e510a609a888883e710bc20f41c186420b643d48d6e825f07042248429025e10ac22181f3132510a63b6812e838310a4097835703821e5c469850b0aa51e5e29683eb0a5a10a429e85090a0e22322a9c8ab0a791256353855688531d8c09743e78f364cea1eac83928d10dae3cd9440825f0f9c0e0836b025e0f540a588d287ab052c0e083d5117e141c29e832d0a0a0dbc1b685150ff21e9c461944111710f560e0850506de))) (q (ReplayFast.packedGroup 6 0x26ae7658ec502323a1a4d4c5431f912696137814e934313a44c54953827e053a395d0f914ee1caa299d20f03d913de40780af0b86190437b848709ee25944d089a708560ec41db8533133e254c28e88fb10db1d845854533846e14cc8ae91592256459c43692b5112914ce11b84bd0a6626944198fdf02f628da4d3c68711aa18fa4d0c9a1085622a44d28ef71d95269625e8533133e20cc4d1c0a114b5268634489191c820f1a4a9c7611441159e88c85668737518c1cd89531d4d267e3b08b40933b41048a881132135266e2ae8ebe932b0cbc4ca4889869a0cbc1f8846f111247b48f592d3107922261a681af29b20fc4008888893333b2475e81971de1265e1f7872c932b06bc12781e91322326a4c9d46b25f126460f7857d03d1263e394872d0ae61b1c2a78155277a23324c6c36520ed262e27395270631262622e9527130f4f6407c498587de29dc9ec49838ed62e424c0c0a1013a298a46ec62d11b925fe2e18680840f098406d820692fb1d845b8466789f2199a47dc0df097a23ec29b497b81fa09aa4bcc3bd006a0f124bbc6870d0a16dc13a4975874216ba4b9c4d51ba125c62d4859d078925b622b84a700c64aba4b5c3a1008d25a622b93b692cf52ac1c7c6e1071d238e0d788e292cb153c2a186e10d8e1c924b1c07f17e9258601c927e92bf021c437495d824e531a495c92b010a00824adc3c5077e15d41c84959813a027c59749578f8a0efa497d2b9125e18fa48bc91714d9255659c809f1441253e4a78b6f18421aa4605494fa5322dc43518b66929b09ac2a792ce8c2313547d345ff8c2217fc07c492b925600824a4d3d91271251e84385830785251621f8435087630a24a0c27503e124fe42281c2927b46dc01883c2927316ec2e080f890630d54418493388ba12aa23dc5831fb211ea498c213262124be13593d8871f115c1bb83ef071e53a2496c101027e0584495c845246d24a600b845f24b5249e59089218f6607f248fc1af04a207a248ec43508762faa48dc2750e21245e35486a3145d24464888a7f0ef229f2488c7750ee629ea470c7610ed629f22a4c1e903da15c48ed447180be00820b4c1690a621f8400987e90caa143c47c949909f211c421d88e10a911f8600981690fd214c40a7863b0402121432a850f04aa1824a4c84f906620d3c1b3951d0e4606a4a2586890c4210ac28d87e1046e2c942e48b3a8fc324445de8b250fc22dda488c51b00fe24443c78b8317921f8619287e0922b0c949f9416982d223fa3d1c7a3024524461518b3a82d3004c3f49553293214c40b484f912221dac635851b0545238642a879b06e62382488d4f500fe24363b58c3a921315542a686ea920f05b40978273044924161208ae892071dac63548ff8ece1dac64148fba48e218a104cf8d22c202d47ff416982d2082463e48f9a41231a463f48f584e61a12478c7ab118f1e8443147e9829a054c29687e90026142c46348ef9f261d3c7cb48e585b2036ca0348a580fa4fd2400c443070a0efa3f4c7e90026054c28584430aa51fa63f4801302a6142c4528c3b18ae2e6403f93e50a061eb44128df50bb648041998801067a0702452c76d0fd1149e19988f685bb027c29381fd0c460b723f4cc1117de054c0098bfb0a0601fc2858b6906e61eb44128df50bb6179c90083331575121619986090fd218ea0ffc48503fe0ccc303951b114923863b38b9a91bb0284469c3250b2122f630785fd01f122be3b7876b182120be9bf8bae900320bc4004889a3da09aa441d2e317b11bc6125824115d50ac615886990de120be12282471821200655d824d15d504c619281308fb718f493c41ad835a2b52367caed0d9e2ab203dc88900f50f9e61e86cf17790d6ea409440867301fc03e8ac882d310fc9fb401382d20f9c44180130672092460a43398496321411b8b49088e08bc46488bc8393036c19280a88027004c0a683e702d20ce464281c911050ce61f380130eda3052009c16907ce004c441833904a6111c0a58a7518b60d24294809f03fa1ed43dc87b70f761e6c3cc87a1113a0d6c64387db0c421d6c3808b9d01b652b23edc6850c162bbc03e80bc86b7094c2e18b9d10e64454637433982d20f9c0098c85029629d43b28c870692316c41793f500fa2bba009c3e71692004c19c88d314ea22bc13f87690f721ecc64387db1002316caaa820b0d960bc41ad85c305921cb2457c3e7115e004a469c3e70026220c0b4852d1a1222be3b68c8480270f9c5a4888302d230544578a7504fe1ee43ed88d3088e316c009820b15de06a4197860b04aa1a240f781eb0b7e021c0ba48d387ce30544578b49110605a46428c5b015e02c4221928c91070f9c4418c1504920f9c4418c15187e0c849f2879b10060cf46ee488387ce30fc457888314e922f61208aee910701fc62d88778862027c441485fa51e37d242ec431013e2172417c7ef05ca2e7445e8bdc825f1ccc91c4003825e000a3c3c12f0f0d16c6097885e87cf1d8c1b6c1690b6220bc43b814b088e0db446583e711ca23846e688ef0f4d0f9e0a584471196094c28285c324a6250c1f386030f4e09cc3d9911905ca237451c8a090c4e28a2455d32f021103fe34485db051603fa1f3c5051ade373454f436d905e05a443b814b065a14141b683e711ca2384469807d11550f9e1b684470296) (q (ReplayFast.packedGroup 6 0x262c0588531065e254c93f93270a5e26b433681ef250a06cc0ba85430c7d26b605889a70b4626b24e1c767138526b60588689134e18142d284b1135a0f024ded47d1379272e13382c68fd71fac5d449c98ece10ca4d2c531134a075c298898b20ee0cbc4e3c2e928a927162d289a693871d8463349c18ece1dac2e449bf9f963f9c0c98fde937b44a40c99162937706cc9b949b9869604ba4dac7670ec212f463d451d8a3a24424d9c7730ef22d4a2e4c4f9188e172463b477593661dd45f4941b16a926ce5a8941b17c9262e83b8255016126264c487730ef231e228ec51d131620cc4cfcb550eea2d424c5c51d0ef21dcc4198b52931331ec3ba8c76852f26243bc877316a62f9c14b8ba6931326243ba8b5117ca0a5c5d2498996aa2fa45d48297867e0a5a1b4c17f06d20c5c18c44f7849e06bc19784f6930f04647454985818e01a443dc5db10f50da6133818106d125d60bf846e92db1a9c537496b8542261a4b3c24b046e2d422e4c51b0b91259627c82a28bc3115c2f0459d8742167425649619fde02d47b9492b878a0efc2ba9264914f3b7474681131d3d22260399394908f027c80246ed84de503c45345f988ba1bb22efc5a925ad11f601a803108f9158e02a80592641144e22e8512831b063425445138dce190a14cd2a50c7a158a0ebd0770a62075c14c814e87df052431990e285330cbc0d7824f157a0d34092898b0a5e0a641f7884b095620e418884f78ad625840f543ef8a5e0d3423788d902910a6619781af069a04944c5852f049e222442584ab09521b8496491eb0d5e26140f5800902e9075e83b832f0a62075ca2a829916d6075c83b832f07de13dc32a86090c761354269951d0d621c8c25381b301f2169434044f7a0ee0cbc14c83ef03ae2af440794990a62251422584f70e461d2426a84d30c22129c1d9884b0bbd13de14c9077065e0fbc39286b1016214c40eb8abd101e2dac0a79077065e04941a787f121f24f644ba80f88903211c872912b0326459a1f7c6dd09010a6614c907703ae14c427b814f08ae170c1978abd024a14bc1a7801712d60fbc4954017802e0024a9a88a689ef0a640eb90771072170c1978abd0a62259427b8513024a14bc1a785f906061a04495863f0ba625722fcc5f90c0a0c4413a89890e4a1ccc34a84ef063206c41e9492b925e1a02299d3cd03dd0fbe2fc831106ee1c9214cd077065e075c298829928a90e3e458872e853341dc19781d7157a14c440785330162112c14c83ef029d0a663be94e705320e3c391897487df075c83b832f069e14c4299844b01621df455e892b2a6a305c993884b07de1c841d784ac87df14bc0928965136e0fbc1e183a3108a24b618c898b14ee12aa495d077069e14bc09285310a66112c19781d7157a052407e81011256021c49687210b8216ec1d78989094d24b62988533089641dc19781d7157a203c4b2892d0762104caa685ff03d924b69f188a9097a267ca1f80a1178d158ea6d81068a6714c40a780b10a661df40eb856308ae53e44b687c512cd158e0eb9077065e0d3c05885330efa2af4407892d136a25944db83ef078e0ef499383a30826158a496c435087e1d846324563816201342b184bd133e26cc946877518a5158e2b1916087df14bc0928387071226241f784030fe224b425545338a62053c4a29077065e075c55e880f069e14cc4dac52f024a1c842e085bb1312129c25583b3027e177e48c93cb0bbd14ce0eb9077065e0d3c2978abd101e26e49938149020226d488784130e4a07b42bc8532937325144cc496d871e14bc4b387f112da04fc4958087123126de39985ff06051206370871f090122c61de88b10789255e4ab804c83af075c9614957aa4a3b6a49dc761189115762ae899b12760644742846b1d7524ee756846b1d05157649d855d1dae11ac744493ba26e24ec819494989d2262249dc46b226122c601a94048e8f01340f8c1f1033e06448a241f1a302064c89a41d7a0ee0954197834f131a075c058893b0b7607c436e9105090322f43a341f18b76136426a93b7024a1ca43f886b121f225220ebc98d20ee0d3c2978255065e14c405881d708ae22c49db85bb101e0a6422581f1264e0ecc1dc8149094e255c88284808533539c3be837683e314c422589451db63af4777811903223a2c886804c83af41dc12a80b1131a0d3c29781d7264e0524080841303e2490c1d983bb2a9a24e43be8945009a0a6425e8983a2fe06448a142998ed626ca0f8c1d720ee0d3c197898d0a5e4c9c0a493350202104c887945704aa08bc298872d22321b2c37286e1053226d422585ff03e206a44c184bd244a0b6c1698b5b15fa0284330498393060b6c06d8bb0936b4cd4252933683af41dc12a80b1131a0d3c2978125065e14c44da85c1136e1df449c83ef0e66553439483ab075e1a5418c81d703b210324dbc53120ee09544c680b10896251476d8eef022e0b4c25e8e9d1366267c4a98103251a2f1a4dac52f0e5a1cbc88c86e1136a17fc3be80f902a216041e183a3094a4a240a449b58a5e112c1e383c50afe0e442528c17029126ce3b08c7892772dac39691190dc20fbc45e84d9036624ea458c457276e14bc092872d0e5e1b8445883770e6a06cc4c2953519112226127826f111126c612781af065e4ca42b549af882607a24d6c4570721) (ReplayFast.packedGroup 6 0x2a4a020c4f9008111d621d807f01ba259409684cd09961eb43d58825106e0fb44c184748f0f1e1c408498f8f1a028a46ec081087623724c1c5db13050cae6b180832969074619585ed1ac6020c3d387ad27a61fcc3ea81d082f303bca654041a0ee01040bc89931332554c4cf833102da0d1c073878d02da023c4c78b7516b212f416989ad86521afa4c7c1ab0646263c4d2cbbb01be01f4051499faaa605b45548ac7153212f416683250d7d266683b89930a6218e40a7499382da01043b38acf081230aa0bcc16d00820d1c3b3876120ee312c56881ab02f22f145bf816d15a20c8c4c7c2610f5f1ebc9cb417983560d1c37282e502f22964a08825f08674e5c19487ae82f30d2c0d58233068e09fc04e817906462dfa020d0770082263c0b6851b0ed609642199553163210ec151c993097a0a8c3798aa293272f545c8862715c510ce3b3876b0866262c57b498f82da10ec0bdc76b0ec2262c57c404188760102051c1671e29010683b80a300824b0c0b695530a36262c0bd822f00fe25945698a9d01420c944404639820618e20bdd077069e05b404795531632112c0bd498b810623763eb8d6282f701fc4b28aab046e05ec7ad40a38146010483b898b0ec20d3c0b6851b11ba1b94172898e9317028c020851b0ec2115c9db816d11bb0d1c46e81ab1ac60ca431b87a717a24af45c548dd95ba237455340a3808241dc3b0816d014629942048a1081470d1c0518add0356358c19487a70f661fcc36b950b04be2f44077834b0dca0b9416040418ece010403f843b0a361d8483b8531029e0d3c00b898b131a2594628863715c9263619887310a5e0d3c09284570a1e48043a484ef0bea0f4c039807504de440a4c5cc670c6e2bea4c4c135029d25ae4b58c2c93071a7ca6949819ade2a624abc6e512ad25aeaa98c2292af0b94a4d44c1898212f457246398dca0b9431c930892a7018408345d78bae0f4a488c5e30bce28420c6c18d094d227e2dc868686eb0b7c1ba481d825a2a2a2ebc5d70631203e3118a1481af049c06b47e1903a39d2373c6e7101d081e19282068dbf05b43f0436d8e6e0db219dc385113d0abe1a1833a83470abc0d1416982da05a2327c6df0c9d23ce38e88f28a9717342a5433b81ee0cea453c0db299510b6216887a854713d4151487b8ec2300a3fac76118191de628d87758652199a151c08305451dce06e8b6687a31dac5f941b987a206e21b4c1af06d11bb6063887b2905147634486850b6e1472225d38108951b9e692931f055212b2360c9bd009918fe01a83908b5f158c23e8066889709bca2686ec87df0e842dd81d683f31b9ca8c41d78dc216ba0b6d0770a62075c020816d03f2112c0a7860b0e221b54042834d049e06bc1978125014e0c643fa948883f34b0c83b8041049e26140b687ef069a06bc0eb832f0a5e07e409f84f70c0a0fbc13a8273074200548e184ac87df04bc17441f9869a0fc41f7846e82db14c40a7907703ae01040fc832f049e1fbca4c81af024a18fc4dc8773085605b400a91eb0d82539c27c89b50fd505b60d78181136e05b23b9d0770082093c0eb81f90c7e0494197834d0fde0614a4c81af0ee632ec0b6801513320e649e7463f85d21fba225c7ef069a0fc423785a721c652940a741f9a0ee0cbc020824f069a1fbc0c281f9128a14c42258985035e075c27b863f0eea005465d816c8eeb0e6435783c48c7f41dc02087ef03ae0ba20c2c1af28d606120fcd07700820d343f7846f07e2169c87194a5258506160d78993135d010683b8041030a1dd40fc860b088a1a2434285b9065e305c28ec63f210e26ea0fcc775264e075c020949903f208dc3ba8185182e54d428e8989097a3b2a3bac18503ae41dc298814f065e255a28ec0e329f50616020949903ae41dc117825503f21dcc0c2950f122106160c281d70082526483b82550ee614bc1a7932702921f14a7d898909f212f43f5418583ae0104a4c907704aa1dcc28e81d70082526483b8255069e005c0c2898d182e04fc07194fb131212f44534773886a10fc632877318c506161a7852f03f209bc0a48365020206143ba941b0ef21dcc5f348d398c618b45a840418a6201040a74845a36a4eaa0fcc9b3133d0106020898520ee254c0eb88d312d604fc197834f06ce52244c08017182e49fc0fc8681210e4a120fcc605264a17e40fc830d108a017416349818d0e1a14a4285710b7217e44e582748fd71d9c3b087ea91a7075c4b5809511a525ae0eb9077065e01044abc26f2911234e3b5851b0ece318c5d28b51188e18b446945f98dce1ba44b542978bf212b20f8c057248507564c08b37013e287a020c531029e41dc1af836500824c9c12a89450a62112c0eb852f04de052471480ef00aa1f1499a8413006a01340f881d50bc2262a0eac3b30826013471484f9052e1b2c2538457136a260a020d07704aa2514298844b06ca0104a9a8c1724620752382cd25078907560718912808314c40a7804120ee0d7c298877f06ca09544a2844b03ae0cbc297801704de0524080818512ae00040ea8577063217142a7826a808341dc1af853106ca095422581d7029e09544a2832f0a5e09bc0a48101030a0f1494884a5078e1c140208c1b0ee9262e4e489c092a7075c83b832f134a305c4c5927f12a6166c1cc949492a741dc4d280af182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47606d84bb05aa1b4428f811d0147028c3ce45f7836e47ca10dc31904360b1a2e5c4b72a8d16ce97f82c68b170f242c544b5a742490224ac44f096a12522c5c51f2719155e956844f0b15129e12a86ed035e0d34197898f13721f6c2e3829d0c66246a1acc241278a0d6220fc3430a4a107c106875b07261fa436584a688ff141c23f45378b7a1814344451d8d52155a27ac35905ae1f442d944cf87e2171c13143d1835e095419795208797020ca498d62846b140c2f380831ac64a5c11a42a3809e355c2bc83310a161cc41a6824f035e1bb400e814b10d21f6c131cbdf136105ee199951d0e99048646b83c6823b0b34064c6ab1add028e263879080d703dc07a8a328083036c06e8b74801301ac00480410ede0f42020c0c90972028c035800900821dac5bd95531866037447893b0819300ac03580091219028e004806b0ed624ea035c76f09f2028c2988153001205ec27a84b9001214c403580c90f561e84288812116b10326aa980e7066235bc1518b7516b2095431d80dd0db2515438f907080d7554c19884b90a2e0024143820105ca2c6441d822f103a0d1c15187a70f5a1eac3cd87990faa1e8441b88550a6e14445ba8a99089e03742678435065201f40d587af0ff2047405e939301921a3c131806b0b960f2a288c0db10c513d625c876116fe13d49d8417b89721d9c0bd8b7d09eb1eac06d88c688eb01f4554443b836a0082051c00900562fbc3b38761187a30fcaa98331185e05a404780dd15921e3419c8b7701ce028a151c2a31301002633b90770056002428885f70de614743b595530bee11d428b84f5087614dc35089cc88eb17dc27a84751205147627a88ff1376145c28e8d628de700ac00485110ed605a42fb87eb0dee145c21d84f508ea1bcc31c41df8f4e077c3d547eb82d2145c27a843b0a6e21543cd8d6f0dbf1d9c5d245118ed6002421d802b0a2212e428b86df09ea14dc42a879b1ac648aa36fc0090056144425c8517102213d4197843b0a6e01fc42a885910ae1e6c3cc87a1018a5104090822f157a2f9a355c0db14f117de25c84bd115e23fcaa989028ab712e43794231846251ea216c2312951077e41b81de8013002421690770ab617dcaa9843b0a3612e427a85370de621543cd86ab1ac62a722fbc08f0662554c015843b06721bdc32080e70f1a23447908e551e2a0edc1d885c31e463c7478f8f25097a252c8fb88948ab700ac00984b90a2e1d8427a851d133110b60158009085a12e43b3851b09ea264c28ec79b10aa2512216c76711ba2bb2059c2ff06cd002605984f5005610b429380090a36301436f891d0a6e215428e86ab16cd14763cd93b0801318ec293833309ea14c412a820100121b7ca2a842b0a2e12e439185372896214c42a862111261e6c10693b10d562d7226dc6a924a910b601580b309b6147428d876116e212e421686f28a3b1d8460a44db8402004c27a8761087612e428b85370de6215c4c58b60816705a426d87670056156c28792090876145c27a853710aa20d43cd88531ade02cc5c944db89ea00ac009843b09721faa004c20104aa12142ad84db066618242fb86892a4214742cd8307001224ba4c5c7a10241251621d853692631d9c5d44775848e2b02177c2ef193902ce227812d01ba02ca13ec2f704f9048607b8120816702cc23946ab906a1e6c25c84f5089e037409693ad07b70f6c23946399722554c5d245c9a6fe1b345da416d8e5a0b0415f85b72779024e50f862d14c500ae83b802b012617240b6851b0ed61d845668c492aa630cc4a2877482430b4c09045c98056024c020c7670ed6311a015c02b09f201042e4825301264b0c4e4816d0ec218e44cf843516e6189c5dc402b8b92024c3b3802a8b9301042e482530126146c3b092c3139213e40b6808f0c720cc4aa9878d133e039c355877516e91aae31389a48c732b445e2862716fd17260b680930a361d843b38c4b2586263461a91cd12c90a8e6b78d0116e905ee6b78b7c812710ec83b8041258617240bd8639012605b4aa984f50a361dac151463984de040c58c82e5126105ee049816d02f51726049816d0ec21d9c3b586391376318c2e4850f284a365a049c09320ed13063b787611585024e4c5816d25860104129808f0a361d843b38093131a0cc426085870f1a170c03f8965153a036c78a868d9e4a067478c44c189ea2b9426084748127094c0b684f515ba2bec1e4807f1392272c4b28ab3154e1e9c3d687ab01b60c9416682610ff220943f382811476024c2b6868d0d561e144a549cd80fe259457149cba88226624c6c7310a5e0494287898d270a17d449449c985ca2af44e0c2fd282126f6120835893771d9c3b58af693671d843b38afa913f28342f68a7c86d318cc44f41838306089a000c00106d11b2616d86c8935f059c50749999ade358c55342438486415a31cc7670c71264e6b78d63154926460798341114d263e0d7891f2906264400089069307257401048118ece1d8431cc76b191d01060209077102218e43b08b2d02da2076543955316462c0406f8331011e039c03e898e8c7320444c1843b0a3641dcaa992c302da13d402090770c72207429b84bd15162c343138b04903b01fc42a88590f361e646d5881c930701043b0843b02da262c54a4811808220443b38b2a902301043b3816d11ba) (ReplayFast.packedGroup 6 0x246228c610c6e2d3a27ac4f5144e1a8c51844f58d4a25b221ac4350eea3072279c0091039133e00494f289833b6c05c8e76897b19ac29944b9922e29fa15bc763056d121638491c08907120c3b1875f1839120e647876d184110fe3b28769183d10d6126824515ed102612284f4856f1da45d442b18012510a066c00901990996388812506a206bc197856b0632021c0428265056e25d40104219a9f63644a73412f843204ba000c1af06a204bc1398251035e0d4409789d30302000413a81ea82d306bc12784ce80572554050809d14c900263b7802b001205a434d40098ede002401581690a3610fc1588409090a10d4a5e84830cce2d9a21ac169005610d2241c16900561dbc5b2443f8ede23fa21ac76f152d0ac60b4802b12050a2e158830482d305a4315828a82d305a4015843f02d210d4145802b0dee1dac31c8779154510d60b4802b0dbd0f2e07a8ba5170e464ca7e949c851705a401588d682d32374015889500124d640b4812508120a2c21a85190972231c36a848300f225941e544b9851610d4404428b805622ba0b4c02b12f903fe0ae8445081d00ae2988153051600acaa981690012036ca4c80ff097a218c279879f0f36521a0b4c02b0516554c06d80e7066206f43c6816705b60904804901e805700ac9ac88e1069e4ec43d587a101b613e401582db10c6046c29a84b901de004c0b494a52456025442d428b80562044198800900561d2ca4c85db137601f41ac939a81ff00ac3b58ae2805700ac83b409180fe2ad2015c8dd005621ec260802b0fea10d428c88fa8057145c4ed8253098214c427c8091002605a401584b30b8611147fa868706d203fc3b087ab0f420a2a259c2e5157a27040a740918a2e23e400489db04a611141b485170b861a1c7fa84c109f21d843d5879b0f621e8442a8891012203fc145c6c10a6a144207fc21f25164b3c9f8891881230c9428b89db04a6494c22285c3090e1304172828b01fe1c9c9be869f012212cc359476780fa0e0a3b0c76113b91ace3b08c528a2f13043b384f3136a037c43187a110ae2782260c4c102d2277c0b489db0a621dfc28b800909070804197834d04a206bc36a860b0a1a232c04383ff0e22547418c80d524d6120a260c6b309824e6c03e87ad0f32278c43d46b390e6004c4ed8253005626cc47a86b329cd26ce4d989c327621eb43cc807d13c710d49d148738012276c243825309f24ec43cd885510e612e44f0c0911385145e28b84351385275e22289d693bf145c21a887a93b7276c83b423184621eb24edc009258652dc4ed801302d2277c9d887ab0f421eb43cc8761152a01f406d88630a6a4e8a4efd3b1069e036c3d587a10f5a1e6416d823710c6046c29a80ef2a02030a4eed397222a2b9a4edd3b10f561e8406d84b910c52766a5b815293af170c1c2881f2935268e4d18a16827303048dc813893ab400c7ff848b1ff1161602a81088ab7027c04e8b36807707ac0f68585036200ec1ff808a8a2f145c2ad49d384a247c216bc31d05ae36721e5c761172908fe191816705b60a12075c23f01d6059c17a83ca93a30b34aac49cf846a2ae2259c4b3038d21ce2e1887292fb1d84518438b871638ca3b9c0db0ee5240e3b7897c8a3b113c28e480f9206203c50e49cd861a54721e5c3290795172624385c885635594158482b89fe5182368c603105513f690486d089b713f426d48ed8cd623b249ec3311075238e09288e284d7102458340d581aa09aa483c351120d23ee27988fa81d324f407445f9854e17e2158c30d056124a60938928803b1ccc00e480f9206203a4ccc0d9299509f602e8998839709f40e549cb82ce28c24e4c5a9262926c684c9161091a456a4d2d0bb236612348cf499f80fe01f45014999a6264b3c2d083c490b7090442d45aba62616ac96749938ce608b24c7c4110cfd11d603f84748feb1dbc3fa498d865252d4a23498ba6264a2c2d5c5ab0959260621c863490f71dbc43d4951a45a4c524a5d2491d95251611382230b36192247ac44506d2057441588f4887710eca6c493b836e08a2498d0b3092646720c1c633030524be1e2897910910a5e14b84a8923b151c2a186f48ecf1d843b38c7a9237423407c49038c5a240a486c15d0871240e3128a6090db01f45084677870a44fca6192708813102433b876b161119de2048677001252dc4364667865210d43334677881219dc57f41bb8a9e06ea34dc76b16d909ae34d826a8813102448186df8ed61b7a481c4090cee225446e88ff8ece2dba44ac7611261102644a840911ae18aea4c8008881322543b58b8708122a8a21fc43f0c55235e3b58761174d225633b889511ae23e641c800891af19dc44a88d711bb52dc00448d7915e1024463c761154d22be3b08b8a912b002444a949912f9225654b840916c920ae222882a905f17244174859874e1cb2326c9710de918ae21a8b868c5300bc94a433f84c20cfc32645b18c5218ac2d84853a6ea471c340483da596501240eca0b02ce28aa3f5cee31df2046474847d19a4a4a420e2cecb038a3a1a3d7c5a301f11e761a094c48f23043436146f3800a038a368c6d111f105ee287817a8da312ec9dd46ab86921b3424b46a18ba620f22abc2fd12a10cae194832a823b03dc08e411f8a3e155a051c0db023e028c064468f82ae4b7a16ac45711b5)) (q (ReplayFast.packedGroup 6 0x37e06f84b710c5072e19181cb0265293622485c3077a1cb488c9416948f395408a8e569163170c22485a50b4622c443e499d8eba2fda138c99d04e2405408b903a947b3da478c81151e65024603e80909467036c1e54a2d8ca6199483a4a2b9d623aac08b8e9692f7040c4bd4a218c5e03449904a1d81ba216a50dc22f046e1d9c4dd460d80fe2fb22fdc60d0bf528663b18c64942b137c29e4a0b9cfa39cc0c98e708f8701343e18ebc94131a5c0e04a03a31e064c89e455f8abe45f24fcc48b091a430a4fbc0d302110b8617082e305a62ed24fad17323060f7c7bc49ed80d603cc529488d8ec629f2359c623166d1a5e312862316410c4e189888c87fb07043b28bf483ef0ad49bb41c18d6607045f983fd01de052c52a80f5187603cc5e089f5189207dc285852b0a5214f421589ed06ca2614419877516520a8c34b49ed8d6607045f989f518920f2c1fe80ef0296295407a8c3b01e62f040fb8c4705be0cc4285938506960d9c4fb82c513da1dd46f787151be527b61e581c117e61acc1fe80ef0296295407a8c3b13ea312406d80f3178207dc62382df1866039c4f649f783ee013c28593850af20d2c15e8155061e1dd436241f78a560b9437283eb03ee4c224fac6b307fa07045f980ef0296295407a8c3b0a5603cc5e087370eba311c17286e50e5a1fec30884ab03a61ca42b984e92a7d0ff61e581c117e61acc0a58a55069214a4a8580db064a229c3da8c490f361f94285804f270a51a4095869f186601f410395530d6a2b345e08c47117a0b7c6f083fd187527ce16f8de083831acc4f9876318921da462383cb067a1e5c61984ff049207023cbc50b08ae1e5a4f9c33d13e61da46238c3b079627d4566807d048a23924fac6b30796149c9aa8c330d3e1f8a472c32111c927ce3b18c4893e30cdc6de47e3896e071a3bac04f0d6a115c295850b270a1cc4277820307fb1ba41d0862e87b30f64506877507fa2afc1e5833d0a5a1d8c57c83eb0eea09240e0850308862b321fec14b0ee90f663ba83cb07fa2b8c88a87a70f660f644038aea87b344543d888910f5620dc3d384ff01b614ac4f880ef01e62ac437284ab0c2214a422687f913e62be435488cf08ee0f643f18acc93e714ac1a483eb08862b6448a8acc93e31ecca8543fd81b6141c1fe8aeb08ae0d2429489f129961e5c57c49f181de03cc3fd86e515610ff607a8523026a036c1a494cb07fa2be24f7c957101123c606d88f1197127b625f905093d714a41a493c3027527a625d949c8d471a943518a9c93cf1dac0b3881c93c7278c12980cc93cb083c15a49e393ca278c4dd49e584aa03324f1c22f04d60c8c0b3807d01b60b6c09581cb8f5a1eac3ea87e70395277606d941513b927867938f7902323e6a4c0c51909dd24467508ee102263a3a44fce9b1d3e046474044f589ea12e244cd22113010e7e4888a030bca296218bc89f14a90c0607a80f7147904a6223868880bb226406385db06260c04094948303d63eac18b805d073d04a60948125015622649f880689133094c109824f025204948eb911111310e7e1cf89e1000a0c5a4f0c39f210e330465281971951226667791c71a5119867e683651f950bde36c862d0cc20bdc44c49df865e09549f349dd84c2036ca68490584160fca2bdc5750af61a2242ac2fd28690f2e42a83cb145a277442a8905174e142c4f08b7b00fe4f9428187ad0f6220944ef8b9101ce03745c3852508620f246fa8ccd07d2176c23392011e460ccc04749df93c22dec9f287ad104a140c03f89df120a2e9c87b85db1bea2e1a4f0c3cb145a21544828ba70a5a110c1f549df8ed22e924eec14b16d924161e58a2d10aa052ca9948b98a4603d445c43cb87964b9a004c0091209039600480e493b700246af49d3801254224e1c00928cd270600492049377002454749b58012286a4d9c009169d25f60048c8c92eb0024622496d8012309a4b2c00918851dee004877a89870024261495580122c3a48bc00916bd240e0048bbe920300245f048ff80122f8a47dc009186123e60048a6891c3002460348dd801231d246bc00915d1232e0048c7e918f002464048af801228aa44ac009148d21ee0048bf090e70024550485f80122de242dc009171d215e0048b9690ab00245cf481d80122e82408c009174520260048aae8feb002457a47a980122b5a3bcc00915951dd60048af08edf0024570476b80122bca3b0c00918c11d2e0048bca8e6b00245fe472780122c9a384c00916651b7e0048b4c8d67002462046398012297a2f0c00917090fce0048c5e87972e1c0048b9f07960d2470c87b50f361acc06c80dd172218e45d39441197a2dec03c890087970d245c38e190f6a1e6c41186b301b203745c883cb07e61d745d343f38012115c5cf852b1aae176c3fe85e108560de41f98b7b0a064d321e5c6f7173212ec1e546b3997251245d38b7b29322a8c054c32901511a6e03f8bf68ccf41ac81a8193205107760ee86670d36064c854848d22f51a6e899848d211d199e8c48193226d077687a81dd21e1120e661819d195510fe241875d087d00062ed8605018e000231bc5072755028e16f80a28c57192411445358f7614a4a5d45338ae24cf2298ca4d0ebe292228dc6d905a642b228cc7330e6a03e228bc3210f5251b226cc50b09b1144642f87d289f3) (q (ReplayFast.packedGroup 6 0x4444024161a48a51bc90840fd84d2094c07e8161088a190437782e105d61fa41aa94cf136a054c2968149102e529c9348217087624444898ed9092620bc83f89db214120be2498417215510ee012917d230e43fc8ca9175082e276a134c0fd02c209a40a582eb05c2533c158cec50dde3b9c124882e84d303f40b081ff94aa0ba437782b1299e3b9a0b0c1ff04a206bc17480130dde04040b08a55056224dc85680f71201058612881af0202021c0ff852d1062239c47a861f04d104061aa884b29c103f650e89f3088a03f41c483be81fb16e41aa8a4d1096040407e8161259e10ec0da8992949b14bc418845f095128764f98445078927ce2978355005e4cd47d5814893b31464aa749b59c6e043404449619ade036c911494d926e246e48082cd103922c67be80bb230d21e632088ec8e8b258433dc0b901763c1a327c9f51ee20f747b94073824a13bc0398148825f1a54097447180e611c2303cf8d006e417a2ecc60b088e4b122dec0db13e501a60348365195916de03f944e8adf53b4a944485a00635ac85d41298c1604a217bc0a105ed0c36186870b0df21212186c30d23921c048df430d8dfe1c548e2426d89aa4a7a078c52b04d901ae39b864101e207bc2b7806b061a0d944a1430d80d603c4173422992e24b2a0d6c07f00fa2b1a0b6ca471e4501ae39b864101e207bc22487370c8203c40f7846d0a1614f42968879149a1cdc32080f103de4d2c0bb846d0a1614f4296810b02da01ac01f94a282db0ee41d6872f0d720e3a035ca2b1226227c03584310359058e1698b5681e305b430085f501e208a40b188e90e5903c6114816d0bea182430380f116320532114c2290ade250c0b682290a5a142c33d853c845305b4304860702a6554c58c82e50cf24dd419f808f061905b60b6934b13b105b62b7816d296e08a433f844702a505b60b685b72402142c50e45b78ade05b433f833109af11240a9430d81ce20f44da8f2483733c2477f848d1e1905b632781b90ade16f433e85b701f205b412b81530c92142c50a85d882db16f42db864f01f206e42b7938529a6094c1af82e509ae1c740b6830d0bb1193e358864f09aa1d120dccb190372054a114c5b70b7a15bc08893e90d620bfc48d41b98ade1a042db85bd0a164d4c90086b10e461c7417e82fb05fe03e4160816d045206e486d456f8e6e19042b781ef116219cc4a648b18e6e19042b781ef116227661008152916315bc45889d9143b1cdc32081ef21ee20f4073808f067e3c940a994d305ca49ec4dacf1b033e3c52458c7370c8215bc0f7866f129920f606d8a1c8ceb20f4719456f936a181c33a850b0a7a14b42b786b90d6222c40af49b58a16355c33a855292ef405480c80b91f5125561f283e120b519d639b86410cea11240f74675889219d44a6cb1902a524eea69935302a50aa61548061129a4b3a1e9c3d30ba624ea4a6c955129a3f4ca824955a62e3f4c811494da5d63f4c1e282a925c123fe03380590779219637b88fe802b093c19793cf073215c400a45df8a5e4abca7385df10c924de3ae89368f7f0c943df49378eca07ba3fbd11523d2233a1edc503106a037425b844f07b61fda490c05f2489172e07781030b96004a25cc921126e12e2490c73b12421aa419294690f4e1ecc0fe8c66924331ec39d80e50a0a35bc3d387b30ec6253c0a584f506923864628473b92421cec4a749218ec62ea239dcb8917521cec5c980e5029651a427a89210f4d24de0a580e4923f0f2c53b8c8f0d5231da47fc75d0dbd23b6a0e81ee8c732a8c4da80a10c71216e3e98954890706bc1a6832f04aa05940f5891f13be23b4a76863d0dda536460c84830632253449b463b8a6e09cc4bb41ef83de054a03ac0750631133e12484ce867f01fc03e877883df18ec0f788fe85f301e403f807d12ea1fd4305825503d907be066881104c20c9406d8343067e26cc0f782f923a604aca24807900fa25d436a87f483df0334408833f13c606a43b0885b00fa07bc19787f490b706a4408832501b604ac4ee87ad02ca209442d89c182ce1fd242dc32f13be07ac4ba85db289d0cfe1a182cd04c20c9406d80cd10b61fd412a832f067e06a40f7812b13ba1e9c0b2882913be25d43e9876083df1fd403c807f03de27044ba433f864a09841a1885b0fea0be419f91d302ca04aca24807927f225d242dc07d03564e7231dc0cd154a2aa432a84f10c761a7c1e8865b296e2aac42f885b04d601fc09685e10f5a10c40508799046e0302555d1f9040d2aa60668aa5296e0f44481891712aa0dcc03f87ad0f321d2c11b9476954f176c4de4aa5819a52dc5528903122e20241b987ad0f3236e43a54aa5819a52dc55288730ef20dcc03f85030f5a1eac41287e7040e1a7ca6985db1bea1ea2552c0cd296e2a9442f8d630f5a1e646dc85e0954b0ca403e816713b92a8e04e809f0e112a8618694ea953f1d743b54a8f8eba0fca546c251242d1a8607792a087d30f2421883e880ef06d49d48077044647ac8f686a0802b514400a4a35a5c62f920d6c1ad13db03d407b8a3480d727b40358bbc95171d7c3b28a7e89db151c2764a79a04a439a0ddc1bb247929de35286a718f117de11185f7044d29d628c887094ab0b6c52a4a0d8796059c5064a698eba29b252fc81114b71d7440e4a5585c620722d9c3510b65) (ReplayFast.packedGroup 6 0x52c08342d58e5e0b9416a440388061c7416a86e50d86052c0fd42d581ce1e4428382d48807052c1fd80e70ffa0ebc31743fb83f61b0a1cfce771ce206447394317898e126a14ac39f062d09a607e814c82d709a414a40658b5a01940b543f389823b121e8c0b91cdd0dd64d5934907a204641ba43d19d1602ec72a426984d2227a1bad3871ddd0bfe3b18769185a01ac61542f99d0e3a2c05c8e6c856f092415b42f58482092455a42f19f5e04547de42cf940643ea15bc24b046e2c6a158c6250d650a5644f8edd022a3a22140ceef1d16045474e426b8eda292a134c113022e3a32132c3cb05be0b6460e425f87c245c2112ceef022e3a7210bc1171d4508369759315044507d60fa89e3019a05f41068f63069a20ec42982ff1e924b240ce85b91eed05f6106817d1ef508361298f630ce219b47bb856b1cbe3f3c0ce8f4882fb094c310820d02fa3ddc1dd8e5e841b0d441128227036a436c550417d8c8205fc72f83b71eea3dc497d8f1b02fa3df408a82bb1e6906c61a58145064a036c19f812b0f561f9c3d0808f05b608fc08d828101de097c0d882e50ed61d7400487f483633c6c72f82bd058240740bf92fa8247051419280db02561eac3d0824110c61c2c3b540fb828a0c9406d833f02561eac3d0808f01ce03ec795870b10c503ee073814501b6023c19f815305be3c6c1ae836119b63c644c2832502561eac3d087e70dee1a7c9d082850502059412f8a1b01f616fc438869104ca3cb207dc33f011e1a32004c14501b60b7c07d83310002143c9c287490bea051c2dc8145064a036c09587ab0f42218c25d87150e023dac7d186e9001103ee1b28f1b01ce143c9c286792a21022e12087f48003000400b814e8003080412a832f06960514a5b860b0efe053c52a8001011625f436f8505244e08dc0f587a703521f64482408b84020cbc52a834b029e1dfc12a94550c1652dc0a2832501b6083428281eb03621114368895f024603ec045420da96e053c000820b040229543b08347028a036c3168525041a085c44b879f0eb609963808862842f0c943cd87e502560a140b282f8841b1c2c37c88630f4a1d6a105c8651365048e28280170402182c0928255065e0d2c0a28a5503d606cc07c84450b721a22045c547024a0cbc0ba81ed00f204ac3d587a1024612ec009852f0bf224ca00bc125065e051406d820d290e1eac3d0808b0c12085c00b89b904ea082c43184bb00260e8414a4217840203bc52a8212840b12ec1ba40178362022c30485db028a036c10694870f561e843d68825000208041a582050246005c4b2807f289e0fca00bc14501b612ec25f80170025022e0a280db041a521c3d587a1000204941008255065e0d2c102820b042603bc0f581b1024612ec25f801709fa196c00940178a5e005c1378c17015a022c071805f00a63954990807f11f5083627885050a060832109c14501b64e2c08d879f0f36521c1b984f1041b19544ba420b840200040a289650dbe0dcc3d68799046e38241f9420584aa0cbc164945483d70c0ca9581ea800304941008255065e0d2c0a280db035e26e452a8213040a06bc3028001014a21a2102c1af065e15ac38881eb09ee4354a768039053a038c744414582a6081410580cd028a083413542138c160992106c20107a2297a0a2c3470289082e0a28343122d081643985e1040a20446e687ad104a37fc42f8505019a01f40a282f502a609049e3898d0142176c4f1925314b5081606685e110e601f40a994b710be140c2188204828b17840a9814510220334a5b885f00fe140c218820510e6196c1e8883d04d651240508237239d08163eb9396839f149405082370c5a1e3c1788590828b08140e78873028a09ac19681530bc21494050862d0b22217c41c8a5a839f05141358dcd046606ac3d387d9041617820a2c0cd039e06bc0a9832f03ea278c1968989115e0d3c09285e10a4a296c3f78abd0202120c0c289170db60c6406a8145041a225c3cd8cbd193a01e436a885e841b18843ad820d0d96215c29784aa828b245c0fa89e3069e4afc11281452626470c258944510ad073e43982411b9a1eb43cc807d017a02549d1842b019a20943ea87a71126054c0fa89e30a0a0cb44c488af069e296c2e183690d121a1c2f085db0c4237fc292841508324f4c0e7875b10be1fe434f81a90d9623d422682230c864c4c9458ec683ff21cc47887f482c3036c06e8a9c8223036c15b40fd8c82044407e852d11d903f60b0811101fa10143058603088a07fc1aa93f1136a48440a48629078219e417582e1056107fe1aa85b927e226d41b481491bb24be410982ce82c303f41fd8407024a14bc0b085b9074228720b0c60313b20572088c0fd07f6101c3058603024a052c12981ff0a5e11141b489d911e903f622280fd02224bac10b825302c2017c23793f0842f03f4088844506aa21e4296821702922484491867e842f0d544da806310964914546411181fa0e8c222931325f2044410b826910f2094c174924a84d30e8429781250a121fc40d083c710620e1c1fc849f1301085e08880fd0a5e11141d58973095603bc3208217029607bc49b8a552716207210bc52f1a12054a088c0fd07464be498983a10a5e1114092955f093a129496b84030bbe0f1c0888d090c8207bc39b80e5279609e2088c2531a12)))) (q (q (ReplayFast.packedGroup 6 0x1cc2238ff5029652dc129822f0396284416d89cb015e00ac33041cb812601cc223814b0a1252dc129802b0396110400941cb81ea08e43e741ab84aa024ca5b80730296111c0d581cb0032004c7fa828f05120f3a147ca1110da290406d816705b60b9481088511e910a2604994b700e6006400980f520a608e63db87a101b60b6c08d41cb812601cc0a58019088e06aca5b82551fea0a1c0858013059a03dc06d81cb0a460d0414741cb9422059c16d836520fd06ae0d5822f02ce0b6c06d850500fa072a0ffc3cf002506ae1938093296e01cc00c80130296095412981ab05ca08e40ff82db0be6275c5034239924a27ea0d5c093296e01cc00c80130296095412981ab150627ec29189908357024ca5b80730032004c0a58255045e06ac0ffc52303e30d1407a88a6835727fc16d82f7140904f612980ae80e706ac0a2813d012652dc12a825302ce07fc16d938b01de07c423d80e725f614341b28caf029e0d7c11c88d708ae52942978073015908e625d81a50ed507c60a2813d05b64e2c07781f106ca05aa0f8c145027a095491387b111221eac3d08093296e48a40ff8327299e180c3b786a901be12fc55588d713de1daa0d5c1450126095412981ab1fea07c4a9190cb05b6402441e94fb264e0122118c07d085a4f146e641f1828a08bc11c828883571114049413d84aa024ca5b87f513c601f4118409384aa04f4047809306ca01fc0a282db1cbe548c86583348127052c0d58255027a01fc047809302ee07c412983651cbe11247308e6307ba39a433c8e67078206646928e5a83e309540498177035646a4019844911fd024e0498255027a01fc0478e59083a07c4906441d84a650b20f8c09304aa04f403f808f0356396412a808f089201243fe945721023d420d5c255027a024c03f808f04a602bc31c8f010c7202bc0478fcf1ca5024e09e8255011e01fc2798093035611240f88431012609541298a8902ce2c0a0f8ce631f1e064c0cf8f5f1ee64cb493188ee8357095409e807f011e094c33e86790ce6355c2e181ab285a0ecc0f884311f263c2c20e8f8283e32ce43ae8b368357355c7358e6506ca397c171811702321d443a98a1f29962d52049c253027a0954047807f09e60d940d58e5f033e06441718e671cb619cc2e18eaf1cd6394c2ad8092835701fca1681ab1e0e067c0c88f0f03e23c0a0d5c07f013a02841178503140a06ac4c685db0bda355c53244f393c60954279809d027a01fc11780bd28fe1e4a09ec2550dd204f405086f30e22094c0578749133e43cc3da879b00fa09541b28761239a0b8c3ae8ad11aae19bc9b3476180d62b449138a988e931c4409e8253015e095404786e9014208bc05e879306ca1ecc78390f305c6295c9e3806b14b11c4612a86e902961bca09ec6e904aa08bc4b68ac5065201f409e814b149d1bce3bc833f04630ca40a280db02ce08c405446e984a6278c0a58a130dd2249c3d346e984aa094c543807d0dd232f4596413d813a02f44408793098a04f2374d4b704a61ba46b18d8d01511ba6a5b825504a62a1c1b98a80879f201c3da879b01ea14a41a4825504a61ba454a88a7079d1ba63dc87990f6a1e6c09a822f00fa373401580bc879f2c2c6e68a80807349bc01c9307079e022236ecf0d022e3bfa36ac72f0e5a1acc34345cd9286528c45f85cd0d66526a313c627148a1b543b18a6e8dab1b543138a4500d61da453646d58c4e29143b68a6a8c4f1b54537862714da1b7450382411fc61ba43b28a6a8dd323e40278d570af2176c198850b140e52dc528899f0656140c1948881035206ac04a8a17069a094c00e88688dbb1b7453586270eca29b236ec8f9269629bc36aca690c4f1b543138a6b04961b745379499144e0a4c52846dd8c4e1d7c53546d58c4e29ac5038a2700fa061a313c6d514a201ac537862705ca08044cf8a070bda4f4c34f94a28c4f28dc36e8627140d1b7651b86d514a201ac53786dd0bb601fca2093d30f4e1a7c3f6887d0622289c1578a668dbb095445f88f88dab20e436a462780d629bc2828627144d1b56503824100d629bc03e93c91b9a1eb43ea86d50bb626f451346d59346094c92946d188864962041c0830bda0fb2099c32d0a020f2445688b30f620de409980d9267d1a3699f868d08fd1ace34887ae8d1b168c0a8436f86de0ce4782467780fe21da177c2ef1c3119ae82f9019091a417232dcf831f1a123479c46439e7a3e1c2468f988c77123c79b451b9ed23ccc2468f64896308dc58a430f81ee146a145c30f0515126e258849a841b48b41064629a24229e218ac2510c750c4e18a83128c4b19cc0584609864a2772302c52b14410bf617e89cc8a6719ac2994603888a19da0efc4fb03bd086e1a8821a8bf31d7460045e18ed21d8c62545df8ed21d8c63345d7a0c62554790447b80221bca01ec03d22de11ea266c7e92aa6004a213cfe519163eea00fc119003d108e21384cd084508961128eda8a1f1fa49c28012898f1b7449944a5894a12c433284c183161234245909e896327e485e84932381129624d8665093f425c0c5848f22bd12760d7832f06330d3418c449ba162468424791a68877049c28484ef0a5a48ea20ac4431831101e2eb84ee88071f1442c84150e5d0b5620187c505aa101c20ac3c3078a110c01f440781960e9c031872d05ca) (ReplayFast.packedGroup 6 0x87c2af8268806302e42c48fab00623fc22c4c0bb00623dd229bc5c31286528c396853711aa1aca2acc1630ab1157e1178a850596087a2acc42b045e156401883c1269213ae95484ea806302e405d855f0cf621240188f1b022a3cd409f942a8abf3eac97c805529ba0bc22acc0b901763b747f88fab1ee913ce606860d065a1e5464e44eb909605aa258c24b038112be1aa94e1029110b603680fd81fa02aa0b1c24905b6058a165c06b1286170ca518369117e18c488c837705951036124840c87830f04257822f085a1a2411780b91de224640f3911c885b12bc11785c308590f06117842d095e08bc2e188a91cfa4c4c0ce83c10b0639c2257c2b7043e06bc0a68499845e0d540808149282614b424c43d187a23a7224cc9d305ce0fca238c5c312860f141e388d50b4a15ec95c80f888d71c3420288be8883023c0d7890e885b0bac17083f2883b092411b8b1c868308bc2218449043e0adc124824b07ee29245d981c10682537c9f987b50636208c8f185db0b6d106e7fc848d1f81103e12483f7013e10361258a4887ef092c5ff43e5846e09044dd43df95824d2c60e43cf84820924065934b15710e7e124894e873b00bc0198854811306d40d78088872f0924258437d8a0e115c990847109dd0d1603f869b05ef1d7c0e042a9849608dc1208a908417082c36f428f8d9a28d210fc2490496090455f41a784922d9a065c24904963022028cea9043e00d48728051203e04540d3405180a2087c1dc90e721ca032c387870321d64b9487640cb843e00d4361821f075a43841dc90e70b1a0a3c872907d1e96206442183f680a3087c1d690e10772439c2c6828f21ca437408b871b023241f480f80510196206442184c308ca46da10fc2a9043e0ecc5a5421f8552438410f90e50b2a166487690c9265a4d1210fc3e521c20aa486f804d21ca0bdc7a3802907be0d1483e821f1e950d1686f83e5009a3d1c1ef802905524394028821f902a47fc25f837c80a30a3c1f2804d072e0e7420c841700a23f2c87490c9043e48c217bc02f034e3d3c87242a9a1be0a3c87282a91e8e1ef487082f7068a206442184c308ca11aca2b901e868b0a3c1f2804d21ca3d2c1cb907d0832422c7e542f785523d1c3de90e1005e166496390c88553437c14783e5009a439401483df05ee3f2c02982a908d64bec80f42a98552130a17bc3e5009a01e490f42a9907e0df2147c2f707ca103486e840f20fa0aa4864848700920d1414790e10b26248487442f7881e41f420690dd07ca121c02483ad21c20bdc257428f873e0f942438049009a437c1478f47068a43841d98921079e439a147c3e5090e0a3a207d0e5091a43841d983ad25a20f9424387cc881b0f942438049009a43941a290e107660eb449090e721be43a4314871b0232162432c901f1e8e003483e881f25a10d161f2848700920d1487243e5a1ca0eec87383e521ba066486481192662407a1f2c3b121c20eec1f28b4b07624384206901f00624b1c86480510776439c2c6839d1032210c1fb90e4881b0eec87383b121c20edc86f90e508d64d04406884316960f9426143f789861194a2b43e5a1ca121c24683e505ef4394245848d05ee43b21f2d2e120f90f3e3148658873f12ec8724345891a48fc83e433584da150217bc2ad20f90a3e7d580488087010c0104289a16a197486042558e8e1944331918f0322452a129c75f148108e620d84170f82493424c42318ab208c48bc8493231508c6246855e83ff3174a0941f7889211b20f8c51f0c2d072e1ef83e51de506ae1ee8e60827b23fc1e340bd82d600fc1e34039812601cc28484470a7a00e405e809d00e6024ca5b852b03fd02f603980bd0032024a05ec093296e004c01c87cf0f721e64117813d00f202f209ec13d012652dc009803901ea01cc0a5825306ca342405784df1f7a3f0c08c8e6f0da2515c7d4413d812601cc223814b04aa094c0fd80e106c60d944279335192204f427592b103ee3fd41cf413d812601cc22383650a12095409e840f0cf250c2070c1fb27e222aa01cc09300e6052c1298447296e09541b280390cf203840d594cf03ce1f441e041ab888e142450a920281c319e42238177080a0fdc07083ad006a1b4499a92c70c4e515c136854101ba004c25b866681c3111c382929080730d94039825304aa024c070814b0072111c33f94b700561d742e181d48073111c312866f035605dc01c840c835714240d593db0a7906aea6793f110fe4a420b3c7a301790386049807302960384a5b8a311eae0954039814b01c227f209ec177260e079c90140e186ca038404994b70462004c291813d039606ac12a82530472059c0f88a9284731d740e5423181260064039413d81c206ac049825500e6111c7fa814b296e094c118813d0ffa187c25c80af0ab63f6a09ec231012601cc22382551fea03840d58253027a01242ad8e70827b01cc0a5813c8463024c039814b04aa094c11c81cb0d4a024c039844704aa3fd40d594b70ffa187c16f90fc81c3072c19381ab0126095403984471fea052ca5b825306ca038411886a505be0a2487e87fd0c3d08c650f8231141d0a261298255012652dc039814b0356072c1b280e10473111c7fa82df015e012475540e1888e26bc352823900261ff430f862701ce03843234239897623c20e5c09304aa)) (q (ReplayFast.packedGroup 6 0x48c000808f034e01ac0bd84f90fe9069e000817d8482002619f822f153e1dac3fa800901f505ee1178145064e141439b84b30402050c0b180130792147c06d8cb90b221eb40508825010626ea091c64103de14140a281430246058e11b8726828708dc384412381b632e43d387ad105220942db87391556216a056c445089202941a7822f028a190405681ef0cda032c2b584f70881032e282833f02621eb4412824110121de43d48aab017f1ce42db40ad814a19b42228449045e26140a280bf011e0cfc05682e505b605f2056c0a5088a112411789850cda02fc19f808f028a19c405680a729a6036c073927b1e4a067478a40bf865e0c0c3f781af09ee0a72056c145011e0cfc06d80a70c3e03940738f2a814f0cfc09181b0814b188422284490856092443d87350792003444a80538a4a027c97a81fc806314aca384023829a0036117802302a609241258241001a087c0188ac300d60f7c06e82e3097e52b435f879f06361e6c9f4944905e900c601885db0eba22fc56040318fee2a5a006c24b0492054c011800d045e029401880a7183e142c471833300a5029e9a58b7105b60c9435f84bf117e3082018c0a502a60924018934b1806050c1928b708063176c052824b0492307c30981c107960dcc3d6803107ed02960118d0f0f6222443d688250492029c05285db0c16233c5b185b716c9029e0118d0f0f5a1e641968737049609240a9852d000a0d4c1e582db0b96219c0a481c1068a0fdc04a8162814b008c23281531a1e1ec4448832d0e6e13fc1248005045e02943a088bf073d029668787ab106e14b439c882b0fd209bc04a80a50eba22fc5b740a59a1e1eac3d087ad0f32037443184bf117e34246008bf512c6058a029c2fd0e99008e0a98249000a0d4c29680ad0e6e008c0658bf9034e1dcc16d92a101de052404a8d0917da10c427940238a0e003405687370a5a0014117802304de040c99087fb12d2029c02986c905da4bec01e80a514560dec0ce87cb1dbd008e00280ad0a0e14b412582490fd207a428f817b12de008c29e85050a5a0d4c2158443038201fca2083c90f4e1eb43fc8799104a113405f83e9012a0de40a486c3267d008e282851f00464c6c2158443038201fca2083c90f4e1eb43fc8799104a115405f85b707d2026c04c85e90f0e0e020f4c52d0492239c1fb417b8a5a239a056c52d04820924056821f11ce2ae2056c24b0492001411780ad183e300c5b882db064a036c0a1817b193a04ac5fb8079088e21ba0bdcc0316e2036c29683530f5a1eac3cc87a1023603bc0a480951a122fdc34d8163886202fa0a1c5db0c162fdc090cc9d252e16da056c00d035e00141a9822f079e4d2c471936102f6099c176860f117a1ffc0c0922d027e47c4302888b058502961d4838d070a49fc9a440538a0e2114a66400d8492270c0028a85056e4d2c2968237163e0034588807f28821eb43cc80a50fd2014c4738396814b09bc04a80bf08622c4a029c4b70a3a2bfa006c9c30a5a342415b4005800a054c22482b7043e06bc117800d029a14b4257400d85ce0034002812102a5003600281530892087c15b822f0886261429680a50a76003439888e3066648042fe80d524b5003600281530892058c15b80a7014a04fc0064031904a16da006c153000a112410f8443045e12c4006816b25d201fc72f400d8892110c1dd8415082607b44d4928b045500160a9822f001a548c01887e92832001403392f9006a050c029932717be0d54056821f035e2544173816312f208c43ee902b23e102b62e1869d1285014e018800d000a4be4209952328320534117852d02920bec183835503d22a12002c00d2a4600c4a0c87e9000a014c02c80ad05d6063c48e8721103e4a1c2a941a588363ffa0c7c0fd0172060e4d28931091e122c85740fd81fa060c24784931ff5060e6588fbe815b003402b805900a6548c01894190fd208bc056855f0a6e0adc11381af20561264207840d01ea32d2056c0310fd20b840564031801a08bc29582e7034a07dc0c18a85264e14dc170841d0e8a4be402a856300b212b4018829723de16743894183834a0b9c295800d045e0b2c170818300ce104c97d803527324a2c0c786370061063e026818f2269060e02980550306016414b41a5843e0adc0d782e70a56003411787fd04da219c2ac814d06aa0404a3585ab0a82104c1d98746832b25c439093150789003617383c1001a212c11240ad8dde02b47fb80b9230d050e17082eb0fd21bbc05688b080630b8417580310019048622187db068103f67fe900b091a3f1a056c2490b9100360a9842b078206540368143001a02b407e805f015604fc13440fd877e0e3493f40ad834a0e141df805f00da03f4056400d88560f040a18507032a01b4117821f04fa0e1404383bf02420f1c02f89b7004216d422d800d29d210ec9cf910503a509f621583c109d60652134d2e902d5050e0a18195845e10ac9a483c1017609f40ca8e5a8287054c0b1842b078209f42ac8509045e3b742308269024210b42af846b029a050c44c91f0885b15642158edd08c209a476b83c7024216241e0842d01964904a984461845e0adc2388397097e1072134c3f9085609a476e8caf078201b42c4802108761184069845f1d361fa4247864d1dcd162621592b3078109a604384cf150a) (q (ReplayFast.packedGroup 6 0x142c000417b8a1200020b2c7fd0001054e00085090b3622620a7c5690001051602c924481cb09d429840cd891e045474a409383ba067c0c8909080f320040004073916e066c29f4033878e05dca314001829e00cc000809301ca01cc40480790f5101ce0a280930a0a35bc3d687d501ca090403e80cd02a605140198073034e2a9c92940e5828a024c2828d6f0f561f9c3d688250f4e1fb439b8001126e00cc196894d151e24043b58dff04c2081c157896501ca08644654093819a190404981ee806700cc049c001029d00ce066864103de054c01982e90126253439b87ef019a054c039820b015e18e411b8fe0817f00242cb40a59d4a02e405d8fc729de3d0a049c153129a033432081ef065e01cc1a78145126e0c94913850512021e9c2f8834304c205943f981a913be029203cc14501b6489c13082cd0f7e1e9c019807902a6033422280cd00e6224c34f85c30d0e18841a185250eb61b2c3924079828a489c3d6882504c20b3406d87bf0a0a0a1c066833f011e054c0498079017e05ea019c0cd0066054c41c80cc86070e7424e425381ee094c18042fd951629ec3ae8a7c8517222c14542f580be48ba179c3d11d310bae353916885c30fc4689846e85b74264331909c85632fe447083330a1652649008bed0bb616dc41387b106e62d9a142d4b9210509dea398cbc8477117c2a04201847609345a941cd8eda2fda0dfc5e1133a2fd20dec2b111a505f61478ca082df223c3a04163865e1fbc1b38039016103ee46a86d481bf01fc03e8ac4814f129c3f7408ba69601ac8e6401780fe30ac0358c2d244e2dca000c0cd02a600040b781530072037c52a8145037e0c9400b94b701f6014404592270f561f9c14286a504821daa00bc1530072037c00b833f011e029c0b1416f82de005a07dc9e7028a1d744e040df82a6033400b896905ca275c0194017819a005c39b8505065a20f40738153007232e43d687ab0f621f543f388371122037c30f80e502fa411c3a08513001200042ed86890d0a16fc13983e481bf00e41ab82e5040212cc1b6814509b61dbc11f807d028a00e439c80df039a09dc81d40df828a000435482410edd005e0a980df002e00043fa401782a601cc03594b7002e03ec3b540df82a601cc0de80df066252dc047878d0ece051206fc15300e6039c41e80df0966187c072808b208d037e46e807d10220ca441e812b0f561e8406f88c6805312dc27f80dd089e14841a48807298a125c46287b50da61e6c41a812d08e60f6c2b6802906fe1e1435642bf869222e20bec0e509fa05f20c6cd25031901d603a8406826f330c09b86da856f130424f429d8c7a53b4084429791be3cfa10fc21f152d0a3e3ae802a851b145c61b41f583ea30b42f38adc840b13fc5f640a381ea148c25d85bd01b60b7c10280a305e61e7c37c954084fb0e9c97582be84eb1db4446426b8a8617041c542698eca09aa12fca1917fd087e1e585e716c5084e295931311b215020fac5e50bc62b120f6c1c118ca17b456c407580ea13ba0f5c77301ce253c82c41e9851e220a0ebc9f504be193a0e8c0db01ba2e520dfc0db028906c60049112834f00e403e808f00f1020e2818d63252e020a0bec61f107a039c83741438db6163c6554101865e2af2065c2fb25ed02b68068663200101e605680090b861a1c03c85a5291e0e1401940798b86002446a80ad00f200ca056c0e7107a3c6203cc38506ee1434442403382a6190401c803303de02b403c8001011e05f2045c64103de000404540ad8c8207bc03582010fea090403c40338a0a00e44c280090066170c05682010d12176c3438145244e1ec444895450d3e1c9418893ff0d324aec399849c815b00e400480330b861a2446a8737034e104430e80ad0af6032c4ab8e3280670404019800104821dac05380fa806704041749455065e032c05640098892111400484d7007200cc080c1a7065e00044e340798c8207bc00081a68067135c2e1806b088a112401c8009034e08041979455028601e40a780331d9a06c40d78995020207120d8c145069e0b240d88eb71a4a4f0498f8ec71d32112c76a8493002506c632081ef0a0a064c03f821314760a34481403389ae11242228009007201ac0d3814300f2053c1a7832f0402170c1db83b12a4606147149327006607b433681b10a5e55340eb82748363432c009941911fa0524a46883c80671e0401981750e4a4cd42a38543294a1bd20a1c4d7089211140048039028a050c86a856f01b63a1a0d3c08f067e058e0a281439cba548c86580db1e3102963768505028a35bc54789370f5a246c41281eb0bb616dc4b24009889211140528143099e0cfc04780ad07ca090416d81f505ca00220a1c0a5089200040a94123869a05a2052c44902a611142248123028a02941a7822f034e0cbc1b381b10bb6050c117832f06ce0b2403f864103de1414481816304c2120c51d41438286240c0df816283630c7c34041438c8207bc28281b1104e37d43a58143037f120c30441b18c8206fc0f741a7888a11240a289370c8207bc282833f02f6069c0d88827037f1ec465e41b187920294117844908560fb46ff85db12fe1daa0d3c74b0f520d0c30481bf03a105ee19f89030ef209841a18609037e10ca052c0a5024711240a740ad848221ca052c0a50c421114224842b015a) (ReplayFast.packedGroup 6 0xe9c05e90d50b861cb4004827502f60e3c1d385a9134e00e40a694a30cea0bfca52830705f602f402c84132232250412b428d8ec60a32195c09105a211d217fc0090b860e3ca51872d074e4c9c05e42eb94c610c452b42d38eba29620efca1f165619dc59b40a1949e028450941ab88b215420d4c3a7078504d61f081aa802f06a400b844103be0b4c1758a4304c230043ae813518050bae0a58a4f14c601fc096875d0f56299441b804f03ee1a7c4158a5c85a7005c0d482d317d6052c52742d38a0606a400b844105a6290c5fc826107150b4e0ef8017029610ac531862702ca297425d8a2505be25820efc017088210ac035826d03be052c01c8a4f14ca01fc2e180bf0362235451285db27a61fdc34f862710fa528c13a816525de0fac17292bb0ade26520efc42b04da06a4220806b002e2fac5218c0304c251041c58bf905a60d0c3aa8bad276e1fa425b81de85a709841c58bf900d6300c16985db05d50b4e215806b180651043d588370f4e224c130838b17f2170c33f862105a60bae3fb8b6485a70374281842b04da0f7439c882b08ee2fec26593b70eb62eb436582d30d4203c20d4c44105d601ac0d442eb86ae005c3b48a6304c204d424141a986420d5c220842b04da0534130838b0352004c9db84fd28d21e6c401876313e22f420d4c4fd0a420c84a3484b703be0bfa09ac42b073d005e09a814d0352110401c83490a5210ac095801305d606c400b86210f4e1ecc449950b0eb603bc36580f085d710ac0b28039050a30b46338c5300fe12fc09687a70f66420c30f8b8b01720baa142c75d0a5204d46158c5128820d6c06e88bb0f562cdc5e787e7014e2b6c5c484b9047d04ae1a48cd10f6a1e6c00b812b28821d74615412b985a0dcc5c540178dee005c0958cbd04670c945c541a98336110432a806b069206a456d81f715aa16f454d41a98882066c253865501be0cfc30085db0662013c398842b013a24f40d482328257327409580db16e508ce220806b05d106a601c8985120e49ec0d482331ac60cac3d380b926d908ce1c18b72813b066c253865501be0cfc01c8135015e2464119809d201e0e0c58142338652420c14287b504661e6c64e8b2089fb1d8c629444189fa1104215843b0336141c26b8c568a0f13f40e085030882141c53083490a1753141e544fd887a13f2283c43b0856141a27ec441087610ac27e8a4f0a0f09841cf44fd888210ec215813503361cdc26b8c250eca00a4615896b029911062188440887713f421e843b09fa10c46328a61065a32743d387b30a0e201c009450789fa10c4632832d193a1e9c3d9843b14c210ac36b950b0a0e2f3407785098dca03c221dc14b087613f42188a19087a13f2283c4fd086210f4632875d18c513f60e084370ebe30b222cc4590d220faa27cc2610291113e51981d10eee1dca0f0c44f01ba04b427f81e086031d7c60140f386022f640798a7089ef0a2432b90b689e709040b044eba0c2199481f44d998f200a453e44cf9db6261c777427192b2268a131c0af03ca0cbc1a6824f035e171c2cd93cf097a48820f2c263015d005610c9499147e00541c2834e802b00547aa9499147e05ec10c84d703ca0ee41c3858328a2004c05780e704e21fac0be81bc84e302bc1b2894b0fc212ec2ad82fc83cb05ec10c840b04320cbc267827106960d9c0f2835484e352640bd821909ae004c26780e7002a509c085835502d602bc0f283b3031e09c2267d49902f6086426b84cf0025135e143820a899f00549e5949905fa0b2407a84cf12ce12ec4f544cf81ea021c10c83550ae20794a2880af099e1f8499a8fba899f156c355895889830ee42dd84b38bfe0d52129c0f504a512c683a8665208912be01c9250894f52dc32a808e893f1d7c633449980721a1a249c0b1111616ca241c5df0bf2300a23fc3510bed10b6216814e819f115c06740a394862d940518c0088e71db455c4471833603b2236c75d148111ae3b28c008387186430a81d90385007e00f85d688cb05ec205c40b09be082a230c26108b700e40a641cd839a0702225c33507661a22224c627186a19dc62841cd8ebe0732223cbe50eda2ed2222c4450e325442222cf990e2e3dd2221c09f013a2c82220c43703810bbe2db8821104e1ecc3d882ee887710ec0e0843717d510ee21e843117fd10ce22b840684771f0c50580b71cce39640c98e5a80672a14019400184760002045c08b0001084e1098000885b1a34000441da9ee000219ac3350001106e2ec800083ef07dc00041338266000220ac5cd0001103e2a08000881b1b440004407a67e0002018c03100010df61be800085970b2c000406580ca000216ac2d50001100e21d80008033006400043f7880600021f6d20300010fae23f800087cb4d3c00043df90ce0002094c129000109b6136800081e303c400043dba63600021e8c79700010f3e236800087831dd4000439f87d600021cec4d900010a8e1518000872f1fec000433b867600021c5c8e700010dfe317800086f70dec000436da99a00021aad2c500010d3ea788000809f013c00043419a12000219fcd5700010c9e9aa8000863f4d2c0004311a50e0002166d29b00010abe9058000850f14ac00042758a0e0002130c52d0001052e0a580008433110c000420b8a7a00020f7c53b0001069e29c80008337))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c625428d8ebe0a321c1c6ef03d23a92008c17b0a32484407c8011079a50a21c0c3810ca2198c8b64381a2c6192c8b2435b886e502a1a1c24b087a01fca399448862b1d7c3b68c0286231b8c3964089869a022411641f58c36267c14a8f9082571b3409541ed83ea07b2183c9e524850a3e015875f10990a161d4814e82571b645e140a393da40b204ec50312c1005e1838009002e05941e78315060e12fc00480a30255005e0048285073e09840cd80a3060e053400b84bb097e027200bc009050a0e7c13080a30336005a142c0a3060e004c14284bb04ea0e2c1308016850b004c147814b0621028e1428009060e05ec1a0838509ae098405194b700260a3e14783158eba314a147c75d0d562992051c34104c200240bd84d7060e1bdc24193e906361da40518bfa850b0c5418386f7029a0cdc14784bf097602740cd827518a60a14313409d8072002426b80130a1e313452e86550bea100456a836901390cde004817b0682106c26b84df055e4fc4195d2f9273d0a3e004812b862a0a3c13a8165002f053418380170eba04ac1958a648257005c195812b00250cae004832a851f002418a814d002e0a3c0cd832b8caa129c06f8f8c851f0c1c00480170eba314c14780dd0c0d0c5600483070dee09840a5839f09050c4637b8482860f006418380db17110c1e18a830718020c443da879b193a32e461594b718cd0c46004832b02ca3164188880714c50cae1838c0118a20c541958adb00fa00e418894690f4e1ecc0738b8901ba298c0049083012a0be4a678fcf07050cae1838c010072314418a946901ce2e243d888910f5620dc27f8009063e319c30f84b92a8a136c14185db18b231c4077844a862b0c1c600832d0652319c56d819b0ca90c46183814b18010c1e3b18c67063e2b6c19e824500fa23945c442ff84c20f7a165c14b021502ce18380b2842f3be410b8ee2851f01fc616428d80fa01fc56842719f321bfc7cf42218fb60fc4047421d851e075209fc14d05ce04fc13741b981ee11b20d8c269149105be3e384d114e502fe06e8270817b548c2c240598a0a05ba00cc019017e0024136814d06a64edc02c94a310fa0ab405e40598362002400c80bf029a09841ed80588363170c0048019017e0534130834107b609b49db85430ce902fe01c82e5017e528c2bc8414832708a41ed4149833a126a086cfb51fe6046480340fb869214d440340bd8b8600241308149139224ba02cc00904da170c0358261276e082c02c92cb0a9e1b8c363887c80b30c4409e402d866e52c200cc06b001202f40868059050e00640b284c7062a023c01680fb02d60a0417d82c9017601fc23a81c5068600e4146809081f700240b280e6805b016400c80bd00120a1c08684c7062a023c19a83a302ca170c0358193005a08bc01c92fb01f63cf47cc81151e4900b60c9810d0012016419a83ad003202f414384c7062a023c1c980f10d96059424385c300d61bdc05f81b105961884139871f0ac215f401680df08ea14941a1875b113622743c587bb24ae267c0a580fb016a0882016cf811ea63e647d0802d08d2130c41f8380832704340048059066a006405e8287098e0c5404783a301e21b840b2806b032602fc0d882730afa0874028804d0176039c0dc421d801201ac05e810d00b2006407886e1066a0e8c14384c7062a064c0d886210d96059410e80df08ea14941a1875b113a1eec92b899f0296067407d42218176108a10ec009066a006414384c7062a023c1d192fb033a28f20c9c08f02ca08bc01c841325164bec07d8193037103ee19580fa83733c547a881151e5d064e047819f032603ec78b8f61022a3cc207dc09100fe0cf41464059817a043402c82ff123a03ec2308340832b272442483c481f70d0413085c30012016440f806b002602fc0d880fb080a06e410e822103fe06520dcc91906b60eb41bb865b017206e21bbc0b5017606921adc919075a26c428d80b7084d0bfe2e18009017a043402c891d00d60bfc128835b29464c8c430898e85ff170c004881f00d602fc0d8898511aa0da430e82730a324b2c34c8311093a08a410540598b86002443e872d00b20bfc965838f280a0ddc1ad88d4871f170c396806b002600241c7840506b606c41f0892103060adc05d83e3882211641f18f8488b3122c31d44119e863e7c2468f8a87c324641d683dd831e0ada1c7c5c3095e0b9a17fc5c300d600242a78633062a126433f8411068208a6130814c80b3170c0358009078e0ef47198059028a153c33f831525f210441a084df055d04362e1800904520434085826106820f6c17f887d280a04f217fc91d07c2207a114c5c3001208a41d38e48845300242e1872d05fe0f1c114942a85ff002443e85c30e5a059400c9405254a08a60a582e6817b170c00480bd04520bfc1c783c506b60f721f0c10d02160c44130820a87bb170c00489c503610e3e43e857f001209b403583ad006a053c18880130416098408580af031e116c15b42ff817a170c00483bd05fe169424c82e685ff170c00482fe86b700e41734229845200242e186e105ff269c01c82e701790bee5238e648453170c004891d103e0bec130834107b618fc114839085f74aec00485c305f502f62e180090e5a02f426b820b2576098417dc499029902f62e1872d2946002413a817b071e) (ReplayFast.packedGroup 6 0x94401c817700421fa2043c02306ca014202ad4cf055d00d622f8212806705240f14023804600cc01a801104324b1c0338849070e089c02a827301261fa40448087056d024e0bd84d68113089c3f4818f010f11fc9ff4023806600d4008802304320d3404392c700ce21241c388f508de01540b985f7095a01240ce849b0de1021e1a68033006a0044011821902f6548c963806710920e141c388f508de01540b986c1137e17dc25682b70a1e02dc2028dc9147902161a6832f030900ce0088219077a008e10c83b90066008c04282270fba16841a8862a810b3eac23240338ae20d52011c27302a500860ee8021033e06648698097219d008601080930322452424691408043446c885848d211100460108011004600cc0ac8085075a08641ef828700ca4c5411d408580420eb40088023006605642d69291010e014617f814c8067167c1d582af059a0f3449c92de8047004410c802307561192011c01100420e1c01785ad004500be0bd80f9079a03fa011c019010a00841d6815905da4a42010c01102fa0aba008c7bd004602240108011043200bc12b83c7070e1014139867e805f008c0448021002208641e38387080a1a0c1398d250065008e10c802102b20044044802f078e0fe41c381a104ba01440bd802300ca4bac2d68d250f06438c4ae88310299008e12e802328c500be10c83ad005e04f2044c7bd004202140088159043205ec0a583c703420f7c26b840527e2529c032833f248a282c044828e810f0d941cd40858432126401c85a511ea269a010c011043205ec1d983ab0041017e0bd80f9121a1712010c4d710d5004610c80110042167c25940218f7a004410c83c680230214043821902f60eb41c383ab07f206ac9758137075a05641d5817b0432021c042838707f206ac9758cdd070a008402f83a501f200440d9877d045211bc4ef80b080430eb40ac83ab02f608640438085070e0fe40d592eb252200841ef84dd04c2100c50592a7019906ae1439505074614644c1415982b208640bd859f075615dc07c83cd0872079c1f6417d89be0f7a0acc1590432160c1e34145a7b60f7a0a1c0090931038e0e982f50bed0336a3180b90f850146066941f00a2067c76640cd9d563b7c0ce8ec4816b10c476d40ad81ce013c13c891f04960144743827b03a21dc439d40ab81e60e0a050c443014101360e6806d06ca033402d81c105ee02d4047804d051a02ac328865d1f4902ae7c986451f21013605a80ad00b601b412c80ab039a023c17b814b019a08bc0e08215088207d407191a9009a050c8c18191228d050e0f6834906b5038e03e8e62816b02b40e6806d049e18940e6814b039a01b412780ad00b6070417b80b4819b02b40e6806d00b6070417b861b0a66093c0a580b58882098c34b828f200102b6036805b0382073417b814302960d9405a80ad01c619748de918d0232045c066907281c746048d58119022e4184066c3f7051102d60e6806d05ee050c1b2805b0382195c33180b5230646b408c811720c60fdc27b40b580b60734036814b015b186c12780ac80db01b402d81cd01c6033486a85ef0169050e02d838e81c70734066832f00da052c056834d030902b602d81c105ee02bc058828f0d2e02b2066c08f00b6186c0e082f70156091c1468290816b0cbc2a440ab80b607043af8ad080db016c0e082f700da02ac76486510cba3b442998ece815719a432f86531de614cc77a406d80b6070417b824b2a25016e0e682f7007202d403684990d12016c48c814b019a079c169814505c60e6c05583f30b4e03d487182f280b7052c01c8499110e050c34485db018e0e6c0f3857d1936016a066c0b50032073401c82f70296295c48c8145002603d414e82f280db07340a5806c81571d7461f406d8b7e16e428c80b5039a00e417b8985019a01b4071805a80e303d43e787b70f4227a202dc03906ea0d741b081791096016c14f8071015505e60e2828101760bea071c0cd24762f7c07140cd816a073417b8179019a00e42b78918819b0bdc0e680b5028a004c01c8919053a252c06682f282f3073401c801905ee02d40a280131232252c2b784bb03560f820a2c0391232059401b804105f102d600c81cd00720bdc05a814b028a16fc1d9952304da05e4186828702ca12a447980ef00aa50dc86882b90a260ab44a2817d18960a0c5be430d85ee073401c80b5029605141d9952304da05e41dc801900261614941834f28ae01041f088fd0cd60b4c25d80b90df505e60a780130b0a0f720a2c019082205e430f830d039a0bdc24c8411016a052c00c827502ca004c1368017028a11f420a8a57013e4cd407e4415839a052c16987010dfe211a208c6cb061b07340a582f70932188418682d3069214a43ad889d0f7607f400b430d839a052c00c82f71896295c1a485290eb603ec44b80130f3605946878c3482f307340a5801905ee0c346258a57069214a40bc8165002609b407a899907d505e600c8c3514ae14a41a48c4b05ee0f8407880dd02f10f866258c3514ae0afc61e40b5839a21240a58bde811b3c847d880b5207d01b60368bdf04c602320e6c1bf0032073216dc2db0cd2199485a42f78012073400482f703821d7c1f042f785ee0d2400481c1085630b4200c09f1c321ee43cc801a85ef002417b43e1829629621c7c1c10eca)) (q (ReplayFast.packedGroup 6 0x1a5434982c7043601d403283e311a23c7c04684171e510216036802b00ce00e40048369010626140448019069a2464171934906c2187c0cd833f0bea07dc0af80ed1ad604bc174406d80ce013c0418039002e002403684311f2a1c2c7c6408380ce052c03380390056022400c8017001202d4041873703360cfc02784a701160da426b923d0cea23ac477843105d600a461e408380ce00e403680b50056019c00b84310792022401c800901ba19dc53f8083141e02140738e8a816b1124044c0190112019c004803900560cfc02785f506d2051a044c06700120f6c28a816504da052c015834d0072005c00980890976050c036843100fe0f2433b8a7f010604cc5078489010a06bc1068eec8113050c0338039002e00ac004806d086201fc7778f8d010a043a033c01905da0534130838b00321b2400b8009073e187c0f580e7001204448278341011100ae033802b04c200241cf4067805609841a080190056016c03f8261016a0e2c0a295231b920524094861f0d92019c78d414982520bb20a2c05b025201fc00480b51cc6022400b40b58252016c00490d505da1b2405a80168253052c01540bb84ea115c2d7402b80560532044c431037d00ae0448087005602240fb8019002e08743ae81df0c5a14941968591009900ae04481f7003200240b280af002e00ac04380bb025212fc53f8677189504a65a081cf186d022601c80af002e0024094819b063e01aca5b84a70112022c0ea81df046e3c12044c0af05c605141b784bb0112267c7864145815e01ec05084bb08620822094c019015e04a410e80ba825304a40098017097607540a181df028a073c52b41458f9e1ee43c587d30099050e1c283368253005c009851f015e087405d84bb096e29b459f8c7b068e03d4a6580db172502ee01c801700123f944a58fff017610c4786804d299e0cdc1dc8128826b3ba409a8e6903963baa028c0f503721f1a002c019000a0144172836502860f3c04381650876039c140414382960f141e3801902860714140866901e605e498682f28287039c23d847924261c92028c005029a0f1c1bc801904c20e7c10583db07be012c278804d00fe0374a2487ad104a0fa418a825e800b0014284800505ca006416487e900a209841a9839f07b60f7c22784f90096013403f8095001a12dc0b3405191d2001600c82c9000a0f3c1cf826105ce0d94aa9858700a223440a181450e7a29c20a2c2db09d610dc051414397b22f2421b84ea80a30d9400c8145014603cc07a80f7086e13ac06d8a22800b00140098143028a01440c98019009612dc21d90b2828b00641b2952305b6432c0a28fab146625da0a2d523219628cc80c901501763c4a002c019066a03c41d1808702ca4cb421d804d000a0d9420986c0800b006402580dd00fe51243d68799000a03120a1c0190592004c129826102960f6c1ef804b009a01fc25b80dd28c9012e025876d026d04fe09f84ac826f1d7c60640ff86161d5a07ec3c903e5038663184bb18ad034e08594af01a6053a067ce771cf6046473640cd819e103a05bc4bb2365025e19080968157005c5ff409d8942484a044cd530f9d01e61ea882a80bf017c7e18ff102263eca02fc2f10232045c7d4402f84d229ec3b481b08043070404e83ca802b1fa4027801280230144010801102f6017c10c83bf0aea052c00a8017003216e4a5b803902ba00bc07c84d711ea004c34286eb015e175404480e1065e12f200ac0870042004410c83bf0712017c2ba807907be138c00a89390b76002c00980ab05961bd40c180e702d60d9412982b70cd202b65198e8081570b941a5894701ce1b1c0b5872921a20acc039836325a64f6412c40158022008402f821900f20efc1c4808707be02ac25a8015009e538c07093da81570efc2ba85c512e2514449580ab06ca12d44a380ac81570b0c11282170ca202aa049cad32a1601f4a8187b880bf00840088219078900ce04f84f480430bfc010402389024074019818a8043021c01080932a46161401193270032005c10c801100be4bc404440938fd252dc0094089830603f40ea8419012612ec8d2405f8042017c0a1814c80bf08641dc805e8043021c0118219002202241de89790042548c9638585029a02c407f824b0701025e1968c1e8043021c008821901120ef41c289790046548c99392c7109a161406680b10042025c05b9499046e004c59e8b35034a12dc40d402192f2096c12c836529321cbc0098fd90041033604395230b0a008c4268089002208644bc92c7264e0ef41c28379019a02dc12d80ff84b20d94a4c80130b060082066c967046e2d1459e83770976078205bc583137d025e0bb82a9137d024e36681d481130ee410c817b0816533c10c84c1002a053202fc0190b7216fc02f4087850e0f7a011c21902f6135c17f802280cf04440f5402398ba008a02ac2c3230a155c14540238046086403383b900aa1194416835480ab0ee4011824f02fa0152033c0232a4616140438219002205ec1de8979070a4b1c03380890126093c0bb874700920084009850f0bf610146e480970b460b0c39680b7086e198c0518c59218642a438390bc816f07a462b80f314e2027c7e34097860a09549b280f315d628cc03e8f128127004401180872a46161410c83bd12f24b1c1c387e90042242c6ec81448113) (q (ReplayFast.packedGroup 6 0x28e2029c00b050e00cc269850f0bb6005434f83491c320bbc3da87e500a62ddc1038bbc80a70a1c00980150d620042019c02b050e134c005850f0bb6004c1148261004a07a421782ef069200cc04194990d9d002e01581a7001500a63258a3280170a1c114826100ce016400595530052014c172810b04a642ca029c22909a613748bf805305aa089423e935a80a70a1c130905f022642cc05e8eee80530a1c13084dd0052014c06c811907d601ac76d80bd214901ae114828704c20b9438f8723021601aa029c22900520a1c135826100a60b940859019000a11ec66285bb2422060a029c2292aa600a403c804d050e09840299019053a01fc790405384520b549ae8224805308a4aa9826109c6138426f84d3091e045c08a848d04a60b94827918722ee11ec04e400b80b2019c37b800b0052022c40387b50f3602d46118373170100a600580590116019c37b834900522454a6281c10992188c029402987961d7c16e802916e9002e02c808b00ce002c04588070f6a1e6c05c82bf244e2e02045c0e704c2189c25b80dd20bd002e02c80670a2a07f407a809f06921ed43dc879b0f16002c36580fb092e188c1e58111114e31e2005c28704c2043c005810b0e9e022a005c229050e09841a582e50e5a1ca42b985bb00161b1c0aa88cd25d603b203cc28709be1374a7c840d070a11ec1954059816e019c21b805903fa1ed43cd8441011a01e419283ca811b02dc033843700b207f43da879b08821bdc1308111011a1362088d49907b228cc054405988821bdc114826100b2189c25b811109b2013c34f81c70795044625b851d07950166130822909be1374aa9833b29ca29f42ed83cb065a1a7c02c40b78882019c1148261016e044409195530251048e13081110c4e048c51241298ebe2992091c229096e09843af81c714ca1a7c02741118452201c3da879b0ebe02e4aa9823300f102e640387b50f361bdc0148c5329322b4c0e48b80816f1bdc1308a61100e1ed43cd80b7016a313a05bc2292aa63194046d2270795019e1308067011a318c53083490b7a0f2a046c76504c2298c40387b50f36023462880b5857e00a2046cb89064a0dcc03c8c2a80cf0a1c11480b9016a1b2c377888b09da019c04684bb05c645fc1b282ab198a45848a181972355023611482610a2a29ec04f834901f606f43ef812315ed019e13084df09ba11040468a7b03fa03d41a480fb092e1ed43db841718ee1e6c3c494f9081a019c3ac408d8882023425d80f5047203ea046c3cb04c2137c26e84950eba189c53e94f9011a103205ac0b90452098405a8441016e29ec36684bb05fa013ca4c927b141a447a05bc44103fa03d41a487b50f6e1e6c3c480b701f6105c1e58067298902de36683cb064a445403c8c76816b02e413080b5016e29ec07a809f0e9e043e1438261090902de36680b6816b02e4130810f14f602d405b410f8692014c264850a81730a1c13084370c4602e40fe809f01f61ee4365878b08460e4c0c180ed9ad6275205cc2870452098426980b91116029c8d784bb096e2a2c313804f066203b494185a9145e0ef406d847920c902e61148261016a46ec8d991ed23d62a2c3b284b7145e0cfc027862701b6152c23c9068816b0a1c13086cd145e036c05c80b503f61b0c82f90650916128c82e40b5850e42e40c180b5203102e614380ef091e060c8d7905f016b11ec92240a7850e2422052c26118b90236a4c88508117108c10c848b216502260d39000810b0d9c1144083848e229203cc219118501561438054805f00ac017407188820a02036c02b087d01ae002872c80cf131418b405ba1ee1ae402d4065839a2fb488a87ab0fce036c0cd814d00ca24ec345869f047e2ad2032c02b039a016c34f874307fa0984192806b073e23dc0e0842b17da081488a807915561e9c3f48bab105209bc081809526122fac1c986230845016e2ed83e516c60ccc06d8ab501220d64054403980220702012c02502de1d9401580f2804b016c08586ef06ca42b4171803900ca086401290ba80730d9485682e306be00e41278163037a431a012c10b00b61bbc1b290ad05c600e40128c83061e2f92032c08f239a3d0a012c65d0ca2198c01290c711d6430a02dc6ef0216016c85d80a5213d016e08586ef213e086402d90c3001242fc33281c10e2a038433b8a7a80b70eec752405180561102019c12b07cd00ae004802b00ce00e402d88c900b6021c033803900560144019834d0032052c0ff82e90165014604480e700ce00e401980190596016ca5b8013029600240288179066e529c17940338032019c0a58089002e0194019809f01ba189a019c067007200cc032808900b652dc30f814b02c209047f58c5d1da500ce033808900b652dc30f814b002e12e427a80330022144c038801280cb019c01c808900b652dc30f80e70296005c03284b909ea00cc008851300da004c35186ab15cd01b603e82411e3252847d6406580ce052c01c8009208e419c05c8fb718ba3a4a02dc05b0056019c1a68039011e18f40d7814b014e048ca6b92790445016e032806d00fe016a036c0830112019c18f814b133e06b435581f706710196033814b00da022400c861f011200ac033808528ae3174036803900120da44c28019069a005c398819b127a0cfc19885f503ee057c07680bd05d2) (ReplayFast.packedGroup 6 0x44957841d0e3e0ea41bd40118016115c1ed827500120b5446d84330e3e0a12004c00b002a0f6c00480310022007c165814b015e554c16a8433076e01aa00fc00b006200540a580af07b60024aa983df007e10741d8816b009a0a3c2b7807f003d00fe00a95530026002c00a83db001200c405883df029602bcaa98011009a0a3c1298fc500be203c06c87cf25aa5122018c011007e212c3f780152aa600c201fc7ef002a554c01f803180160f7c0478030807f002c00a801105961fbc1a683db0012052caa983df05aa023c1b684330d760ed44cb81b700c608bca7040158016005439783df0022014ca6e803f21de4bec1e193132521014e00580150e5a1cbc1ef801100a605ac0a592a5280a0162029c05500a60064008814b285650b4147805e80ab014c00a872d0e5e159c2bf805500b306a40b540558016150c0a583df0fde023c029801900224a2c62e804d00aa01640594055869a47ac11640538016005488c872d0e5e0f7c00c80110e620cfc0a583310d6e014ca9190d5277e1cac7f180550c32174418c800b07be005439691190022052c39786b700a6548c86a833f277e1cac7f1805500324e2412c822a80ab002c198819b0e620e7437084630626204a029c16b074e4a9401cc3910785005600580110b8216ec28c803900a6052c16592a500aa0ebc0f7954d1272005419f804f0662173c99285d10e3a25740a78107134201841af8072802b0054008803900a6052c425801900ce01ae14780ce80cf002c1ef8015002200e40268019059601541d7954d0296212c14c85bb0b820d343f7864929c20166117805880ab002c1ef8019002a004401c80530882133a029c14b285500e6005801507be05ac1dd90d5073e00c60198052802b002c16a83df0b0e537497d80370029007e36e8e5e802b002c1ef80331cbe01ac72b401180160044372872d002a00ac2e0872902960d2c1ef82d500720f6c1e7826d006211041d586c707ae07e48f6804d031a088400f81d68073002c00886e50e5a17042dd8519002a0b54082872902960ebc1dd83b506fe053caa684d509d21b1c1988b19073a4dbc18380390aba189a01cc00b00221b94396801505aa0eec1ef85bb0b821ca41d7837f2a9a041428c814f09d21b1c1ce833f25ba1fac1988b19060e13549b78737076a10ac07784870dee0d5c4cd855d0986024c42088a30c461dea00ac4ad075e03c2008c34b02960054466801100aa00ac01c40558296005431e92f90ade05aa01cc00b0296005401c805300aa05ac019839f073a0eec18840558b0e00ca029c05300ce01549ae8e5f00d7045c7324067822a044c7ba40539e763cd408c8e5726ba015201cc14b002a00e406c85870026186c0198297052a201c3da879b2892013201cc00b029600540b58039067e013c1cf955316321adc96e842b045e0eec1d88053133e0d24a0580de80a701544688a330c86192c02940559e363c4c08b8f2280a73e747a0848d1f1100e6009861b0066278414a80f51e763c4c08c8f34806701fc026401580160d2c1fd8d6b00320f7c14e8039017a005401987ef00a608bc1b1805500c60cfc30c85d125ba08b2031c04d00b3186c03f89e1052a21740f6405582fe060410781090a32049c15a4053801600cc01c81ef07be0a7400c8d6b06962af470280ff00ee0f4c06584ef02fe27da019c0bd00320fec0198101055226aa019c00b00320fec05e80b10fd61594407852307be282403f844101de08bc0198259027216ec1ce828e807302f4005839f07b60f7c00c81fb12b600e403189a9242100e6005839f053a07ec00a8391026a0132019c1fb00661cb415d9290802b0d2c2e0872f0e5a15fc1598014806705d42bb85810e5d005613e83c280170a1c11484d30016143c015803300b2015426682e511a2039c0d3801500a648844758310802b0a1c00580550026005435880590056134c28785db04c229c4177803880ab069c143800b002a004c26f805500ce01aca4c80e708f221441f64055834e0154019802b050e134c005850f002a08a413091ed05360e6435783c5017a31741618365092501ae01582870016004c26e806729321bc403594f900aa08a4019834b00560a1c269800b0a1e00542bc80130662138c27088d10d8a41e482486950aca0d94108406b80ce069c02c802b050e002c26e874f29f2234483680530e02320a033c1a700aa08a4019834b00560a1c00582610882019c0b48221067223ba033c02b050e002c13080af0162159403d808880ab0a1c0058015247a16a4269850f0af21a443629563250600ac445822900660d2c13084dd034e0f1423e805529fe065409e856500f60e14220808880ab029c143800b002a134c28785790d221b1494181a7247a16a41e2806709ba11f4ab1802b111608a4019834b04c20d9405282bd00aa49ac2b2807b0219019e1148033069600ac143800b00260cc4269850f002a098427184e109ba034415683fb010a53e443a4059850e002c5c1800b050e098452e802b002a1a7c269850f0452036c02c87a70f561ecc3f3827f21062cc404a82e1047e2b5202cc2870016036c009837301523094a4c8ad480670a1c00580150d3e098428a803314ba028c5e4834902761ed43f282071705014e21b862320c900ce143800b0066133400a869f04c2014c5338a2913a2)))) (q (q (ReplayFast.packedGroup 6 0x76030804d000e00043f4806f0156007407281fd06d61ed200ec00100de013428083c90a4a025c00e81210f4e1ce43fc844d276e02945558110803b000491381108027001c0008300801f1d8c01a4007800e004c007801d006602cc196814b02020d249f980870099007600e802f8296040200ec24b0ebe0d241ad8c66801f01b4003c01d0fd200bc043809d02ca001404480ed0d6a1af40cd8731024a115c03c85cf1112080c9ca80ad01a609bc1d08007001e018c87c814f057224fa076c0290eda0452044c017011201c4042832100fe0cf409088e50bb600a4076409d802e00bc043809d0052176c078808900e20c8409040f18052176c00b811301e2020e09085b70642209c15887b10259005e041801681831db4038409d80a203b48e6809d025a1eb43cd87991006030404a811504de00b40844115980202245fa8235158100b6190802c813b314404e8c35046a2b92017c02f0116021c044803327be1ed43cd93e500e100be0438051005e020c1a4840081e31db45fa40b194c6295c11a8a0e81071db4235401d82960cfc2ed801d006602c404582ef010e01c200ec14b003a52640438c5914e62bb41a48082803b0cfc02785790bb6052c19887310336041408a801d004e023c8e680cd25ba02b42aa85cf01e2017403c84570d8903c60db8555069a08b40ad82c506ca03c43258f9d1a0a3dec53a811703463d02078cf9919fa3ddc53a811703463cf200ec14b03aa02bc0788073003a023c8e68f10822b316453982ef187900760a580af03aa01cc0788d31067e013c2bc833103be39fc11e8fe906be076400e80bb0d89044e3b6896282232dc43af8084821f15bc20340a78eda1d8c05340e38ec6038a086c32721f2238a085c0dd026e028a015c24d048a006200ac02b0029002e00583da8177002c05d40e180560382084c02b088d00860158020809700ac02540978056025a083c02b051d0416005839e81cb00ac072410180560bf207fc02b043d03ee015834481ef002c1be40f58056099203ac00b00e903ce0158a3281e300ac0de40ed805610d2071c02b0401035e015880e81ab002c20f40d3801624a2068c02b1099033e0159122819b00ac0ab40478016011a065c02b1afd02fe00593b48173002c92f40b7805647aa05ac02b12dd02ce0158c8e816300ac64140ad80561862053c02b17cd02960158bb2814700ac60440a180562b8a04ec02b18ed024e0158a70811b00ac524408b805629ea044c02b1839021601583ca80f3002c277407780562afa039c02b016101c601581c080df00ac60f406b8016082a033c02b0ba618d2031c00b08ae4abca4b84a880c3002c1ef405f8016230202cc35309f100461a88010802f005c67340558056283200ec19b00390096000802480a700ac347401980320f62021c19b09c901060cd8170807f005c627403b802e2b6201cc017166900d600b8c648067005c631402983361a2a013d499054500562bc81c280231a44097400982a20a12002c36d06f60e341d486c3019900060a5800b00120b9400c83df000211040029553099a013400882c90a060054013867717a21e745c540278a4651043d387b324ae464c9c58b5a802b00541e5938b14f9005600a8a31003f092c149401580fe140c2f194410f5a20946fa938b1449004607980f701ea290403f824b04ed001600480e700020b940858019000a0d940e28011049603ca008c00901ce0d940e280190496039c05640058016000400483df05ca548c002873103360cfc02783310d62176c1ae90f908c6031c03a4005801600240088001002600141d883bb07be435407382e502160064815825300663d0478980290c85004600580010026001400483b107be4354172810b00660f8a002c00b00120f7c00c844100020b941ed839f0296039c009810b00e2001439083b303050006005801f002a0004004801101ce0f7c172814b004e084c989803509ce13a406a849d011e254c256816d0e3e013c0194027801600241b083650296007c000834d00220f7c00c82e5004e553401d84ad029e034c952907b09d2089c96991eb127200e201dc00b00120d940a5801f002a00041a6801101ce0f7c00c82e50e3e17dc027884b007d009e005800906c20d940a5801f002a00041a6801101ce0f7c00c82e507460e84013803b0e3e17dc027803f8fb6013403f816c804f212c14c921b044e009c96986348077002c00483a306c20d940a5801f00020d3400880e707be0064172807101c6184425583af0752035c27384e901aa2684392849d036a49ec0478042803f00041a6800900320b940a58365285631740ff898b036e17dc1138d1d09590056005801101ce0f7c00c80411466092c00a800b00120f7c86a82e502960d94a15807f14790056005800900220f7c00c8a330496010407382e502960d940e2829900fe3972000c14b001600441ef80190002213405f83430141000600580af0012006405883df05ca0004a1582991cfe282403f8e528003002c00c80b10022039c1ef8031141201fc00f90d500e2002c00483df0022039c00c80b10062282403f801f011e1b9c1f782e5002a12b425480010e3e1c8427384e906ca0d841ae892d00de25240ed803a80633f1480381151f69007e77f8f0d022a3bf200ac0090dce0ec41d7836511510046005800907b6) (q (ReplayFast.packedGroup 6 0xc0804021802e02f200fc01f06fe0ec40b2401f8006187c001800d067e0f3c2bc83b1029e1a4c362401d8006187c2a2833108e1006e027810080330094003800100061b34217401782960032009c45704ea004c1cb82a5053e01d2009c2a7054201d2007c2e31cbd00360008765001a003c009804b002e0002009c00f012e00343cf879b28d2012a007c00d0026003c05180190f3e1e6c39f949900e10066000800f001a028c00bc0dd097e52b2009c001001a0b8c00780a300ee12fc4d6400d80021da4030807101560144281807f0792004c00687a70f5a20a441283e906f20dec34f8017014a2aac0424017800e0234081826f083a02541c985250841004e00380030002018403880ab0792140c028808d0fd212ec28f80f5010a0dcc08e80c90f4e0294077882900b2025421084910ff100361b98084800f003400386770025003e3b48000800f001c0078000800f018400092e7000e005c171804f0d6a0cfc3988275011e037c06682030032115c03c898506ca33aa00cc00100060334375801900a609c200cc00300021d9407040178002001c00c801700fa1d9401d4017800204b425f8016803300043b2803e802f00043d587a101ba52b200ac00100420b7c042400788520004003800f8eca00043ae8034800f001c028800d0156009c01c8529106500363b28000800f00043ae80010eca526401a40038dee000600380010006003c0a5800d14c6201c3da879b1712036c1b980a91856526456d400d8006003c19f85db0296000400680152932009c52b8a1f0a0601fc28840158002000c0a5800d01160184058400d800e027c8c987b90f320034001800f067e176c177801380c201c2007c00f00060004017400f8002003c24f8032801f001c29191930f721e2c04f8013084a003a009c00100260cb431180b28027001c8c987b50f363274007c0610099003621b801a8007000403681050002000c00b876d16de0c940068219022900360009499005200345fa40038002086404440018026003c00180610002005400c805b00c900660308003001e004c00a8001000e007400f80190652047c09088b50145007e03080070006003c009801d011e0004048801f21ee23dc2ed831b0241007e3b980e71e4612dc4e7401d8792000419385270d3e1dcc15884fb03e10056000808516c601fc11a8a970a4e00a42ed80828027003c0008b650156018400f8bea801f003c00180070eda021400983270a4e1a7c3f1803e8027004c3b6800f007602040158085067a2392009c0610181003e03080c10eda000c0428061001e01fc0478019002643dc2ed833d0811004e03f808505b2039c079805e801f000c042831d005200362ed81208007000c030804d0eda0cf49f2879b10060b5c042400380c20134000800f00a201fc0018cbd0f4e1eb43d9879903fa039400680c48007000400a804b00c20134281807f001e0f24003851f002601bc311801d0f4e1eb441487f9104a24d407e844d08a611542db83e90132026c24483950bba0de40018407021e00f47a8401d8a0601fc000813116e10056030804d0a06001c000800f0e7e162c3d340138026066c0008275009601840288007096e03740f7905e802701840cd804d000201fc13a804b00a2001c01b84b703de3e32007c0130eda003a009cc030ebe02aa003c061002a1db4003801d002a021403880eb0075001e00380010fd2004c00a801d00820f443b682d901ce023c03880f300fe017e791807f0792149403180a106e6140c3d387ad0ff2209402f4063867a34f202fc46707d101063b68084803b001c00087e90082004a00ac0070026000400a808500e202ac00e80770052011e2ed802d864a048200ec015000e00043f480130e6e1dec4508085064601c4040800107a2028c27d80ab0792149405a87c902421e9c2f587b30ff207f42268451011a00b42d88046802b001c00980010fd20f4400a85db0c8a00a404880ff00ca179c55b84730a4a00741e487c909fe11349a34015800e00043f48013002a017c3118b6517d6090c55b405f8002010601485fd073a2dac020893907421b8409f8996802b001c00980010fd21cc40cd8015000e000402f8ab7000e00045f58081030e2d9200ac0290bfa0e7402080d3005a13a400a405f800e00043f4801d09d2117422f805f002b053400380010fd2004c1ce83a107a200a42fe89390dc212b40748327020625ec0a08773021a005403984b080bf001c009810500021fa41e880e70ee6023c0488f291e4e02dc96e401d800e004c00087e907a2007416e802d073a011c11a8a00808f0e74398819b0002049403c80e70ee6023c03f80671e5100b61d08046803b00040328b628027001c00087e9003a00b4009843700be018402680fb0792018c22b8969014e04842db832d10422edc311809c814f115c0268503079210dc00086450bc62edc04e87a70262044204ec001112620a406a406380020134085834280bf018400080e505ba0132016c76d003b018400380010fd200740078051009a00b402f8063001a0c2202fc095013e0394137805f014e03bc03f850327ca0b443d687ab104a1e841f483790236036406e84330095018e00e80070002039402890830f721e6412480c2805b007400380010fd2038c026805127ca0c243cd8095020e200c137802d014d) (ReplayFast.packedGroup 4 0x33ec0098d6a8053000c003800d06961bf4017400f801a052c00080070c4e12fc06e800500223a32002c00d02960014030856f001d009e003850f14ba28a40238a52801f0004006800f06ca009425d8022804b001c008800d1cca4f8c0f2899e8047001c00087650125003e0008011001a003c17187ef1dba02bc25d807b1ced007e1e0802e800b001407380870ade007a010c001002200344c2836505c632b200fc0010022003400d801d85c601a200dc007000600341e08100800b039c0b2847b243210741cb85a90006039c96b80048033052c00c40178002004400b400f800e00040088061133e003a00bc2e31db900460018007002e003400d801f0022003405d801c803f000c00881bb0006001c000801f002200343488017067e0cc402186bd2ac648f494180610a9a16a4056802701ae02bc05e9523277e432c01882e3059e01ec1b284bb0045007e0068011003b000c9d0801c8023005c00f80bd0006001c010800d002e007c00c834b0a8a187c9d0819b0e620cfc19880e70bb615e407c826705820b1c1b28781258e015c0658189018e0c0c008821b0172033c1fa804900aa0e042798a2c8043001c0068017003e0084005821907760ec4012833f0bb600a452e8a29005a294a014c001001a12ec171823106ca129400a4025800e))) (q (ReplayFast.packedGroup 3 0xd940058219130a004c00a829f055a0a749ec837f06da115c21983a100110056000800f001a005c0058005029608641b289850022071400d80230976092c00a40138002003400b8365001e002c10c8985029600a4197827506e2004c01384bb0049005e0008003000e00340a5800f005a086400b80210976007c011402d8016003a014c00f04ea0034014836500d600ae0008007001a052c171802b0432023c4cf8f748057001c00080050976008c10c8433011e267c1da84448053001c0008003001a052c0078275000a00a41b0806b04322614047899f005612ec013836d1016004a015c011001e001417d898527c6) (q (ReplayFast.packedGroup 2 0x2442580af24762f7c1cb805d008a03da000c011001a004c007800b08ae0014219802d03de000400380bf075210b2003c00d001e002c22b802d00120fc401583650426089a000c007000200340a5801100e6035c73f876501a1004e00e80008017002400c800c80130034014832f001e0d2c002814b002e) (ReplayFast.packedGroup 1 0x340028009029600b4007800b0866000c00083ff07520a6420e40038006002c007800d0296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35773 : (runProg 6 (evenMask 217) (s35773,get4 s35773 0) p35773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h14 h20 h63 h64 h72 h76 h78 h80 h84 h90 h100 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35773 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7148,(R u1 Z6 1)⟩,⟨Z1161,Z5211,Z1161,Z1161⟩,⟨Z1967,(R Z5729 u103 103),Z1967,Z1967⟩,⟨Z2771,Z6540,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z263 8),Z3855,Z7310,(R u8 Z263 8)⟩,⟨Z1330,(R Z5418 u90 90),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5855,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2888 u128 128),(R Z6748 u4 4),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z556,Z4364,Z7523,Z556⟩,⟨(R u93 Z1487 93),(R Z5512 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3058 64),Z6887,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z980,(R Z4592 u103 103),Z7706,Z980⟩,⟨(R Z1736 u36 36),(R (R Z5625 u90 90) u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7204,(R u65 Z34 65)⟩,⟨Z1194,Z5233,Z1194,Z1194⟩,⟨Z1999,Z5750,Z1999,Z1999⟩,⟨Z2787,Z6592,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z310 8),Z3888,Z7343,(R u8 Z310 8)⟩,⟨Z1390,(R Z5438 u90 90),Z1390,Z1390⟩,⟨Z2232,(R Z5974 u4 4),Z2232,Z2232⟩,⟨Z2947,(R Z6774 u4 4),Z2947,Z2947⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4434 u90 90),Z7553,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5551 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6136,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3087,Z6909,Z3087,Z3087⟩⟩,⟨⟨(R u20 Z1007 20),Z4616,(R Z7776 u108 108),(R u20 Z1007 20)⟩,⟨(R u100 Z1799 100),(R Z5644 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2605 113),Z6388,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,Z7024,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z7231 u108 108),(R u65 Z71 65)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5256,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z2051 u36 36),Z5807,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4230,Z7383,(R (R u8 Z377 8) u16 16)⟩,⟨Z1409,Z5461,Z1409,Z1409⟩,⟨(R u12 Z2261 12),(R Z6006 u4 4),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2994 u90 90),(R Z6812 u4 4),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4463 u90 90),Z7599,(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),Z5570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3183 u61 61),Z6928,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z1101,Z4659,(R Z7821 u108 108),Z1101⟩,⟨(R u100 Z1867 100),Z5676,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2668 100),Z6434,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3495,Z7060,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,Z7266,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5288 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z5830 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2856,(R Z6721 u4 4),Z2856,Z2856⟩⟩,⟨⟨(R u14 Z478 14),Z4327,Z7503,(R u14 Z478 14)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5489,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2320 109),Z6048,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,(R Z6834 u4 4),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4526,(R Z7660 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5596 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6244,Z2522,Z2522⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z6964 u108 108),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z1134,Z4698,Z1134,Z1134⟩,⟨Z1940,Z5699,Z1940,Z1940⟩,⟨Z2743,Z6478,Z2743,Z2743⟩,⟨Z3559,Z7107,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7155 u108 108),(R u65 Z21 65)⟩,⟨Z1170,Z5216,Z1170,Z1170⟩,⟨Z1971,Z5734,Z1971,Z1971⟩,⟨Z2775,Z6550,Z2775,Z2775⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3868,Z7314,(R (R Z294 u72 72) u78 78)⟩,⟨Z1362,(R Z5423 u103 103),Z1362,Z1362⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨(R Z2892 u128 128),(R Z6753 u4 4),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4386,(R Z7532 u108 108),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5517 u90 90),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6090,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3063 64),Z6892,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4599,(R Z7712 u108 108),(R Z985 u84 84)⟩,⟨(R u100 Z1751 100),(R (R Z5629 u90 90) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3333,Z7005,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R Z7208 u108 108),(R u1 Z42 1)⟩,⟨Z1198,(R Z5241 u90 90),Z1198,Z1198⟩,⟨Z2003,(R Z5792 u103 103),Z2003,Z2003⟩,⟨(R u63 Z2801 63),Z6610,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4196,Z7347,(R Z347 u72 72)⟩,⟨Z1394,Z5445,Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R Z5982 u4 4),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2965,(R Z6794 u4 4),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4442 u90 90),Z7570,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5555,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6146,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6913,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1042,(R Z4631 u103 103),Z7789,Z1042⟩,⟨(R u100 Z1845 100),(R Z5650 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2615 113),Z6404,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3452,Z7037,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,Z7236,(R u1 Z100 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5264,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u100 Z2073 100),Z5812,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2844,Z6674,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z420 1),Z4239,Z7489,(R u1 Z420 1)⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z6014 u4 4),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2998 u90 90),(R Z6821 u4 4),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z776,Z4487,(R Z7612 u108 108),Z776⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5575,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u128 128),Z6948,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1114,Z4664,Z7840,Z1114⟩,⟨(R u45 Z1873 45),(R Z5681 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6454,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3508,Z7082,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3811,Z7270,(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5293,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z5838,Z2150,Z2150⟩,⟨(R u64 Z2860 64),(R Z6726 u4 4),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4338 u103 103),Z7508,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),Z5494,(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2324 109),Z6056,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R Z6840 u4 4),Z3045,Z3045⟩⟩,⟨⟨(R u20 Z898 20),Z4534,(R Z7670 u108 108),(R u20 Z898 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6252,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z6975 u108 108),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z1142,Z4703,Z1142,Z1142⟩,⟨Z1946,Z5705,Z1946,Z1946⟩,⟨Z2751,Z6496,Z2751,Z2751⟩,⟨Z3568,Z7114,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7174,(R u65 Z25 65)⟩,⟨Z1179,Z5220,Z1179,Z1179⟩,⟨Z1975,Z5739,Z1975,Z1975⟩,⟨Z2779,Z6564,Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),Z3879,Z7326,(R Z298 u78 78)⟩,⟨Z1380,Z5427,Z1380,Z1380⟩,⟨Z2204,(R Z5954 u4 4),Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R Z6760 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,Z4402,Z7540,Z564⟩,⟨(R u93 Z1495 93),Z5533,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z6897,Z3067,Z3067⟩⟩,⟨⟨(R u20 Z991 20),Z4606,Z7725,(R u20 Z991 20)⟩,⟨Z1763,(R Z5634 u90 90),Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z6358,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3341,Z7011,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7215,(R u65 Z63 65)⟩,⟨(R u20 Z1202 20),(R Z5245 u90 90),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u8 Z2034 8),Z5797,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2817,Z6624,Z2817,Z2817⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4206,Z7364,(R (R Z351 u72 72) u103 103)⟩,⟨Z1401,Z5450,Z1401,Z1401⟩,⟨Z2241,(R Z5990 u4 4),Z2241,Z2241⟩,⟨Z2973,(R (R Z6799 u4 4) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4450 u90 90),Z7578,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5560 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6154,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6919,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4639 u103 103),(R Z7800 u108 108),(R u93 Z1076 93)⟩,⟨(R u100 Z1851 100),Z5658,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3458,Z7045,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7241 u108 108),(R u1 Z104 1)⟩,⟨Z1231,Z5278,Z1231,Z1231⟩,⟨(R u45 Z2089 45),(R Z5820 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2848 64),Z6704,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,Z7493,(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),Z5479,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6022 u4 4),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3009,(R Z6825 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4496,(R Z7636 u108 108),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5581,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6208 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z6952 u108 108),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨Z1120,Z4679,Z1120,Z1120⟩,⟨(R u109 Z1917 109),(R Z5685 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6462,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3528,Z7086,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3823,(R Z7276 u108 108),(R u65 Z232 65)⟩,⟨Z1315,Z5299,Z1315,Z1315⟩,⟨Z2157,Z5843,Z2157,Z2157⟩,⟨Z2872,(R Z6734 u4 4),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z513 12),Z4351,Z7513,(R u12 Z513 12)⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨Z3049,(R Z6857 u4 4),Z3049,Z3049⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4538,Z7689,(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5606 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6264,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 Z3275 64),Z6982,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1146,Z4712,Z1146,Z1146⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2756,(R Z6508 u108 108),Z2756,Z2756⟩,⟨Z3575,(R Z7121 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,Z7180,(R u65 Z29 65)⟩,⟨Z1186,Z5229,Z1186,Z1186⟩,⟨Z1984,Z5744,Z1984,Z1984⟩,⟨Z2783,Z6582,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z304 8),Z3883,Z7335,(R u8 Z304 8)⟩,⟨Z1384,(R Z5434 u90 90),Z1384,Z1384⟩,⟨Z2214,(R Z5962 u4 4),Z2214,Z2214⟩,⟨(R u113 Z2934 113),(R Z6767 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4416,Z7544,(R u12 Z581 12)⟩,⟨(R u93 Z1499 93),Z5537,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z6124,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3071 64),Z6905,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4611,(R Z7749 u108 108),(R u20 Z998 20)⟩,⟨(R Z1787 u36 36),(R Z5639 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,(R Z7016 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7224,(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),Z5252,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R Z6636 u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z363 8),Z4219,Z7373,(R u8 Z363 8)⟩,⟨Z1405,Z5457,Z1405,Z1405⟩,⟨(R u12 Z2249 12),(R Z5998 u4 4),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2984,(R Z6807 u4 4),Z2984,Z2984⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4455 u90 90),Z7582,(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z6170,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3169 64),Z6924,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4654,Z7810,(R u93 Z1088 93)⟩,⟨(R u100 Z1860 100),(R Z5672 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2660 100),Z6426,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3464,Z7054,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7245,(R u65 Z118 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5283,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),(R Z5825 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,(R Z6717 u4 4),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4318 u90 90),Z7498,Z459⟩,⟨(R u12 Z1425 12),(R Z5484 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),Z6034,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3018 63),(R Z6830 u4 4),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4518,(R Z7645 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1624 64),(R Z5589 u90 90),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z6216,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u63 Z3229 63),Z6956,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z1125,Z4687,Z1125,Z1125⟩,⟨Z1930,Z5694,Z1930,Z1930⟩,⟨Z2731,Z6470,Z2731,Z2731⟩,⟨Z3536,Z7091,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z247,Z3847,Z7288,Z247⟩,⟨Z1323,Z5305,Z1323,Z1323⟩,⟨Z2182,Z5848,Z2182,Z2182⟩,⟨Z2879,(R Z6740 u4 4),Z2879,Z2879⟩⟩,⟨⟨Z531,Z4358,Z7517,Z531⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5504,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6074 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u64 Z3053 64),(R (R Z6865 u4 4) u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z936,Z4543,(R Z7698 u108 108),Z936⟩,⟨Z1712,(R Z5620 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u64 Z3281 64),Z6987,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1154,Z4724,Z1154,Z1154⟩,⟨Z1957,(R Z5725 u103 103),Z1957,Z1957⟩,⟨Z2764,Z6520,Z2764,Z2764⟩,⟨Z3594,Z7137,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7150,(R u1 Z18 1)⟩,⟨Z1164,Z5213,Z1164,Z1164⟩,⟨Z1968,(R Z5730 u103 103),Z1968,Z1968⟩,⟨Z2772,(R Z6544 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z267 14),Z3856,Z7311,(R u14 Z267 14)⟩,⟨Z1332,Z5419,Z1332,Z1332⟩,⟨Z2187,Z5857,Z2187,Z2187⟩,⟨Z2889,(R Z6750 u4 4),Z2889,Z2889⟩⟩,⟨⟨Z557,(R Z4370 u90 90),(R Z7524 u108 108),Z557⟩,⟨(R u93 Z1488 93),(R (R Z5513 u90 90) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6084,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3060,Z6888,Z3060,Z3060⟩⟩,⟨⟨Z981,Z4593,Z7707,Z981⟩,⟨Z1737,(R (R Z5626 u90 90) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6282,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,Z7001,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7205,Z35⟩,⟨Z1195,(R Z5235 u90 90),Z1195,Z1195⟩,⟨Z2000,(R Z5789 u103 103),Z2000,Z2000⟩,⟨(R u63 Z2795 63),Z6596,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z320,Z3889,Z7344,Z320⟩,⟨Z1391,(R Z5439 u90 90),Z1391,Z1391⟩,⟨Z2233,(R Z5976 u4 4),Z2233,Z2233⟩,⟨Z2958,(R Z6775 u4 4),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4436 u90 90),Z7559,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5552,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6140,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3093,(R Z6910 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R Z4623 u103 103),(R Z7778 u108 108),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u100 Z1800 100),(R Z5645 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2612 113),Z6392,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3436,Z7025,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z87,Z3729,Z7232,Z87⟩,⟨(R u20 Z1214 20),(R Z5260 u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u100 Z2067 100),Z5808,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4234,Z7386,(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1410,Z5462,Z1410,Z1410⟩,⟨(R Z2263 u36 36),(R Z6008 u4 4),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z2995 u90 90),(R Z6815 u4 4),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u80 Z758 80),Z4470,(R Z7605 u108 108),(R u80 Z758 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5572,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2506 113),Z6186,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,Z6930,Z3202,Z3202⟩⟩,⟨⟨Z1107,Z4660,(R Z7825 u108 108),Z1107⟩,⟨(R (R u100 Z1868 100) u108 108),Z5677,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2671 100),Z6436,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3498,(R Z7061 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z7267,(R u65 Z129 65)⟩,⟨Z1278,(R Z5289 u103 103),Z1278,Z1278⟩,⟨Z2133,(R Z5832 u103 103),Z2133,Z2133⟩,⟨(R u64 Z2857 64),(R Z6723 u4 4),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4334,Z7504,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5490,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2321 109),Z6050,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3034,(R Z6835 u4 4),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4527,Z7661,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1646 80),(R Z5599 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),Z6246,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6971,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z1135,Z4699,Z1135,Z1135⟩,⟨Z1941,Z5700,Z1941,Z1941⟩,⟨Z2748,Z6480,Z2748,Z2748⟩,⟨Z3563,Z7109,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7156 u108 108),(R u65 Z22 65)⟩,⟨Z1172,Z5217,Z1172,Z1172⟩,⟨Z1972,Z5735,Z1972,Z1972⟩,⟨Z2776,Z6552,Z2776,Z2776⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3875,Z7315,(R (R Z295 u72 72) u78 78)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨Z2197,Z5864,Z2197,Z2197⟩,⟨(R u49 Z2895 49),(R Z6756 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),Z4388,Z7533,(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5519 u90 90),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6094,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3064 64),Z6893,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4602,(R Z7716 u108 108),(R Z986 u84 84)⟩,⟨(R u100 Z1752 100),(R (R Z5630 u90 90) u103 103),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2577 49),Z6352,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3335,Z7007,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,Z7209,(R u1 Z44 1)⟩,⟨Z1199,(R Z5242 u90 90),Z1199,Z1199⟩,⟨Z2030,(R Z5793 u103 103),Z2030,Z2030⟩,⟨(R u63 Z2804 63),Z6612,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4198,Z7349,(R (R Z348 u72 72) u103 103)⟩,⟨Z1395,Z5447,Z1395,Z1395⟩,⟨(R Z2238 u108 108),(R Z5984 u4 4),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2967,(R Z6795 u4 4),Z2967,Z2967⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4443 u90 90),(R Z7571 u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5556,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6148,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3102 u108 108),Z6914,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4632 u103 103),(R Z7797 u108 108),(R u29 Z1044 29)⟩,⟨(R u100 Z1847 100),Z5654,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2616 113),Z6406,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,Z7039,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,Z7238,(R u1 Z101 1)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5265,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5814,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2845 64),Z6676,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4240,Z7490,(R u65 Z434 65)⟩,⟨(R u20 Z1415 20),Z5476,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2302 45),(R Z6016 u4 4),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R (R Z6822 u4 4) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),Z4490,Z7619,(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z5577,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u128 128),Z6949,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1116,Z4666,Z7844,Z1116⟩,⟨Z1894,(R Z5682 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2687 49),Z6456,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3510,Z7083,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3813,(R Z7272 u108 108),(R u1 Z207 1)⟩,⟨(R Z1304 u90 90),Z5294,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2151,Z5839,Z2151,Z2151⟩,⟨Z2867,(R Z6727 u4 4),Z2867,Z2867⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4340 u103 103),Z7509,(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5495,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z6058,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u127 127),(R Z6843 u4 4),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z908,Z4535,(R Z7671 u108 108),Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5603 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6254,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6976,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z1143,Z4704,Z1143,Z1143⟩,⟨Z1947,(R Z5717 u103 103),Z1947,Z1947⟩,⟨Z2753,Z6500,Z2753,Z2753⟩,⟨Z3569,Z7115,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7175,(R u65 Z26 65)⟩,⟨Z1180,Z5226,Z1180,Z1180⟩,⟨Z1976,Z5740,Z1976,Z1976⟩,⟨Z2780,Z6572,Z2780,Z2780⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3880,Z7330,(R (R Z299 u72 72) u78 78)⟩,⟨Z1381,Z5428,Z1381,Z1381⟩,⟨Z2209,(R Z5956 u4 4),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6761 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4404,Z7541,(R u12 Z568 12)⟩,⟨(R u93 Z1496 93),(R Z5534 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u78 78),Z6118,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3068,Z6901,Z3068,Z3068⟩⟩,⟨⟨(R u20 Z993 20),Z4607,Z7727,(R u20 Z993 20)⟩,⟨Z1765,(R Z5635 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6360,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7216,(R u65 Z64 65)⟩,⟨(R u8 Z1204 8),Z5249,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2038,Z5798,Z2038,Z2038⟩,⟨Z2820,(R Z6630 u108 108),Z2820,Z2820⟩⟩,⟨⟨(R Z352 u103 103),Z4210,(R Z7370 u108 108),(R Z352 u103 103)⟩,⟨Z1402,Z5452,Z1402,Z1402⟩,⟨Z2243,(R Z5992 u4 4),Z2243,Z2243⟩,⟨Z2975,(R Z6800 u4 4),Z2975,Z2975⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4451 u90 90),Z7579,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),(R Z5561 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2441 64),Z6156,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6920,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4640 u103 103),(R Z7801 u108 108),(R u93 Z1077 93)⟩,⟨(R u100 Z1854 100),Z5659,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u20 Z2646 20),Z6420,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3460,(R Z7046 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7242,(R u65 Z115 65)⟩,⟨Z1236,Z5279,Z1236,Z1236⟩,⟨(R u45 Z2095 45),(R Z5821 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2849 64),(R Z6713 u4 4),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R Z7494 u108 108),(R u65 Z447 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5481 u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2313 109),(R Z6024 u4 4),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3011 63),(R Z6826 u4 4),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4498,Z7637,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),Z5582,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6210,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z6953,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z1121,Z4682,Z1121,Z1121⟩,⟨(R Z1920 u103 103),Z5688,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6464,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3530,Z7087,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3824,Z7278,(R u65 Z233 65)⟩,⟨Z1316,Z5300,Z1316,Z1316⟩,⟨Z2158,Z5844,Z2158,Z2158⟩,⟨Z2873,(R Z6735 u4 4),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z518 12),Z4352,Z7514,(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),Z5500,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u127 127),(R Z6858 u4 4),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4539,Z7692,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5617 u90 90) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6266 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u64 Z3276 64),Z6984,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1147,Z4714,Z1147,Z1147⟩,⟨Z1951,Z5721,Z1951,Z1951⟩,⟨Z2757,Z6510,Z2757,Z2757⟩,⟨Z3589,Z7124,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7181 u108 108),(R u65 Z30 65)⟩,⟨Z1187,Z5230,Z1187,Z1187⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨Z2784,Z6584,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z307 8),Z3884,(R Z7336 u108 108),(R u8 Z307 8)⟩,⟨Z1385,(R (R Z5435 u90 90) u103 103),Z1385,Z1385⟩,⟨Z2215,(R Z5964 u4 4),Z2215,Z2215⟩,⟨(R u113 Z2939 113),(R Z6768 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4422 u90 90),(R Z7546 u108 108),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨Z1500,Z5538,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6128,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3072,Z6906,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z1000 20),Z4612,Z7761,(R u20 Z1000 20)⟩,⟨(R Z1788 u36 36),(R Z5640 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3397,(R Z7017 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7227,(R u65 Z68 65)⟩,⟨(R u8 Z1209 8),Z5253,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2045 8),Z5803,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6640 u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4223 u103 103),Z7375,(R u8 Z369 8)⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨(R u12 Z2252 12),(R Z6000 u4 4),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2986,(R Z6808 u4 4),Z2986,Z2986⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4456 u90 90),Z7583,(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5566,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z6172,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3171 64),(R Z6925 u108 108),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1091,Z4655,Z7813,Z1091⟩,⟨(R u100 Z1863 100),Z5673,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2662 100),Z6428,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3465,Z7056,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z7249,(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5285 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),(R Z5826 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,(R Z6718 u4 4),Z2853,Z2853⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4320 u90 90),Z7499,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5485 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2317 109),Z6036,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z6831 u4 4),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4519,Z7652,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5590 u90 90) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6224,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6959,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z1127,Z4694,Z1127,Z1127⟩,⟨Z1931,Z5695,Z1931,Z1931⟩,⟨Z2734,Z6472,Z2734,Z2734⟩,⟨Z3540,Z7092,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u14 (R u8 Z258 8) 14),Z3848,Z7307,(R u14 (R u8 Z258 8) 14)⟩,⟨Z1327,Z5307,Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z5850,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2882,(R (R Z6741 u4 4) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z550,Z4359,Z7518,Z550⟩,⟨(R u93 Z1484 93),Z5506,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z6076 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3054,(R Z6876 u4 4),Z3054,Z3054⟩⟩,⟨⟨(R u20 Z941 20),Z4546,Z7699,(R u20 Z941 20)⟩,⟨(R Z1733 u36 36),(R Z5621 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2554 113),Z6274,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u64 Z3290 64),Z6988,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z1155,Z5208,Z1155,Z1155⟩,⟨Z1960,(R Z5726 u103 103),Z1960,Z1960⟩,⟨Z2768,Z6524,Z2768,Z2768⟩,⟨Z3595,(R Z7138 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7152 u108 108),(R u65 Z19 65)⟩,⟨Z1167,(R Z5214 u103 103),Z1167,Z1167⟩,⟨Z1969,Z5732,Z1969,Z1969⟩,⟨Z2773,Z6546,Z2773,Z2773⟩⟩,⟨⟨Z283,Z3861,Z7312,Z283⟩,⟨Z1333,Z5420,Z1333,Z1333⟩,⟨(R Z2188 u108 108),Z5858,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2890 u128 128),(R Z6751 u4 4),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z558,Z4374,Z7525,Z558⟩,⟨(R u93 Z1489 93),(R Z5514 u90 90),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6086,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3061,Z6889,Z3061,Z3061⟩⟩,⟨⟨(R Z983 u84 84),Z4594,Z7709,(R Z983 u84 84)⟩,⟨(R u100 Z1749 100),(R (R Z5627 u90 90) u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2574,Z6284,Z2574,Z2574⟩,⟨Z3326,(R Z7002 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7206,(R u1 Z40 1)⟩,⟨Z1196,(R (R Z5239 u90 90) u103 103),Z1196,Z1196⟩,⟨Z2001,(R Z5790 u103 103),Z2001,Z2001⟩,⟨(R u63 Z2796 63),(R Z6604 u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z340,Z4194,Z7345,Z340⟩,⟨Z1392,(R Z5440 u90 90),Z1392,Z1392⟩,⟨Z2235,(R Z5978 u4 4),Z2235,Z2235⟩,⟨Z2959,(R Z6777 u4 4),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4438 u90 90) u103 103),Z7564,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5553,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6142 u108 108),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6911,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4626 u103 103),(R Z7780 u108 108),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u100 Z1801 100),(R Z5647 u90 90),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2613 113),Z6396,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3437,Z7027,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7234,Z88⟩,⟨(R u8 Z1215 8),Z5261,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u100 Z2068 100),Z5809,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2842 64),Z6660,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z4236,Z7390,(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1411,(R Z5473 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6010 u4 4),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2996 u90 90),(R Z6818 u4 4),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z759 80),Z4478,Z7606,(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),Z5573,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6190,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),Z6946,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1108,Z4662,(R Z7830 u108 108),Z1108⟩,⟨(R (R u100 Z1869 100) u108 108),Z5678,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R Z2676 u84 84),Z6444,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7268,(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R Z5290 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5833 u103 103),Z2136,Z2136⟩,⟨(R u64 Z2858 64),(R (R Z6724 u4 4) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4335,(R Z7505 u108 108),(R (R Z507 u76 76) u78 78)⟩,⟨Z1446,Z5491,Z1446,Z1446⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,(R Z6836 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z883,Z4530,Z7663,Z883⟩,⟨(R u80 Z1649 80),(R (R Z5600 u90 90) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6973,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z1943,Z5702,Z1943,Z1943⟩,⟨Z2749,Z6486,Z2749,Z2749⟩,⟨Z3564,(R Z7111 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7159,(R u65 Z23 65)⟩,⟨Z1173,Z5218,Z1173,Z1173⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨Z2777,Z6556,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),Z3876,Z7318,(R Z296 u72 72)⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨(R u49 Z2901 49),(R (R Z6757 u4 4) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4394,Z7537,(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5525,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6102,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3065 64),(R Z6894 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z988,Z4603,Z7718,Z988⟩,⟨(R u100 Z1753 100),(R Z5632 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2578 49),Z6354,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,(R Z7009 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7210,(R u1 Z45 1)⟩,⟨Z1200,(R Z5243 u90 90),Z1200,Z1200⟩,⟨Z2032,(R Z5794 u103 103),Z2032,Z2032⟩,⟨(R u63 Z2807 63),Z6616,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4202 u90 90),Z7351,(R (R Z349 u72 72) u103 103)⟩,⟨Z1396,Z5448,Z1396,Z1396⟩,⟨(R Z2239 u108 108),(R Z5986 u4 4),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2968,(R Z6796 u4 4),Z2968,Z2968⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4446 u90 90),Z7572,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5557,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2412 109),Z6150,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6915,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4635 u103 103),(R Z7798 u108 108),(R u29 Z1057 29)⟩,⟨(R u100 Z1848 100),(R Z5655 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2617 113),Z6408,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,Z7041,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,Z7239,(R u1 Z102 1)⟩,⟨(R u8 Z1221 8),Z5266,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2083,(R Z5817 u103 103),Z2083,Z2083⟩,⟨Z2846,Z6680,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4242,Z7491,(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),Z5477,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2303 45),(R Z6018 u4 4),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3005 63),(R Z6823 u4 4),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4492,Z7625,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5578,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6204,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,Z6950,Z3209,Z3209⟩⟩,⟨⟨Z1118,Z4667,Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R Z5683 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6458,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3512,Z7084,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,(R Z7274 u108 108),(R u65 Z221 65)⟩,⟨Z1309,Z5295,Z1309,Z1309⟩,⟨Z2152,Z5840,Z2152,Z2152⟩,⟨Z2869,(R Z6731 u4 4),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4342,Z7510,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u90 90),Z5496,(R (R (R Z1465 u76 76) u84 84) u90 90),(R (R (R Z1465 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2326 109),Z6060,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u127 127),(R Z6848 u4 4),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z928,Z4536,Z7674,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6256,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6977,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z1144,Z4710,Z1144,Z1144⟩,⟨Z1948,Z5718,Z1948,Z1948⟩,⟨Z2754,Z6504,Z2754,Z2754⟩,⟨Z3572,Z7116,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7176,(R u65 Z27 65)⟩,⟨Z1181,(R Z5227 u103 103),Z1181,Z1181⟩,⟨Z1981,Z5741,Z1981,Z1981⟩,⟨Z2781,(R Z6576 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3881,Z7332,Z300⟩,⟨Z1382,Z5429,Z1382,Z1382⟩,⟨Z2211,(R Z5958 u4 4),Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z6762 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4410,Z7542,(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z5535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨(R u64 Z3069 64),Z6903,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4608,Z7728,(R u20 Z994 20)⟩,⟨Z1782,(R Z5636 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3393,Z7013,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7220 u108 108),(R u65 Z65 65)⟩,⟨Z1205,(R Z5250 u103 103),Z1205,Z1205⟩,⟨(R u8 Z2039 8),Z5799,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6632 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z356 8),Z4211,Z7371,(R u8 Z356 8)⟩,⟨Z1403,Z5455,Z1403,Z1403⟩,⟨Z2245,(R Z5994 u4 4),Z2245,Z2245⟩,⟨Z2978,(R Z6803 u4 4),Z2978,Z2978⟩⟩,⟨⟨Z724,(R Z4452 u90 90),Z7580,Z724⟩,⟨Z1553,(R Z5562 u103 103),Z1553,Z1553⟩,⟨(R u64 Z2452 64),Z6160,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6921,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4643 u103 103),Z7805,(R u93 Z1082 93)⟩,⟨(R u100 Z1856 100),Z5660,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2649 u36 36),(R Z6422 u108 108),(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3462,Z7049,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7243,(R u65 Z116 65)⟩,⟨Z1242,Z5281,Z1242,Z1242⟩,⟨(R u45 Z2096 45),(R Z5823 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2850,(R Z6714 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z452 65),Z4314,Z7495,(R u65 Z452 65)⟩,⟨(R u12 Z1423 12),(R Z5482 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2314 109),Z6030,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3012 63),(R Z6827 u4 4),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4502,Z7638,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5584,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6212,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6954,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z1122,Z4685,Z1122,Z1122⟩,⟨Z1924,Z5689,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z6466 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3531,(R Z7088 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3830,Z7279,(R u65 Z239 65)⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨Z2876,(R Z6736 u4 4),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z519 12),Z4354,(R Z7515 u108 108),(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6070,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3051 u127 127),(R Z6859 u4 4),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4540,Z7695,(R (R Z933 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6268 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u64 Z3278 64),(R Z6985 u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1148,Z4716,Z1148,Z1148⟩,⟨Z1953,Z5722,Z1953,Z1953⟩,⟨Z2762,Z6514,Z2762,Z2762⟩,⟨Z3591,Z7125,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,Z7202,(R u65 Z31 65)⟩,⟨Z1190,Z5231,Z1190,Z1190⟩,⟨Z1996,Z5747,Z1996,Z1996⟩,⟨Z2785,Z6586,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z308 8),Z3885,Z7337,(R u8 Z308 8)⟩,⟨Z1388,(R Z5436 u90 90),Z1388,Z1388⟩,⟨Z2229,(R Z5966 u4 4),Z2229,Z2229⟩,⟨Z2942,(R Z6771 u4 4),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4426 u90 90),(R Z7547 u108 108),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5539,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6130,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3080,Z6907,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z1002 20),Z4614,(R Z7769 u108 108),(R u20 Z1002 20)⟩,⟨(R Z1789 u36 36),(R Z5641 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,(R Z7018 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7229,(R u65 Z69 65)⟩,⟨(R u8 Z1211 8),Z5254,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2046 8),Z5804,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6644 u108 108),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4226,(R Z7377 u108 108),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨(R u12 Z2255 12),(R (R Z6002 u4 4) u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2989,(R Z6810 u4 4),Z2989,Z2989⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4458 u90 90),Z7584,(R (R Z748 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5568,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6178,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3172 64),Z6926,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z1095,Z4656,(R Z7818 u108 108),Z1095⟩,⟨(R (R u100 Z1865 100) u108 108),Z5674,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3467,Z7057,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7257,(R u65 Z126 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5286 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),(R Z5828 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2854 64),(R Z6719 u4 4),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4322,Z7501,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u20 Z1428 20),(R Z5486 u103 103),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2318 109),Z6038,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R (R Z6832 u4 4) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4522 u103 103),(R Z7653 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),(R Z5591 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6960,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨Z1131,Z4695,Z1131,Z1131⟩,⟨Z1936,Z5696,Z1936,Z1936⟩,⟨Z2737,Z6474,Z2737,Z2737⟩,⟨Z3542,Z7093,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u14 (R u8 Z261 8) 14),Z3850,Z7308,(R u14 (R u8 Z261 8) 14)⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨(R Z2184 u108 108),Z5853,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2885,(R Z6742 u4 4),Z2885,Z2885⟩⟩,⟨⟨Z551,Z4360,Z7519,Z551⟩,⟨(R u93 Z1485 93),(R Z5509 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3055,Z6884,Z3055,Z3055⟩⟩,⟨⟨Z962,Z4547,Z7703,Z962⟩,⟨(R Z1734 u36 36),(R Z5622 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2555 113),Z6276,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,Z6990,Z3318,Z3318⟩⟩,⟨⟨Z1158,(R Z5209 u90 90),Z1158,Z1158⟩,⟨Z1962,(R Z5727 u103 103),Z1962,Z1962⟩,⟨Z2769,Z6536,Z2769,Z2769⟩,⟨Z3596,Z7143,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7154 u108 108),(R u65 Z20 65)⟩,⟨Z1169,Z5215,Z1169,Z1169⟩,⟨Z1970,Z5733,Z1970,Z1970⟩,⟨Z2774,Z6548,Z2774,Z2774⟩⟩,⟨⟨Z292,Z3866,(R Z7313 u108 108),Z292⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R Z2891 u128 128),(R Z6752 u4 4),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4378,Z7531,(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5516 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6088,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3062,Z6890,Z3062,Z3062⟩⟩,⟨⟨(R Z984 u84 84),Z4595,Z7710,(R Z984 u84 84)⟩,⟨(R u100 Z1750 100),(R (R Z5628 u90 90) u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2575,Z6288,Z2575,Z2575⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,Z7207,(R u1 Z41 1)⟩,⟨Z1197,(R Z5240 u90 90),Z1197,Z1197⟩,⟨Z2002,(R Z5791 u103 103),Z2002,Z2002⟩,⟨Z2797,Z6608,Z2797,Z2797⟩⟩,⟨⟨Z343,Z4195,(R Z7346 u108 108),Z343⟩,⟨Z1393,(R Z5441 u90 90),Z1393,Z1393⟩,⟨(R Z2236 u108 108),(R Z5980 u4 4),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2962,(R Z6793 u4 4),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4439 u90 90) u103 103),Z7567,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2397 45),(R Z6144 u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3100 u128 128),Z6912,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4627 u103 103),Z7785,(R u20 (R Z1015 u4 4) 20)⟩,⟨(R Z1817 u103 103),(R Z5648 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6402,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,Z7029,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,Z7235,(R u1 Z99 1)⟩,⟨(R u8 Z1217 8),Z5263,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2070,Z5811,Z2070,Z2070⟩,⟨Z2843,Z6664,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),Z4238,Z7393,(R u1 Z408 1)⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6012 u4 4),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2997 u90 90),(R Z6820 u4 4),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u80 Z760 80),Z4486,Z7607,(R u80 Z760 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5574,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3206 u128 128),Z6947,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1111,Z4663,Z7835,Z1111⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5680 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2681,Z6450,Z2681,Z2681⟩,⟨Z3506,Z7066,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3799,Z7269,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z5292,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,(R Z5835 u103 103),Z2138,Z2138⟩,⟨Z2859,(R Z6725 u4 4),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4336,Z7506,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u90 90),Z5492,(R (R (R Z1460 u76 76) u84 84) u90 90),(R (R (R Z1460 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2323 109),Z6054,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R Z6837 u4 4),Z3041,Z3041⟩⟩,⟨⟨(R u20 Z894 20),Z4531,(R Z7667 u108 108),(R u20 Z894 20)⟩,⟨(R Z1654 u128 128),(R Z5601 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),Z6250,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6974,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z1140,Z4702,Z1140,Z1140⟩,⟨Z1945,Z5703,Z1945,Z1945⟩,⟨Z2750,Z6488,Z2750,Z2750⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7165,(R u65 Z24 65)⟩,⟨Z1175,Z5219,Z1175,Z1175⟩,⟨Z1974,Z5738,Z1974,Z1974⟩,⟨Z2778,Z6560,Z2778,Z2778⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3878,Z7321,(R (R Z297 u72 72) u78 78)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨Z2199,Z5869,Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R Z6759 u4 4),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4396,(R Z7539 u108 108),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z5527,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6106,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3066,Z6895,Z3066,Z3066⟩⟩,⟨⟨(R u20 Z990 20),Z4604,Z7719,(R u20 Z990 20)⟩,⟨Z1755,(R Z5633 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6356,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,Z7212,(R u65 Z62 65)⟩,⟨Z1201,(R Z5244 u90 90),Z1201,Z1201⟩,⟨Z2033,Z5796,Z2033,Z2033⟩,⟨Z2810,Z6620,Z2810,Z2810⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4203 u90 90),Z7362,(R (R Z350 u72 72) u103 103)⟩,⟨Z1400,Z5449,Z1400,Z1400⟩,⟨(R Z2240 u108 108),(R Z5988 u4 4),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2970,(R Z6798 u4 4),Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4447 u90 90),Z7575,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5559 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6152,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6918,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4636 u103 103),(R Z7799 u108 108),(R u93 Z1070 93)⟩,⟨(R u100 Z1850 100),Z5657,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2626,Z6412,Z2626,Z2626⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,Z7240,(R u1 Z103 1)⟩,⟨Z1229,(R Z5277 u103 103),Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R Z5819 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z6696,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4243,Z7492,(R u65 Z441 65)⟩,⟨Z1417,Z5478,Z1417,Z1417⟩,⟨(R u45 Z2306 45),(R Z6020 u4 4),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 Z3006 63),(R Z6824 u4 4),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4494,Z7630,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1582 93),Z5579,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z6206 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6951,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z1119,Z4668,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5684 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6460,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3527,Z7085,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3821,(R Z7275 u108 108),(R u65 Z226 65)⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨Z2870,(R Z6732 u4 4),Z2870,Z2870⟩⟩,⟨⟨Z512,Z4350,Z7512,Z512⟩,⟨(R u29 Z1468 29),Z5497,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6062,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u127 127),(R (R Z6856 u4 4) u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4537,Z7680,(R (R Z930 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5605 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6979,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z1145,Z4711,Z1145,Z1145⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨Z2755,(R Z6506 u108 108),Z2755,Z2755⟩,⟨Z3574,Z7120,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7177,(R u65 Z28 65)⟩,⟨Z1184,Z5228,Z1184,Z1184⟩,⟨Z1983,Z5743,Z1983,Z1983⟩,⟨Z2782,Z6580,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z303 8),Z3882,Z7334,(R u8 Z303 8)⟩,⟨Z1383,(R Z5432 u90 90),Z1383,Z1383⟩,⟨Z2212,(R Z5960 u4 4),Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z6765 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4414,Z7543,(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),Z5536,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6122,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3070 64),Z6904,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4610,(R Z7741 u108 108),(R u20 Z996 20)⟩,⟨(R Z1786 u36 36),(R Z5638 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2590 49),(R Z6374 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3394,Z7014,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7221,(R u65 Z66 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5251,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u8 Z2040 8),Z5800,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2835 u127 127),(R Z6634 u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u8 Z357 8),Z4218,Z7372,(R u8 Z357 8)⟩,⟨Z1404,(R Z5456 u103 103),Z1404,Z1404⟩,⟨(R u12 Z2246 12),(R Z5996 u4 4),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2983,(R Z6806 u4 4),Z2983,Z2983⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4454 u90 90),(R Z7581 u108 108),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5563 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),Z6164,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,Z6923,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4644 u103 103),Z7806,(R u93 Z1083 93)⟩,⟨(R u100 Z1857 100),Z5661,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2659,(R Z6424 u108 108),Z2659,Z2659⟩,⟨Z3463,Z7050,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7244,(R u65 Z117 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5282,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R Z5824 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2851 64),(R Z6715 u4 4),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z455,Z4316,Z7496,Z455⟩,⟨(R u20 Z1424 20),(R Z5483 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z6032,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3017 63),(R Z6829 u4 4),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4506,Z7640,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5587 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6214,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u63 Z3228 63),Z6955,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z1124,Z4686,Z1124,Z1124⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R u113 Z2726 113),(R Z6468 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3533,Z7089,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z244,Z3843,Z7285,Z244⟩,⟨Z1322,Z5303,Z1322,Z1322⟩,⟨Z2161,Z5847,Z2161,Z2161⟩,⟨Z2878,(R Z6737 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z522 12),Z4356,Z7516,(R u12 Z522 12)⟩,⟨(R u29 Z1477 29),Z5503,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6072,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,(R (R Z6863 u4 4) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R Z934 u90 90),Z4542,Z7697,(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5619 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6270,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u64 Z3279 64),Z6986,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1149,Z4722,Z1149,Z1149⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨Z2763,Z6516,Z2763,Z2763⟩,⟨Z3593,Z7126,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,Z7203,(R u65 Z32 65)⟩,⟨Z1193,Z5232,Z1193,Z1193⟩,⟨Z1998,Z5748,Z1998,Z1998⟩,⟨Z2786,Z6588,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z309 8),Z3886,Z7341,(R u8 Z309 8)⟩,⟨Z1389,(R Z5437 u90 90),Z1389,Z1389⟩,⟨Z2230,(R Z5968 u4 4),Z2230,Z2230⟩,⟨Z2946,(R (R Z6772 u4 4) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4427 u90 90),(R Z7550 u108 108),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5540,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6132,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3082,Z6908,Z3082,Z3082⟩⟩,⟨⟨(R u20 Z1004 20),Z4615,Z7774,(R u20 Z1004 20)⟩,⟨Z1791,(R Z5643 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R Z7020 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7230,(R u65 Z70 65)⟩,⟨(R u20 Z1212 20),Z5255,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u8 Z2050 8),Z5805,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6648 u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z4227,(R Z7381 u108 108),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1408,Z5460,Z1408,Z1408⟩,⟨(R u12 Z2258 12),(R (R Z6004 u4 4) u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2993,(R (R Z6811 u4 4) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z755 80),(R Z4462 u90 90),Z7585,(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5569,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3176,Z6927,Z3176,Z3176⟩⟩,⟨⟨Z1096,Z4658,(R Z7820 u108 108),Z1096⟩,⟨(R (R u100 Z1866 100) u108 108),Z5675,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u100 Z2666 100),Z6432,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R Z7265 u108 108),(R u65 Z127 65)⟩,⟨Z1254,(R Z5287 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z5829 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2855 64),(R Z6720 u4 4),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4326,Z7502,(R u12 Z475 12)⟩,⟨(R u12 Z1429 12),Z5488,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,(R Z6833 u4 4),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4523 u103 103),Z7658,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1640 80),(R Z5593 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2521 113),Z6242,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6963,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z1133,Z4696,Z1133,Z1133⟩,⟨Z1937,Z5698,Z1937,Z1937⟩,⟨Z2742,Z6476,Z2742,Z2742⟩,⟨Z3543,Z7095,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u14 (R u8 Z262 8) 14),Z3854,Z7309,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1329,Z5310,Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z5854,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2887 u128 128),(R Z6744 u4 4),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z555,Z4362,Z7520,Z555⟩,⟨(R u93 Z1486 93),(R Z5510 u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6080,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u64 Z3057 64),Z6885,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z979,(R Z4591 u103 103),(R Z7705 u108 108),Z979⟩,⟨(R Z1735 u36 36),(R Z5623 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3319,(R Z6994 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z1160,Z5210,Z1160,Z1160⟩,⟨Z1963,(R Z5728 u103 103),Z1963,Z1963⟩,⟨Z2770,Z6538,Z2770,Z2770⟩,⟨Z3613,(R Z7145 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35773 ok35773)
