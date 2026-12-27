import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s42279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 9076870032243798425638) (lf 57349)) (node (lf 86441664369572064459407374) (lf 6641539518842936737816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548461) (lf 1008901980485697582) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885))) (node (node (lf 1188963496369373188) (lf 3211625) (lf 9076870059731589120088) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 9298059816646293913624) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159881) (lf 8265105220901695832128) (lf 7047159881) (lf 7047159881)) (node (lf 7315742763) (lf 1153012773601722382) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722761) (lf 783715955963707422) (lf 9597722761) (lf 9597722761)) (node (lf 167130062766124) (lf 8265042151815214858270) (lf 167130062766124) (lf 167130062766124)) (node (lf 12396644407632502292552) (lf 140754333843470) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549813) (lf 8707745990788493377558) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 7379508371979579588652) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1130522266074546232) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1108019656671526944) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3440961) (lf 8560262128882793775160) (lf 1597575)) (node (lf 1297089473536073752) (lf 92369177919512) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 9076770936559321677832) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 3408249) (lf 13490135177) (lf 13490135177)) (node (lf 11745452171) (lf 900812295054622750) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 9298167931624653324364) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676941) (lf 1153052356020912142) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 900814494748966956) (lf 1482805) (lf 1482805)) (node (lf 1522279351986053138) (lf 1130493676490096662) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 1112522164304265398) (lf 1044925280483049504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346069) (lf 900827140072210486) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 7896071249239915102252) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1130522267685158992) (lf 1827027) (lf 1827027)) (node (lf 3260685) (lf 9002839860469435924516) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 9002947964452679057476) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 7084333434206809341976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 7527136373262611120182) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 8560172032700990390284) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 6715398556030482104350) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 1130531058946473992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 8560172037099036901396) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268876933) (lf 123156577935456) (lf 10268876933) (lf 10268876933)) (node (lf 134702591025317) (lf 900819992307105846) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915823764) (lf 138002668584992) (lf 134154915823764) (lf 134154915823764)) (node (lf 1693417238545760312) (lf 1071957873766367264) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846089) (lf 963875884313002048) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 9298122878036193493036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 1130538761970434152) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 1153035864822644772) (lf 3408159) (lf 3408159)))) (node (node (node (lf 73735) (lf 3359067) (lf 8781695128555888640080) (lf 73735)) (node (lf 127005338443943) (lf 7379517368183718068248) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302198279) (lf 1135007169977630774) (lf 5302198279) (lf 5302198279)) (node (lf 16577847527) (lf 1107963581577822222) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 878307490654584856) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697860) (lf 1130534357749841932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1990771) (lf 7231862349700968775702) (lf 1990771) (lf 1990771))) (node (node (lf 47832446984211) (lf 963864889196724268) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 117659019165774) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 1130534359360454692) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 210014103650366) (lf 140751447654432) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972861642219094152) (lf 963882483530252364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 7379562416274619760686) (lf 2056371) (lf 2056371)) (node (lf 12986944728738332016672) (lf 666607513789169672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 1153056755543883812) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 7674728341350577111096) (lf 90119)) (node (lf 122056462221454) (lf 7526983234382605828120) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592311) (lf 9298167915131978907694) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 8781478916191355863048) (lf 1990887) (lf 1990887))) (node (node (lf 1188989885655097350) (lf 3195245) (lf 9076861061328427384936) (lf 1188989885655097350)) (node (lf 128105521160329) (lf 9298077831044803428376) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 8265060189303468556360) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8781478919489890746382) (lf 1941613) (lf 1941613))) (node (node (lf 9530605704) (lf 878307491057238046) (lf 9530605704) (lf 9530605704)) (node (lf 20401618988) (lf 8265060166213724373022) (lf 20401618988) (lf 20401618988)) (node (lf 1513262256791060552) (lf 1130494775867523092) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 974951) (lf 1153035863883120662) (lf 974951) (lf 974951))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 1130537659237564472) (lf 119311441666201) (lf 119311441666201)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3178821) (lf 8707908139066776682552) (lf 1335443)) (node (lf 1351843) (lf 6420241640352802766872) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1153055654153191432) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 1134999475678314526) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013001) (lf 9298167937122211463254) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 828743699054985236) (lf 15906480301) (lf 15906480301))) (node (node (lf 29138736029701) (lf 98967322124340) (lf 29138736029701) (lf 29138736029701)) (node (lf 64324987297813) (lf 1008900885806055468) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130517865746268182) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 1107975676205760544) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 900814488709169196) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056403) (lf 1130537660848177232) (lf 2056403) (lf 2056403)) (node (lf 3260687) (lf 7969876235535350530084) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 8781623064364780814404) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 7895990173451506008088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9298023804341949300790) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 8560262104693537964044) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472331) (lf 734173610880778264) (lf 13758472331) (lf 13758472331)) (node (lf 1062944631225090188) (lf 783713201815928862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 8560262109091584475156) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268876933) (lf 783720904101576748) (lf 10268876933) (lf 10268876933)) (node (lf 134702322458773) (lf 900825489865244736) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986683991) (lf 138004682096672) (lf 7986683991) (lf 7986683991)) (node (lf 2072701) (lf 936856480001851424) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 1135012670153392192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516147) (lf 7527082325669036064814) (lf 516147) (lf 516147)) (node (lf 778271) (lf 1108015258624950299) (lf 778271) (lf 778271)) (node (lf 3178785) (lf 9002983975657512042532) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 9076861048134287851600) (lf 2617434119)) (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757857286) (lf 7527172407557188288576) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1908841) (lf 7231862345302922264590) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 89620398850072) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384971407) (lf 7896026205547059920926) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062963875027648652) (lf 1130485979371716622) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662515) (lf 8781388851895389683734) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 1135014320024813612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 1135030262674980960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1130504672680280102) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224555201) (lf 1108004263508508704) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 253979) (lf 1135019269370642508) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8265006131814288850990) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 6789077433839769534472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 8560172046994641551398) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 9002893914660080746552) (lf 1106053)) (node (lf 35736342749209) (lf 9297870665461944008728) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309039) (lf 819754093462863924) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1153029265873731592) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3211631) (lf 1153055660864077932) (lf 13490004103)) (node (lf 8560118005452542083208) (lf 8265105198911463276568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 1135017065582280776) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 7969930266636251168782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13959807112) (lf 918841536971112478) (lf 13959807112) (lf 13959807112)) (node (lf 92487031301390908245950482) (lf 1134993975838097438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206733) (lf 1130522263658627092) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 9076843001849941131286) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900690) (lf 918833290969448500) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 1130517868833275972) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260681) (lf 8781397866791225835556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1153051259327840312) (lf 872488965)) (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 9298077846437966217268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 936825693675978764) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 7084324430306089467934) (lf 3020201997) (lf 3020201997)) (node (lf 972891882211803272) (lf 1130485978969063432) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960527) (lf 1107966880112705556) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836929063844724740) (lf 107215269986368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593222676) (lf 95668786544686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443400389) (lf 1130534358420930582) (lf 16443400389) (lf 16443400389)) (node (lf 7986683961) (lf 1071947978161569824) (lf 7986683961) (lf 7986683961))) (node (node (lf 31338296188949) (lf 1135007172595253302) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288719529) (lf 918828887218683948) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1130533263338471512) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9002893903664964468772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 9076861041537218084932) (lf 13221601413)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 1459208065542299652) (lf 8265042165009354391606) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 909415) (lf 6051198666989325418510) (lf 909415) (lf 909415))) (node (node (lf 13758472325) (lf 774708756306296856) (lf 13758472325) (lf 13758472325)) (node (lf 1433647) (lf 6715425577628246376478) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 738672804677025814) (lf 15906709713) (lf 15906709713))) (node (node (lf 1482901) (lf 878301994438541356) (lf 1482901) (lf 1482901)) (node (lf 9002839869819446395028) (lf 918844286421270600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1130494776941264932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585126035516) (lf 1071964470836232224) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462601) (lf 109964249645128) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 9297969756748374245422) (lf 1564861) (lf 1564861)) (node (lf 123160269340830) (lf 1108016358136594459) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293473) (lf 8781695104366632828964) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8707908156658962727000) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 864774696573861912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 8707601871202370748430) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480971) (lf 1008895936929988632) (lf 10671480971) (lf 10671480971)) (node (lf 131404458745999) (lf 7527136360068471586846) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 1130504671069667342) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566579) (lf 7674674279463350894614) (lf 8389566579) (lf 8389566579))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 7379481350381815316524) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 1130531060959739942) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 1108013059601661984) (lf 3187075) (lf 3187075))) (node (node (lf 1212556) (lf 138551552344142) (lf 1212556) (lf 1212556)) (node (lf 8389107757) (lf 7896107279136445759534) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668560) (lf 882780298318970888) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 8781587019075087368230) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8707800052675719594040) (lf 1597573)) (node (lf 1297071879269629976) (lf 819747501359153176) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 516143) (lf 7527136372163099492404) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8781587002582412951560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342520453) (lf 3342703) (lf 1153056760912593012) (lf 11342520453)) (node (lf 3154485291) (lf 783718704742776862) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 963882476215320652) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 8781623034677966864398) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422740499) (lf 963877533244899358) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 783720904437121068) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1130537656821645332) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 828752495148040224) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 1008905283517022260) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 9297978762848117375020) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (node (lf 3490059) (lf 7969822192339821985828) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8264916047727113371672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 8265105214304626065460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820592747806859) (lf 3539325) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 90673421238057828838834188) (lf 7895981169550786134046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443753096) (lf 1130504670667014152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449731119) (lf 8560027921910960783380) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 112163273637964) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447589) (lf 864790095776448564) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 137999715434528) (lf 16443449493) (lf 16443449493)) (node (lf 7047159865) (lf 936849882931986464) (lf 7047159865) (lf 7047159865))) (node (node (lf 48932092846101) (lf 918839888039215168) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703129) (lf 963864884029276204) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 140754334449752) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 8707800041680603316260) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8781623070961850581072) (lf 1105927)) (node (lf 10847144912192639614982) (lf 7896017195049270280216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758963909) (lf 8265060179407863906358) (lf 13758963909) (lf 13758963909)) (node (lf 843815) (lf 936826793187606542) (lf 843815) (lf 843815))) (node (node (lf 11610988677) (lf 810737553325326360) (lf 11610988677) (lf 11610988677)) (node (lf 3154436111) (lf 810734799580200990) (lf 3154436111) (lf 3154436111)) (node (lf 130305886871693) (lf 1130517865075179532) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723298000) (lf 1071939182068498454) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 30238650343447) (lf 900827139401121836) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796951) (lf 1135017068535447624) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 1130517866685792292) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054703804) (lf 1044949469739221024) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 119307280490633) (lf 1008916280780783688) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 819750794927980590) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 140754334679156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 9076861023945032040484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 8781713147352444665944) (lf 11208417415)) (node (lf 92919941079177) (lf 7527172385566955733016) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899512329) (lf 9298077853035035983936) (lf 4899512329) (lf 4899512329)) (node (lf 1049465172316979368) (lf 1153011674090078222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745353871) (lf 92369916772382) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664260750) (lf 9298023791147809767454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1130531059349127182) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980549875) (lf 8781478923887937257494) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615582834823) (lf 95668451000366) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 8264925065921484406828) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 1130538757541249062) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 1108015258624950304) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 7896125293534955274286) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 1071931485487104008) (lf 843811) (lf 843811)) (node (lf 3195187) (lf 9076770953051996094502) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 1153052357631524902) (lf 90117)) (node (lf 105014031999119) (lf 6715326495137909162008) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 1135002771931119662) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 3228009) (lf 1153052360986968152) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 918817892102406168) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286921) (lf 9298122889031309770816) (lf 5973286921) (lf 5973286921)) (node (lf 16040960235) (lf 7674674275065304383502) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026924173) (lf 810737553727979550) (lf 14026924173) (lf 14026924173)) (node (lf 20401471532) (lf 9298059819944828796958) (lf 20401471532) (lf 20401471532)) (node (lf 1513254010252525640) (lf 1130485979774369812) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135041812513980596) (lf 7969930271034297679894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1130531062167699512) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 140753998102560) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3506497) (lf 8781623057767711047736) (lf 1204363)) (node (lf 303139) (lf 963862689435271192) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 900818886755680308) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1153040260990173192) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490266249) (lf 3424633) (lf 13490266249) (lf 13490266249)) (node (lf 15772016811) (lf 92369580572702) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 1008923970718318670) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 7674521155976508391444) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 94569275613228) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 918828893258481708) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 1130494776001740822) (lf 1761491) (lf 1761491)) (node (lf 135805122822326) (lf 1062939679260966944) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 18143619768329) (lf 918841538581725238) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1130531063778312272) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 9076626836764408348708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 1153035866970128452) (lf 4630814725)) (node (lf 99517413531813) (lf 7379481339386699038744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 864791189248278582) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 8707745985290935238668) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006484530044932) (lf 3473791) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 130303739076749) (lf 7084333437505344225310) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130533257969762312) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 8707745989688981749780) (lf 16040960233) (lf 16040960233))) (node (node (lf 12147957909) (lf 123158389915744) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025301) (lf 100066833055798) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 138003205521440) (lf 134154513055892) (lf 134154513055892)) (node (lf 2072827) (lf 1098979471933243424) (lf 2072827) (lf 2072827))) (node (node (lf 84628054144109948558278664) (lf 963877535526600768) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 833265998702641304) (lf 9298167914032467279916) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 140754334580840) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 8560262117887677497380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 9003056057440805912656) (lf 1543626759)) (node (lf 100616656707719) (lf 7527091320773662916632) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912925769) (lf 8265105215404137693238) (lf 6912925769) (lf 6912925769)) (node (lf 16040911015) (lf 140747018076174) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 900809545872900120) (lf 43432789794827) (lf 43432789794827)) (node (lf 91277957943849737030778894) (lf 7379517371482252951582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936861435992506508) (lf 1130537656284774412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986913395) (lf 7674584207470803320854) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 1008900885470511148) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 123156577386574) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568621101206) (lf 1130537657895387172) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1720439936224313406) (lf 1044953867785797664) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850667668) (lf 1008918477656555596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 7527136368864564609070) (lf 2056363) (lf 2056363)) (node (lf 12986944727638820388896) (lf 6789068426640514777096) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 7969822193439333613606) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 7969876246530466807864) (lf 155659)) (node (lf 122058542669974) (lf 711652309242986520) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547))) (node (node (lf 1188989885655097348) (lf 3244397) (lf 1153051262549065832) (lf 1188989885655097348)) (node (lf 828755251310133384) (lf 963853888912998424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120437257) (lf 9298077857433082495048) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 7969876223440722624526) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114358739894408) (lf 900809546275553310) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1130504671472320532) (lf 123709085556937) (lf 123709085556937)) (node (lf 974935) (lf 8560262110191096102934) (lf 974935) (lf 974935))) (node (node (lf 118209782145159) (lf 878307492533633076) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 9297969755648862617644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1107986671322202139) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1153049060304551992) (lf 1597587)) (node (lf 1368227) (lf 6641602569237720039448) (lf 1368227) (lf 1368227)) (node (lf 4362592289) (lf 918833285265195060) (lf 4362592289) (lf 4362592289)) (node (lf 7852564549) (lf 6051207673089068548108) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 6420241643651337650206) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035209) (lf 1130480481410842632) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 936830091722489876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182836929063844724740) (lf 100066833752118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93089501971846011145191444) (lf 810743601713020974) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1130522263792844822) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 140748494503968) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 1008906378532012067) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 7896107278036934131756) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1130538760359821392) (lf 2056395) (lf 2056395)) (node (lf 3326223) (lf 8560172045895129923620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 1153040265016705092) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 8264925054926368129048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336097181701) (lf 7527172402059630149686) (lf 42336097181701) (lf 42336097181701)) (node (lf 860263) (lf 8707836057283482812428) (lf 860263) (lf 860263))) (node (node (lf 13758472331) (lf 878288798956634136) (lf 13758472331) (lf 13758472331)) (node (lf 1062952877763674252) (lf 7895990176750040891422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 140754333794312) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 8707908119275567382548) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147957909) (lf 810742501865848876) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 918839888374759488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401623) (lf 138005084799008) (lf 5973401623) (lf 5973401623)) (node (lf 1711436585663037532) (lf 972885277557686304) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84122774184073) (lf 1135014321366990912) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 810743595673223214) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 1130538762238869612) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 9076770951952484466724) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3408225) (lf 1153051260938453072) (lf 188423)) (node (lf 127005338427527) (lf 9297978751853001097240) (lf 127005338427527) (lf 127005338427527)) (node (lf 1468229558850879494) (lf 900825483825446976) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7047258185) (lf 7674584203072756809742) (lf 7047258185) (lf 7047258185))) (node (node (lf 9961593097067773902854) (lf 107212584894488) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015105872015) (lf 8264961087021922041886) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465227) (lf 137998239006734) (lf 5436465227) (lf 5436465227)) (node (lf 16577880243) (lf 9002749780780306956310) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279848181766) (lf 810743601377476654) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1130511269750145062) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 140751984590880) (lf 17248821441) (lf 17248821441))) (node (node (lf 221203) (lf 117660831105102) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 9298023799943902789678) (lf 8389140541) (lf 8389140541)) (node (lf 141302345441489) (lf 7674521149379438624776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 8707745999584586399782) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1153029269094957112) (lf 1138821)) (node (lf 53328528793625) (lf 774711505085366296) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 7969930263337716285448) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3244399) (lf 1153056760375722092) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 9298122867041077215256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333810761) (lf 8265105225299742343240) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429788191944845590604) (lf 8560226076996030562318) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13959790728) (lf 89620801503262) (lf 13959790728) (lf 13959790728)) (node (lf 12282405043) (lf 8265105202209998159902) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1130531059751780372) (lf 15101206733) (lf 15101206733)) (node (lf 65428660084791) (lf 9076861016248450646038) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026202252887867526) (lf 918841538447507508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 819749695416352812) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1130522266879852612) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 9002758795676143108132) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 9076897063737167347768) (lf 1409359877)) (node (lf 29140078338053) (lf 7527046284777389129752) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744825) (lf 963869282075787316) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 1098955282677235724) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 7379472335485979164702) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 137997836353544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960495) (lf 6125057704176870785044) (lf 7449960495) (lf 7449960495))) (node (node (lf 1243022086067363844) (lf 109962438402120) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973740197) (lf 963865989043896366) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1130537656955863062) (lf 14161584277) (lf 14161584277)) (node (lf 7852597337) (lf 1107976775717404704) (lf 7852597337) (lf 7852597337))) (node (node (lf 48930482233365) (lf 1135014320695902262) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719513) (lf 7896125292435443646508) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369933) (lf 1130534362850115672) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 9076680879959936892964) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 1153056757691367492) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512800755716) (lf 9298059833138968330294) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449927719) (lf 8559955861018387841038) (lf 7449927719) (lf 7449927719))) (node (node (lf 1417357) (lf 878296495538143256) (lf 1417357) (lf 1417357)) (node (lf 3154468903) (lf 7084360459103108497438) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939107644646129676) (lf 1130494775330652172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919761) (lf 828744798566613014) (lf 17248919761) (lf 17248919761))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 109962437705800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1130504672546062372) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088509751603462204) (lf 1107993268392067104) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507017) (lf 963880282359513160) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1130538762373087342) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 9003056033251550101540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8781695132953935151192) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 7896071238244798824472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 918839882334961728) (lf 5436416069) (lf 5436416069)) (node (lf 128108608430249) (lf 8781388847497343172622) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 864777995108745246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449731087) (lf 1130511268139532302) (lf 7449731087) (lf 7449731087)) (node (lf 7852679221) (lf 7969822184643240591382) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 900815587817930787) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 7527055302971760164908) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 1130533259983028262) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 140753058463776) (lf 3195139) (lf 3195139))) (node (node (lf 1540244) (lf 1008923977362178134) (lf 1540244) (lf 1540244)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 140752589619408) (lf 936823494652723208) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244337) (lf 9076734924254977064998) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8781587028970692018232) (lf 1138823)) (node (lf 1297089471455674392) (lf 864783497632940056) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 516127) (lf 864790089736650804) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 11745468587) (lf 810740302507048990) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 1135019264605536332) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 8707908115977032499214) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 810742502201393196) (lf 16308953267) (lf 16308953267)) (node (lf 1712329) (lf 1130538756333289492) (lf 1712329) (lf 1712329)) (node (lf 135805928259798) (lf 882795691481792544) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768341) (lf 1008913530995081268) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953558553) (lf 7379562415175108132908) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 1130537660042870852) (lf 778267) (lf 778267)) (node (lf 3178765) (lf 8560118002699601379364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 9297933715856727310360) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151800) (lf 9298122882434240004148) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 7969732107153134878732) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1130511267736879112) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 7674674278363839266836) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147925139) (lf 13087604814) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 900818892795478068) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 137999849668640) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338862825528) (lf 972878680487821344) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31338296188937) (lf 918841539252813888) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973658265) (lf 1008900880974069804) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 1130533264412213352) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 8781587017975575740452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 9076770976141740277840) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 8264952076524132401176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 9298077847537477845046) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 972855590743441422) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472325) (lf 878300893584719896) (lf 13758472325) (lf 13758472325)) (node (lf 7449468967) (lf 7896017198347805163550) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 1130522263121756172) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753462198480) (lf 1107967979624333334) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 47830836387863) (lf 918841537910636588) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 112161460961356) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101266) (lf 1130522264732368932) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 210014640652382) (lf 1062963868517138464) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119309428007061) (lf 1135017070347386952) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 7896026214343152943150) (lf 1564843) (lf 1564843)) (node (lf 106389051217826615441096736) (lf 140754334695542) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309861) (lf 9076870031144286797860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 747680011046158471) (lf 3309923) (lf 9076861052532334362712) (lf 747680011046158471)) (node (lf 128104447402149) (lf 900803493592891416) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973352521) (lf 963875879145553984) (lf 5973352521) (lf 5973352521)) (node (lf 1925227) (lf 7674593210272011567118) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 107213659291678) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 7527172388865490616350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1130533258372415502) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 9076626829067826954262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879239) (lf 107214061289518) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 140754334040102) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 140753326932000) (lf 3293443) (lf 3293443))) (node (node (lf 18144022421519) (lf 756691609017630744) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 13060808272824844976162) (lf 1098953083653980168) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3375413) (lf 1153040263003439142) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 9076897053841562697766) (lf 155653)) (node (lf 122606218043535) (lf 7084261376612771282968) (lf 122606218043535) (lf 122606218043535)) (node (lf 2072765) (lf 8265105211006091182126) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131))) (node (node (lf 1188989884648439812) (lf 3309929) (lf 8781713156148537688168) (lf 1188989884648439812)) (node (lf 128105521160357) (lf 7896125281440327368728) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028745) (lf 9298167925027583557696) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 7969822180245194080270) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026924169) (lf 819744752982736926) (lf 14026924169) (lf 14026924169)) (node (lf 167130062766124) (lf 918821190637289502) (lf 167130062766124) (lf 167130062766124)) (node (lf 1513262256791076940) (lf 137998641659924) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 1135002774548742190) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 810742496161595436) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1130533261190987832) (lf 123709622509769) (lf 123709622509769)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3522881) (lf 9076770962947600744504) (lf 1335435)) (node (lf 319523) (lf 1008898685709058072) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7896107282434980642868) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 8707908112678497615880) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 963862689837924382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1135024762163740750) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 8559964871516177481748) (lf 16980484301) (lf 16980484301))) (node (node (lf 945853788350218387) (lf 107213927809068) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864357) (lf 94569274916908) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 1130504671606538262) (lf 1990867) (lf 1990867)) (node (lf 1112522164304265398) (lf 1071946878649925664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338296188951) (lf 100066497511478) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825639449) (lf 9298023798844391161900) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 1130533262801600592) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1153022670682914852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 8560262135479863541828) (lf 9463472261)) (node (lf 95119098552453) (lf 7527055291976643887128) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7896071254737473241142) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7969930265536739541004) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 7379481342685233922078) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936173) (lf 7969930269934786052116) (lf 17248936173) (lf 17248936173))) (node (node (lf 1253525) (lf 138549740724348) (lf 1253525) (lf 1253525)) (node (lf 103915996881045) (lf 963870387090407478) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154915709076) (lf 138004279394336) (lf 134154915709076) (lf 134154915709076)) (node (lf 2056435) (lf 1107986671322202144) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107210772) (lf 1008911880586788928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 864792845495894168) (lf 7084360467899201519662) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 1130534364192292972) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 8707836070477622345764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 9076843033735778336848) (lf 2617368583)) (node (lf 127004935774343) (lf 819738700300075032) (lf 127004935774343) (lf 127004935774343)) (node (lf 5839069191) (lf 9298122883533751631926) (lf 5839069191) (lf 5839069191)) (node (lf 16577781927) (lf 6125057700878335901710) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 900827138058944536) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 7527091324072197799966) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697804) (lf 1130538755796418572) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986896979) (lf 7969732112650693017622) (lf 7986896979) (lf 7986896979))) (node (node (lf 84022336846697872777953286) (lf 1008913530458210348) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 1008923975550238806) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1130538757407031332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050849) (lf 1062968266563715104) (lf 17249050849) (lf 17249050849))) (node (node (lf 972878684850667656) (lf 1008918479804039244) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004373065187498) (lf 864786791201767470) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 7674728331454972461094) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 8560172056890246201400) (lf 286739)) (node (lf 122058542669966) (lf 7895918115857467949080) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592287) (lf 7379517383576880857140) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 7969876220142187741192) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3309933) (lf 9076870070726705397868) (lf 10268778631)) (node (lf 1044936279962468516) (lf 1008889885857792024) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 963880277192065096) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 8560172033800502018062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114358739894408) (lf 900827138461597726) (lf 114358739894408) (lf 114358739894408)) (node (lf 3691421747) (lf 963857187447881758) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1130511268542185492) (lf 14027432137) (lf 14027432137)) (node (lf 974903) (lf 9076770944255903072278) (lf 974903) (lf 974903))) (node (node (lf 6715326495144419672198) (lf 900818892459933748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 1130538758749208632) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 9003074058645175894072) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6715389545532692463640) (lf 1400995) (lf 1400995)) (node (lf 4362575905) (lf 7896125296833490157620) (lf 4362575905) (lf 4362575905)) (node (lf 7852564517) (lf 6789077436038792790028) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 3375485) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7315234859) (lf 6641602572536254922782) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 1130481580922486792) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298226494919463764140) (lf 972858889278324756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243006692703223812) (lf 107214598897718) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568025198314593337380) (lf 819750800967778350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352197) (lf 1130531059885998102) (lf 14564352197) (lf 14564352197)) (node (lf 7986815065) (lf 828753594659684384) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846103) (lf 1008906383028650038) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974313) (lf 8265042159511796252716) (lf 101717107974313) (lf 101717107974313)) (node (lf 137453853360330) (lf 140754334384208) (lf 137453853360330) (lf 137453853360330)) (node (lf 3178773) (lf 8707745998485074772004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 9297942723055982067736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505150469) (lf 900819986267308086) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155205) (lf 92369916723224) (lf 1155205) (lf 1155205)) (node (lf 8707709974640019669132) (lf 8264925058224903012382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1130484879725854732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 9003056024455457079316) (lf 17248936145) (lf 17248936145))) (node (node (lf 12147925125) (lf 878300894926897196) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 1008911880922333248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667603) (lf 138005219033120) (lf 7986667603) (lf 7986667603)) (node (lf 1711436585663037500) (lf 1044942872669356064) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101715094462613) (lf 918844288233209928) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 7896017207143898185774) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 140754334613612) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 1153040262869221412) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3440993) (lf 1153055658985029712) (lf 319495)) (node (lf 6715398561535624495238) (lf 7379562404179991855128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1468229559387750406) (lf 7896107289032050409536) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1621353597059760200) (lf 7969732108252646506510) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961593105863866925062) (lf 963859940656201752) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458746023) (lf 9297978755151535980574) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747535) (lf 1130493675953225742) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056519836713138) (lf 9076536757075279380502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 819750800632234030) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104703966975552176150) (lf 6715398563727063498796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 1130517866820010022) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 1062977062656868384) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12684796045) (lf 123158389325902) (lf 12684796045) (lf 12684796045)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 123709958062288) (lf 8781325793804024987656) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457327) (lf 7969930279830390702118) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 7969930289725995352120) (lf 1204357)) (node (lf 53330676293663) (lf 783718704340123672) (lf 53330676293663) (lf 53330676293663)) (node (lf 516151) (lf 9297978767246163886132) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3285391) (lf 9076897093423981297774) (lf 110511187370119)) (node (lf 1044936279962452104) (lf 9298167903037351002136) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852041) (lf 9298122893429356281928) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429788191944845590572) (lf 8707800029585975410702) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 107212987547678) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9298122870339612098590) (lf 12148170899) (lf 12148170899)) (node (lf 1712333) (lf 1130533258775068692) (lf 1712333) (lf 1712333)) (node (lf 7986667575) (lf 1153056754604359702) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 98966985883700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 7896026213243641315372) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1130531062973005892) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7231952429390097743908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 1153055657374416952) (lf 2483101701)) (node (lf 55528894341157) (lf 774702704026288152) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728441) (lf 1008905279020580916) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1107962482066194444) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 1044953874296242312) (lf 1130493675550572552) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927759) (lf 7674584206371291693076) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876947) (lf 109964250382408) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025331) (lf 1008901985317683246) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449541) (lf 1130538756467507222) (lf 16443449541) (lf 16443449541)) (node (lf 7852597305) (lf 140748628738080) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 900825489529700416) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 8265060173910305767468) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 1130537661385048152) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7969930278730879074340) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 8560262142076933308496) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 7527082313574408159256) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1459221259681832964) (lf 918834384776822838) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 974951) (lf 6051207674188580175886) (lf 974951) (lf 974951))) (node (node (lf 1679501) (lf 783709901133471768) (lf 1679501) (lf 1679501)) (node (lf 3154468879) (lf 7379508364282998194206) (lf 3154468879) (lf 3154468879)) (node (lf 114912724082829) (lf 1130504670935449612) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 936831191234117654) (lf 17248886993) (lf 17248886993))) (node (node (lf 17044108140563) (lf 878307491996762156) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 963880282695057480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 1130511269615927332) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153060609606975676) (lf 140750642249760) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 119309428007063) (lf 963880284506996808) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 7379517380278345973806) (lf 1548459) (lf 1548459)) (node (lf 53332555800657) (lf 140754334629998) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195173) (lf 9076843009546522525732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 9076843038133824847960) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 7896125303430559924288) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 9002749776382260445198) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 1134996726496591896) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260774) (lf 7896071241543333707806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 1130517865209397262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 8560117995003019984918) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985504407) (lf 900815593925050414) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 783720898397323308) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 1130534359494672422) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 1071986461069115424) (lf 3219847) (lf 3219847))) (node (node (lf 1540236) (lf 1135024764781297750) (lf 1540236) (lf 1540236)) (node (lf 12953559213) (lf 9298059828740921819182) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 972852292208558088) (lf 843877) (lf 843877)) (node (lf 3309873) (lf 8560262118987189125158) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 9076734934150581715000) (lf 1204359)) (node (lf 1297089473536073758) (lf 900812294651969560) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1153035862943596552) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234443) (lf 819747501761806366) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 8265105227498765598796) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 9076861011850404134926) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 819749701456150572) (lf 16308920467) (lf 16308920467)) (node (lf 1843409) (lf 140754333892628) (lf 1843409) (lf 1843409)) (node (lf 135805928259766) (lf 936838887815544864) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 1135006073083625524) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 1130538759554515012) (lf 614427) (lf 614427)) (node (lf 3195149) (lf 8707691955289546227748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 8707800059272789360708) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 6641611576436974796824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922748) (lf 9298167918430513791028) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130303739125925) (lf 9297933719155262193694) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1130517864806744072) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 7969822183543728963604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220755) (lf 117659019796566) (lf 1220755) (lf 1220755)) (node (lf 134702859493557) (lf 1008905283852566580) (lf 134702859493557) (lf 134702859493557)) (node (lf 134154915823812) (lf 138001057775648) (lf 134154915823812) (lf 134154915823812)) (node (lf 1693418338862694456) (lf 1044936275599491104) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48930482233353) (lf 105564055650368) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288604825) (lf 1135001672419491884) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338079) (lf 1130534363923857512) (lf 6510338079) (lf 6510338079)) (node (lf 3490073) (lf 9002947946860493013028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1153040265822011472) (lf 1543577607)) (node (lf 100617059377319) (lf 9297969744653746339864) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 963870381587415094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1044913185855111182) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734477) (lf 819744752580083736) (lf 13758734477) (lf 13758734477)) (node (lf 7449468943) (lf 8264952079822667284510) (lf 7449468943) (lf 7449468943)) (node (lf 114912724033677) (lf 1130531059214909452) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753462165712) (lf 6125057705276382412822) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 47832447000599) (lf 94568939372588) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 963882481718313036) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962176150) (lf 1130531060825522212) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 210014640652350) (lf 1071971067906097184) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119309428007049) (lf 112155421147171) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517664) (lf 7674476113383164837896) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326245) (lf 9076897052742051069988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1153051261475323992) (lf 1122313)) (node (lf 101716168335497) (lf 7896107267041817853976) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047094345) (lf 1008911876090347584) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 7969741115451901263886) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461229) (lf 900806792127774750) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 1130534357884059662) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549861) (lf 1153022669743390742) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782161559) (lf 963865988708352046) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 6715425585324827770924) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438467608) (lf 1130511270958104632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 1108016358136594464) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550798358) (lf 6346391613663047041048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548469) (lf 9298077843139431333934) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1107960283042938888) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 8707908129171172032550) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 1153055656166457382) (lf 286725)) (node (lf 104464276177038) (lf 7379409281792660979736) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3342697) (lf 9003074085033454960744) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 8265060162915189489688) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852101) (lf 7896125307828606435400) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 8560117990604973473806) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026907785) (lf 864780749256523806) (lf 14026907785) (lf 14026907785)) (node (lf 20401618990) (lf 7896125284738862252062) (lf 20401618990) (lf 20401618990)) (node (lf 1513262256791076936) (lf 1130493676355878932) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974963) (lf 9076734915458884042774) (lf 974963) (lf 974963))) (node (node (lf 118208171532423) (lf 819754099167117364) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7896017206044386557996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1130534360702631992) (lf 123709622509721) (lf 123709622509721)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1153040264211398712) (lf 1597579)) (node (lf 417827) (lf 1134999475275661336) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265042163909842763828) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 9076861008551869251592) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1008898686111711262) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 1135030259721961550) (lf 128107668971721) (lf 128107668971721)) (node (lf 16980484269) (lf 738671705165398036) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 95668787241006) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 963864889532268588) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 1130511268676403222) (lf 1728659) (lf 1728659)) (node (lf 7986913385) (lf 1098968476816801824) (lf 7986913385) (lf 7986913385))) (node (node (lf 48930482233367) (lf 963870386754863158) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362543129) (lf 7527172396562072010796) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 1130534362313244752) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 8707836088069808390212) (lf 10000343173)) (node (lf 99517145063557) (lf 783709903281045528) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 8707800028486463782924) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3539327) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674276) (lf 7527055295275178770462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960209) (lf 8560226080294565445652) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190661) (lf 138551552704636) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 1008906383364194358) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 138004547862560) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 140749836845088) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252196339615170568) (lf 1008913531800387648) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864792845361676440) (lf 7379508373079091216430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6375989279) (lf 1130537662727225452) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 8781623046772594769956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3318163) (lf 8781713142954398154832) (lf 122887)) (node (lf 100617059360903) (lf 7896026202248525037592) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387799624) (lf 9298167919530025418806) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1108016365787996326) (lf 6789140487533087719438) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 43433863667727) (lf 918841536568459288) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 819741998834958366) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 140754333827084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517438318590189256710) (lf 1135001675037114412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93694038668630720082395158) (lf 1135024765116842070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 140754334023716) (lf 1777753) (lf 1777753)) (node (lf 17249050817) (lf 1071975465952673824) (lf 17249050817) (lf 17249050817))) (node (node (lf 972878684850651272) (lf 1135019267223158860) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 7896071250339426730030) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 7969660047360073564168) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 7969876236634862157862) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9518673074317735018500) (lf 3309881) (lf 8707746009480191049784) (lf 9518673074317735018500)) (node (lf 999903581552427150) (lf 8264852997332330070040) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 532543) (lf 7527091336166825705524) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3162479) (lf 9076897092324469669996) (lf 11342520455)) (node (lf 1044928033423917192) (lf 1134990677303214104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 1008916274136858696) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 8707745986390446866446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13959807116) (lf 918823944785068062) (lf 13959807116) (lf 13959807116)) (node (lf 3557187603) (lf 1008893184392675358) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 1130517865612050452) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 8707908120375079010326) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 900827139937992756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 140754334187576) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 8707610890496253411364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3260741) (lf 9076861034940148318264) (lf 1089541)) (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 4362543137) (lf 8265060178308352278580) (lf 4362543137) (lf 4362543137)) (node (lf 6778560549) (lf 738667307118886924) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 6715389548831227346974) (lf 4094009381) (lf 4094009381)) (node (lf 1044953874766045380) (lf 1130484879457419272) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1957999) (lf 1044916484389994516) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086067363858) (lf 105564391891008) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 93091568025198314593337364) (lf 900815594260594734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352149) (lf 1130533258909286422) (lf 14564352149) (lf 14564352149)) (node (lf 7986815033) (lf 936839987327189024) (lf 7986815033) (lf 7986815033))) (node (node (lf 18143619751945) (lf 1008913531129298998) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 9298059827641410191404) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 1130531064315183192) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8781532974780047196196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 1153049061109858372) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259950293061) (lf 7896107283534492270646) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 7986864231) (lf 9076861010750892507148) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988677) (lf 107213659242520) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763625100) (lf 9297942726354516951070) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 137998104789004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919785) (lf 9076861015148939018260) (lf 17248919785) (lf 17248919785))) (node (node (lf 1220741) (lf 819749701120606252) (lf 1220741) (lf 1220741)) (node (lf 9002857885867424759956) (lf 1135012670488936512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667543) (lf 17181925408) (lf 7986667543) (lf 7986667543)) (node (lf 1711436585662906428) (lf 1062957271447273504) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119307280507029) (lf 109962102161480) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 8264952088618760306734) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 1130537662861443182) (lf 14967038111) (lf 14967038111)) (node (lf 3277089) (lf 8707908128071660404772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 1153056758496673872) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 7527136356769936703512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1468229559387799558) (lf 8265042170506912530496) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 15638257865) (lf 8560027918612425900046) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593105864873598982) (lf 963877532842246168) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403384938639) (lf 7379562407478526738462) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 1130494775464869902) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 9076545764274534137878) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 864786790262095907) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 7084333445201925619756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 1130522264866586662) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 1099005860212703264) (lf 3162371) (lf 3162371))) (node (node (lf 12617678988) (lf 138549404860494) (lf 12617678988) (lf 12617678988)) (node (lf 8389107765) (lf 900815588220796974) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 828737101985218568) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 8707800042780114944038) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8560226100085774745656) (lf 1335429)) (node (lf 53330676293657) (lf 810740302104395800) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 3309935) (lf 1153055660998295662) (lf 10268778629)) (node (lf 1400875) (lf 774711505488019486) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9298167929425630068808) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 8560262105793049591822) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 963859941058854942) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 9298167906335885885470) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 1130534358286712852) (lf 15101206729) (lf 15101206729)) (node (lf 135805995245751) (lf 747687700647411744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 8264961094718503436332) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1130533261996294212) (lf 761939) (lf 761939)) (node (lf 3391755) (lf 7674674287159932289060) (lf 3391755) (lf 3391755)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 1153056756886061112) (lf 4630585349)) (node (lf 55528894275589) (lf 7895981166252251250712) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115624304824) (lf 1135006070466002996) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 774706002561171486) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874766045320) (lf 1130494775062216712) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449927727) (lf 7969732111551181389844) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 112161461657676) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 1135002774884286510) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564237461) (lf 140754333909014) (lf 14564237461) (lf 14564237461)) (node (lf 7852466233) (lf 882806686598234144) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945329673) (lf 900827140743299136) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703145) (lf 9298077842039919706156) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338135) (lf 1130538760896692312) (lf 6510338135) (lf 6510338135)) (node (lf 3227927) (lf 8560226089090658467876) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 8707836094666878156880) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 810731501045317656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459221259950268420) (lf 7896125297933001785398) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7986798631) (lf 738668406630514702) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758734477) (lf 783715955561054232) (lf 13758734477) (lf 13758734477)) (node (lf 4228243495) (lf 7527082316872943042590) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198504) (lf 972859988789952534) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 17044108140551) (lf 900814494413422636) (lf 17044108140551) (lf 17044108140551)) (node (lf 1499191) (lf 1008916278968844360) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 936838887815544859) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606910140) (lf 972891874627551264) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 101715094446217) (lf 1008916278633300040) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 7527091332868290822190) (lf 2056381) (lf 2056381)) (node (lf 53332287299617) (lf 1130538762775740532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 1153049058962374692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 1153049062452035672) (lf 11208351879)) (node (lf 101716168335525) (lf 9298023787849274884120) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028805) (lf 8265060184905422045248) (lf 7047028805) (lf 7047028805)) (node (lf 15638012073) (lf 9076536752677232869390) (lf 15638012073) (lf 15638012073))) (node (node (lf 11745222791) (lf 1135014318682636312) (lf 11745222791) (lf 11745222791)) (node (lf 1071952929991475342) (lf 8265006123018195828766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1130522263255973902) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 8707691947592964833302) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 900827139535339566) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 7895990184446622285868) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 1130537658029604902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 1099008059235991584) (lf 3227907) (lf 3227907))) (node (node (lf 12617678988) (lf 1135030262339436640) (lf 12617678988) (lf 12617678988)) (node (lf 1581245) (lf 918829986730311726) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 1044909887320227848) (lf 876645) (lf 876645)) (node (lf 3326257) (lf 8781623047872106397734) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1153035866164822072) (lf 1335431)) (node (lf 10625756967207516225560) (lf 918826693161484312) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 8560262102494514708488) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342651529) (lf 3375481) (lf 11342651529) (lf 11342651529)) (node (lf 15772000427) (lf 864783498035593246) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 9298122895628379537484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484325) (lf 9076870019049658892302) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 1134996726899245086) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 864785697729937452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 972867685371379744) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301653) (lf 864791194952532022) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 864785691690139692) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955020955674) (lf 140754334285892) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 8781478931584518651940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8781587035567761784900) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 6715398552731947221016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922744) (lf 7379562420672666271798) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 7969876222341210996748) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006482449645572) (lf 3408255) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103915460010125) (lf 6641611579735509680158) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1130522262853320712) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 8560117993903508357140) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 117660831776854) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 864791195288076342) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761350267028) (lf 138001863180320) (lf 118761350267028) (lf 118761350267028)) (node (lf 1693418338057388088) (lf 1062950674377408544) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092911641) (lf 107215269249088) (lf 48932092911641) (lf 48932092911641)) (node (lf 864792845495992488) (lf 8265105209906579554348) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054863) (lf 1130537662458789992) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 9076734923155465437220) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 96218610196615) (lf 7084369463003828371480) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839118409) (lf 1008906378532208694) (lf 5839118409) (lf 5839118409)) (node (lf 15638257831) (lf 1071934784021987342) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 9297969747952281223198) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 1130533258238197772) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753327947984) (lf 6789140491931134230550) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 47830836371475) (lf 107213927071788) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 1008918477992099916) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1130533259848810532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 1107999865461932064) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 828746454143238280) (lf 112163272900684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 9297978763947629002798) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600452128) (lf 7674485120582419595272) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 1153055656032239652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3178857) (lf 9003083083436616695896) (lf 40133852209157)) (node (lf 128105521160359) (lf 8265042148516679974936) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416009) (lf 1135012667535769664) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 8781397854696597929998) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 167130062766124) (lf 7896107270340352737310) (lf 167130062766124) (lf 167130062766124)) (node (lf 53331750395977) (lf 1130538755930636302) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 8560172038198548529174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 1008901980485435427) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 7084360466799689891884) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 1130517868027969592) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 140753461166112) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798350) (lf 6420178589958019465240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 963865983540903982) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 140746615422984) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9076861025044543668262) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p42279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488e16d92219f761b247e0521f85b2095a90dc06103821cc439b80891f823efc7de87950f261974373881b10ce20fc3f392191f12486c1c28ee30a9611b490ec6510d923eea90dc7211176151c7dd865108d94866112865904b211b41ab85470e4147de7da80611f7e484c41a88a90f1647da90bc83d240a095a90ac67d1f75484e32a854908d947161128ee30fbe20d48e291e508da48461ab920f9f7e48362a3871ea41720d40d488a90f16021a904d0fb106d481e40d883ea40b219c3f35203833207740eb8fb51d6a152c08b91e0a403089432c84831cd63c740de80890f2a1e4c40d8867107e1f9c235846d04ae13cc2a482d11f763efc8ffc6610e4a47f630786c08aaf155c2a9c5530b5947ee8a5887e800f01e47c4865900ea39ac0018001000e0b648e7825703f21fa440d883f08da151c2a4819123f30dfc7df51f7811247d60de8f1ca3e70b6c12b51f18c5611522b1c327026115862b085a10ac547be291855ea3db1b9c31f8618a3d701ac23b854f23b6477c0b451e9834a3c728f3c1a31e3947961b291d0a3c700d40188e38a3c311b40b391df86aa20ea8eec1ab0a9629f28edc6550a9e11b28ecc885010e475e4338792a3ab074c1c7c071014d0e361c683d9071d474e3198678a27b088c89e51d1844a47128e7c22505b2095c07491cd8fc6472e44e87a6a3930054008818ca38f089412b9175010d4716326806904b1470e1128117033e0d6c12c91c182d21f941aac8950f710d461aa83d306a146fe2e585eca37b05142a051bb9d5a30841f88b7e9d5b0fac1f383e917153aa60ca8ea9036e3cea0cac1b503823ab20c8c195003a06428dcc229009e09228dbc58b0bd946d63b285f08fd7226c3f551b38c86093a8d8c38506fe0a328d7c125005914ce29985aca35b1b9c38151ab8dce46a631f8702a34f0f448d2c5cd04190de61bc837307c9468e212842704e946865028a01072a280a8cfc423070d467608d818ea33706fc0d98ebaa333206c443423d844600ec15b823ca32f05441a75195823602bc01647238e861db238fc71f0c121c8a866d0cd0b59464e09e81f2a32308ac8c7c66504e9209e4638819879e209c40c518d86d62304404c8a51011462e29d81f2a3131c7438d83850ab9461e2e685ec8a4b14943765185845a0a74016516180c245828c1c35d04b1460620f8436a2ff007c30c517d8cb211aa8b7c03522dd45ee036846ca2f308ac3318618a2ef09648bac8750f1545ce23f915aa2e309f4331807304e145be111847f00be08f48b6c0850fab1f548b5c8ab0f191fce44e87f2a2d319b412b916790ea21fa8b2c8a90fdd456e8a9915b0109458e8a5884aa2c311ac8afc08522bb20d48adc8a90f1545663938d4aa2af36a43938daaa2ab36241918d18a2a708943ef883504b21c442365151873e0e9c61f48af873e3d123c0c8af0f0221ac2ee48a391661cf43c1c7831145453e1f5874ca29b1f4c8a5c8a9106945261ae8b40a28f088c11e514587de1d328a1c6210912114a8a0c79f0fad44fe7af8f590e5a3d5a89ec3230c4600fc11f513b8e021d52267c4bb0b5e133a85ec425217944e622c84e2a26f07a4209815903f944d60f4841701ce07fa899c6fd0df21862898c70b0eb544be1f886910ea144b643788711045216e2a8885b0f85110611480490c820d04141824c887f11041e8843e8eeb003c3ba87728d0f1a1c260512b8bbe44a63b09127a15221a23ddc8a50f754496115837b04fe09ca891c623047944861c287dca23f0c6c1f2511d86260e22832d065202a405c396901ca0cb447482a873120c9447639c872f20b5446e011818ea23320ac22a51178236064a406c89510190d1e221822900ae00b219bc337068e0f9288ac29b0589444e45587ae911f22a4447511199fa16b2887c64300ae1172881c867106142e645587d48fbb1b9c390411d823a0f923bfc77f0fb9217e44a885e8f7f440c3df47c58d5e0be23c2c7850f89212685c8848a21b1994139510b845609d2884c1210319441e08d818ca20b100484d5103917a21a2880c14f027a00b20a4c139029200b287fc29b05f143f61fb843c8a17142c271479f913a1e7a445c3f9087920be41787b1912a1ec2401c89d11151e1e3c388028eaf1d0c3ab50fb915620aa42cc8bd10b11e163c28848a1f342c4435485d90e2217242dc78310b543de1fb81f4a1eb20c443387daa1e720ac4558880a1e310140fa50ef881e10645f050ed8dea0fbc3a750eb87ee10da874c29b05e9439e37a870d1f0143960a881f29177198438e47898f1222ec3b050e38ebe438685488aca1bf0fd421b50dd8772428a86dc22d045e0f9286ad0d50861436614d82caa1af05f40f050d5a1421d82869c409217d43468638430a19f090c1fd82c4a19b048c10547fd91621ff2865c445088e16b2864c31305360fec1f250c7a162207a862c3a70746294a861ca0715aa43061fe814303e542fe186836aa17b05d410550bb8fa621d645487de904b1e1c41247718ee221d42fd50b99136230a3f6c89b0fd942de2e48760a16b046c01650b38a461502858c8b1115d42be40e90ad917a1efa855c8c50f8f21c43e350a9917a22ea853c43707a60e22852c3b721470fcc21b50a1917622f440e509f81ba10040fa509d880a426e0a281f28bc707a42de840d03f917862f185950bc1) (q (ReplayFast.packedGroup 6 0x44967358f1d1f6a08ac32f912504e63b8c1be83750a9607ec2b0820714190036144800d1dc607440538681808e01140f8400d851200347c4865900da1a0471c926924df029c02381f0a4d307740eb8fb51d6a152c08b803908da20dc3cbc8ab0f5e04b2340c0450202029c78e8e6b03f6480a006c22b0cbe4494139867923a63b8c1ab837d0c3618c47de806b1f7e3ee437186550a9e476c41b883b1156225443b87b902d200343408fc0860b3e5c182879724d2066405380471d6a06c478e47979f2e0a047c4879724d312b47da81bf1e394936902846c8f2f3e5c3cb8f1d036206fc75a924b1f691e5e036819923d23b8c3cb8e391e3a06c40df8eb51f6a046c93485bf01160d5c9268fbea4d31f84455882b246e14dc01e8fa68f2f196403682250332040478e8e6b036206fc16c8eb51f6a095c08d87e9103620fc23685470b261dce8ce8193084a4692182c3050c361dcc3cb84a51f4e189c91d526388d6486607691cb10711e5e7cb86790cbe19747c48fbf06ba498c93f4773814649bc77182811f1249a43b943059f2e1e5c1828ee32432498c2528fa7095a3ed471c80a1119e233439b87311f823ef47df86330dce1974941861910621b3c33d88671f72223415a84cb0d2d4a1e2d385a30ab5498e931809714394a163958fbca43338e47cb82811f1201b43b98673095a12947da8fa70e6e1cc47de8fbf0dce4a0c418882910ce22a43f3883524314a0e01e84548ee71dcc71c528187ee07ba3b9cf97013e1dcc7358f1d085e29b494083d907a2080c20e8a61220e0e641a58a52a5033e5c78e842f21d629b23b9c65900da089416c80ab04ae473c3f087e903f222ac40d8773107e11b42a3919d031e3ad408a8039001d0c167cb815300d649bc1828f890cb20d6c93f84ad1f6a152c928d25108d949fe78e8f97085e49f65a087f7169149ee8cf842324ef0f7c1794305a4de1e5c71c8f970456197c1389277060949e68a5846ca4ef49847d384ad1f6a38e401e810f00d6152c1778fbb0ca249d62369273a23220da938c61905461af417c4305a4c23e9c01e865f045609c416886790c623ee426584531062219c3fa82b5246a0c12937c06b02a63e5c1408f89044a19641ad82590fd2206c41f846d0a963ed42568f97013e298478e87f7085e29b23cbcf970f2e3e24112806d0cb23c747e086c91f7610bc16d926d84ae0c1c8b2d1650fbd498e8ea92631f6a3efc39b865d23a63ef2935c8bb1f7549a67cb926903a63ed439887371f7e3ef432e86e70e3a05f438d52699f2e3c742178f8914da040473582d91486107c21b83d505e5499e33c92658c021c6a3fbc41d070e0f4c21b4797808a08ac140865f04e61e5c77183851f7e498c25687f6a4c747543fbc7311f691e5e32f8281045609cc138842305a201ac78e9263095a3ed42a5842f060e1fdc40d883f0f2e11b2931cf1d02a60404735820703f62a82930c65f0502491e2529246a4bf010408b845502d220a43d9c8a90f6549761ad8258a49f110c028924ea49714dc29c924b1f4d496e19d83c6a4b3484c902808b844a022a92bc67d0d2d495629385aca4a70d948ed92518b7e4816902883ca49f137c22e524d8ab2064a8adc65906ae0dfc2df8ee30fd2152c40d883f08d909d67db915b04e948ee91d8fb8a49718ac7de5227a2ba02228fbc0612425456e91d85f500c2489c32f865d1f123efc8fb922d22b5489e0308fb90c4e3e9c3128fbd0a6a3ed49258795103620fc9098fbf0dce489a925d1f50111489e2fa87950f26206c433883f0fce11b490c85470a96489c7c45249845609ca923c6350cf144664559118a48b3ad4921c1af1e39460e112805f0117195c8c1408981120004045524186fa09ca91fc5470a963b8c91ec1cd222d09d67db827524771b3c7e052278e420e14771521d806e115290ac2a307c945ae8b5882a901f00dc8f8471383f63c7213acfb91f6e0184913922d010a1e543c9881b10ce20fc3f3827506ae16fc7c487131f2e0df41bd8fbf23b63b8a389cfb70e261e5e32892208e2701847db922d010a1e5440d883f0e263b8c8ed81a90f26219c3f3827506ae16fc7c4880f0f1a22ac415846d0a8e1e5a6abc42f07511e5e7df8fb70cbe0d5c3cb8fbd108f1b9c38d47978f2e48d41d44797864e48dc75a471380c248b4042879310ce1f9c13a83570b7e3e243ca881b107e48c47df86550e1611b2340c5fb0d9248522dfc2250cb2096213ac061245a02143ca881b107e01f413a8ee323b648747df42758f26219c3fa878b115209d47cb81d50b7e1c4c7c4867f8cbe44922dfc79310ce1f9c3ca881b107e1e34455877310ee355c32e92310ab23e243908193044a19648be86e1022a17ec2368257001e19f433f86810b7e0b6427a8847022622c405d8797015909d69178fbf0caa454c7c492350cbe08ac13a923985a20c1a91bc53708aa3e9a91ac42f1e3948767e0921d246748342365231870a48be2ac871ea45b00dc019922c8e273efc32c82250f1a1e543c988ab1036219c43b883f0fce11b412c82570e260b442fd867b0cfa3eec32d86c0a45b3ad4915c5371f4d45de11281a906b645dc044522983763c72913c0611f6a486c7cb92271f1208ac32f827f224a09cc771837d03563efc044915d2425489e7da8659044a01848fa8089244b1e4c43387e704ae) (ReplayFast.packedGroup 6 0x1c2388fb708c220c47da848308ea1c4c7008fa71f120a240259247044a01b432c80a70cb619740cc81d103ae3eec7df8ee31d6a152408b836502d21ee444a87e505b6096a3d2c8a90f49488e44e88929063001c2388fb724460a240ee927b014e3ad402580451f4e38e441886450cbe196c32e8f891f763efc11282db00da1c3412d87e11156222491d9237856a189c26592569063001c2388fb70cf2186c3188fb9056a132c91b883110ce223434b867d2441488e0038fb71c02018423c922d1f4e14dc75a92232523191432f865b1f123eec11282db04ae4a3e3ef88a90f163c740d78080a38301840ce81172381488e7008fb7000e11c423c8fa70c6a19e413f8f890cb2089429b8eb5245a018478e81af24454a168b28302a4ff0b441815225804603fa8e0c3650a9e47042df5223a44a0202230cfb708c23e2432c806d1f2e3c74217922324db0894936527b83b249a602380a6a49b1aec3f4881b113148de31a8fa70c3648d60208456a46304040f8521b801605922b1cf891f2e01b400384711f6e01f423c828b1f4e18d433c865b0cba3eec7df82db01161f7c45487ef246a0c1a230cf97000e11c47db822b0cbe1c4c7da856300c201ac03384611c023b8c735828123aa19e413891d3008e011431882e51f7a3ad41a88e391f720b2419382b517091c4e0038fb7090611d470092611f4d158e7cb8fb70ac63edc32f8f97000e11c43898ee31f6e197c7cb800708e20034700828124c219e48e98fa70c623ef47dc921b014e011c0228eb506a238e419384cb033e13a452a521b8c02160c38d400d9f2e00340034563a4623efc2b186332509158e7db865f000e11c433c82811c0211e42b18fa6902322f440883ce8ac7158c7cb47139f7e1c4c700828123a64a12389c00708f23e9c2b1c5352509024e2938124801b11e491681a91f4e02043c688ab0f5e14dc29a8eb51f7a045c2b14007801a3edc049800700e63e240378e6b05b219640388ee300b23c743898fb52407069c93447139cd63c7477181fb05b219643898225051212b4901819b1d6a486c12d835706ca3efc32e86790c021c7290dc7e10fc622ac44e882b0f4e03a40019236a407281c90d8a428e271c4c90140079f6e00340498e01249a3e2432c927b24fe01d47358059243e1f7c454878b010a48b40038fb4a43f089490f527f9c023b8c8f3924d1dc63e2432c805924fe3ed42a5846d106a22a43c580891c0149fe93f8e01245a493403d8ee324f63e2432c805901061e543c9881b10ce20fc3f3928f08d949fe700922d00b2021c3ca87931036219c41f87e724fd4a3e02c85bf02c603d44fd527f80b23b8c9268f890cb211b403d927b0b7e058c33b80f5140d49ee0cc8e010126016493d81d502f605e40e68fb51d6a00cc0418795103620fc9099282a4f749347c48e0101260164771927b1c0219647da854b08da20d4454878b0332022293dc199245a021c9168ee30cb21e343ca87931156206c433882b107e1f9c8ed846d1f7e151c32e927b0b7e0d5c3ee87211f7a180433c84a123e23e9a93dcee30f2a206c41f91db1f7e19642368547076a1c7a926c0770221486e2138206a3d33efc04ac37d0e3d024e90d80731f1219647cb80711dc60164926809300e601bc0388ee31f2e12b48f48f891f2e3b8c1ad8e6b14c20b6493d8a42812701cc0388095012649fa926cfb50a96493293fcf891f2e3b8c1ad927ea43738049478fb524363e5a947cf9700b24a3c03c80751f1239ac91692290cb24a5a947d22d1f2e0164771928f25223e22947c1a9251d4a467cb8ee3035248b402c80771cd63c740fd80830f1e22743e69290a46f492c91b52998ca213cc235529785b2471a94ac421040d4a462178218a51f021c8ba9288a49b4934944c35b0b7d4966373871ca423072c053520780da4962892c0f300590c160fd8e6a84eb3ad47cb8fbd06a20c9c529400d84ea38047db8305051200349088ee30cfe3e2494484ad094a3ed47d3865900da066478e81b31d6a046c892846d106e22ac41592071c7200f48f892911f79481e03681011cd60b6490383c5251e0632944d2111dc6066433f8f890512029c0228047002a1964036928908da20f443387e725260d5c1e183c507e607ba949c06d0b7d4a262a3819306fe1c2c7df5211a42212b47da81a71e3948460cc8289014e011c8fcceb503363c72892c5470a9247e40c9400d9f6e09d47008305001a12947d384ad1f6a0a240509125242219fc7c4865900da38e401e928907860f141f981ef068648fc7de846d241247c2944c06d2446481a908cfb704ea3804182800d094a3e9c8928e39007a02842568fb505123b8c035854b242219642368837115620ac3d791f11f7a4a2475a9291868643dc1e35289807a045c09652119f6a3b8c2a58fb704ea38041448f890456197c139837d0ac2288a892c305001a02842528fa7095a3ed414481011e3a39ac03391251f12196416c92691dc6484490383c3078a0c849448eb50236441c947c193251b173c945c42104194a26033804123e23ef4944846d106e22ac3d78132a513151c2a48fbf0cba1f72903c659044a0d5c1bf825b1f7e1fa49039212a42319641128e6b00ce20c4414886711521f9c41a825b08da484c90852838e3e3efa934c0670a9607ec23691e11072002c44e87a701d1))) (q (ReplayFast.packedGroup 6 0x192c04a882b1dc6074c13a8fa70c4207347c482250e5e3efc900825906ae48ba900c04123c744643f041cd812a20ac771800700e23e5c0e69243221b08ac1c2910c839b001c92180070cd215648d88665039909d604a8535094609d2415cf971d6a02544158f8900e6480475a81171f2e0254003882b1f1208ac8f18a1d09463e9c94d8fbf0cca09cc1c18f1d085e43ac50d51e39d6a3e5c4158f891f2e160c8f152019d6a045c0a98f97000e192c04a925d10563e2478e92011cd607ec8f0854f1f7e19948d180a3140d468e11591a3040d48c68fd866ca40348c404a482b800e480439a87e11f7a22ac29a882b1f4e18840208454a5370d7c8f5525d813e0252922c22b06fa199413752418e5a3ed291fc22b248148ee1908130a473188422a51dda3ba3ed2914c22505c2095a90bc22504b14806112864d24b947d61bf871ea31f089494c82e1242d380691c91d08fbb0e140e6472180f208ac1c2918e839b001c39a87210dce3ef204ace01012a07342a387dca3bb48a400347dd800e1264325806108da47d491d4793806606dc04341cd800e380404a84990ace19a425b864b00c249140e68f89051e08945aa854b0a923b8c7df837f23ba3ad401981b7010e1e543c9881b10ce221c3f3825705b63eec33087dca3bb001c24c8b550a923efc2a58ee306fe07347c48061247e01d490041cd80c2001c3258499039a3ad401981b7010e48ec3ca921310363efc443929a839b001c24c81cd23ba3b8c03c837b222d073603080070c9612640cc81cd24763b8c94bc54b08d94916003809524531ce47cb51f3844a47ca8f4cfbf0a721c9c7de51e78c9a487a8e2c6210c8e19b204acfb51c02018400384850c9602548e291e91f1248a47cb92450a8e11b441e88352476219c45487e70f1616fc1ab83c323ce3b8c2ac8fbf0e4e3ef41a18eb5252300cc0425245a3d23e247009297248a47a47c492911c014a867de929f0e4e3efa94fc37f245d4a460308007090a14dc9488fa7253b00dc0425297800e1214044929180c2001c242864b0f261e2c43388a90fce454c2df8fbf24730d5c38f52299c02471404a80070cd248a42598007245b1cd429a8fbca453001c2429229143947a68e28e0100c2001c242864b012a08ac9168f9723d2151c236883d10ce1fd49488ee300f20dec1e2826d085248e2948c0070c963804242806123d2151c23691e7247549063329240a3d348b47cb8e0123d24a4477151e99c02479c9168f971c02018400384852476476c8f4522d9c02018400384850c96478c2a3846d245248ea8e2ce0100c2001c242864b033248ec2368547245a1e543c9878b1036219c45488870fce4a5c7c485bf06ae4a747cb81d523894a760459282a52f001c325846d0a8e4a5c7cb81d51dc6153c7df929b8cca0df43eec7dd0cda187c7de5297800e192c236854723c5490e3978fbea45b066400384850111478e00387350e5e3ef47df87978dce155e332871a812b001c3348295012a3b8c1478079045638046ac864b090a018491684b308861e5c948854708da20d4454878b24863ad408d8055005a02148f180b30aad4a463cb837b03aa01e4948479780c2001c242864b06f6075403c923b08da151c0c9811502363ad40198796a45b018400384850c960dec03c922d252e151c236883511521e2c9218eb5010a00dc915529783aa4a460c9811b248948b60308007090a192c1bd81d500f2356491d8a6111ca11b42a38711245a164c0c981911f7e005409185cd0cca1c843ee85ad0a8618040f884d708b9025670091e701294a3e01b920f910a3ee64338793010902567dc84711c0201740038669052a0a3c325923b23b611b47df8547012946663ca91990cd93ee670080070cd20a541478fb906ae483a934d1990f29483e02e80070c96121491d91db241e11b291dc007090a489a916c007090a14dc9258fa7244300dc8e1c45522d6021a7dccfb91d6a045c019805d000e12143cbc0870f2e1e327dcc1db00ba001c2428a6106fa3efc91391da9f6f045c0d081689133075c9344877a2ea0202418c52f0b591b8635d84618bf622444558876801b01a48e1400788c201647db800d1c0201c4039806f1dc63e2473582250cb2001c32d865d1f763efc17084f30a9e0d944184007801a38043708fb7000e0a2423886790c623ee4230806f1cd601cc7c480711dc60164910889385b2196411284f30d2e224c44c889d103620e43f187ab08de096c444c16301dd1b86230800d1c0201cc7c4865900de39ac0388ee300b23edc7cb92890fd2206c41f86e10cb619747dd8fbf09e6153c23746e188c201640068e0100e23b8c0398f891f2e4a243f4881b113201bc73582d90cb2023c00384711f6e19e43188fb924421a5e27985558cfa1aea006c46100b2001c7db848308f23ed47d3922d0a6e3ad4948800708f23e9c2418fb508c23edc31a84710a6e3ad491680590cf2003413f8f890cb215547df91c11dc601d4735928f243d15562308059000e120c7da84791f4e3edc23886350cf2003413f8f890cb20084008852d08ba14d47de85551f81158e45588888aab08942618d590d921b3c7dd8fb905b619f431282570fc222ac44488770d2e17ec15a86e11c721c6c26b85550b59003600384831f6a118402c856300f20034771483184b61c4e902846e88c3) (q (ReplayFast.packedGroup 6 0x448a0cac1bb0329218e3a1913a90c3170489844cf89f6133a0ffc1e903fd08ee111823a8483088c1204239844608e211fc223047d215e1ca90d2840307a410041fd83d207f212dc22504b5094e112825284af089412b4255844a095240bc871102d02b643880ac908b21c4437481b90e221123dec8710f791df640d877c8f57206c3d5479590361e52409c86710251dee433877a907b219c41e47d190ce1f423d1c8670f45210e44d88428fff22943ff4815916220523bcc8b10ef1210645888408b3f22f42cf4805917a20123fcc8950ff11f3e44a87ce909f227442747cd913a1f32188c8ab06211e76455879c8edf22a43b745fb90fa17ea42ac87b0bf5214e43c85fa8b3f21842cf481790ca167a40ac8630b3d148642b85209027215429047f990a614821e7c817079d1e6640a83ce8ef3204c1e743118ff20c42056c7990159003e3bc800e8eef1ddc007476f8ede003a3bdc77b001d1df63be800e9f2f196403684ef08d53e2603392989dc715fc8df4eb5890647da735c229236538e611591708a4b1d14292423d8c5208f26acc06d22f91a1e22286868fbf171c89a47dd883e437a376c7450dd90a9611682a484e308ac138426f845609ba260c4450981178e10a85e2849f08a4127424d84520932125c229049509b6115826c8eab1d0c3aa431f845e0c7a124c22904911d663a1875888bb110c22e47b980f2443233fc0790cfd0bae221910e84e7019c0368e64812b137422e40078fbe001c0368f890456019c735809504e601c46ac87b90fba3e5c1bd826d01f20bac172910907ca38061e183f307891f76139800700da1f747c447e98456064407c826c8f73001c0368f89012a09cc13e87b88fbf001c0368f8904e602540e887b98fba3e5a375c16d005916fe078802c859f07e407742c985920f541674273800e01ac77141cd8f7222543d44007800e1fa40e6848108ee3ed47d385351f7a1cd439391691f2d07363f48095000e07347cb82731f6a1cb43998fbf1f7a22241bf86e70dd63e22139c7df000e192c2df8fbf04e63e248a988a9105721fc33642738fd207347cb8e391d6a001c3938fbd0a6a3e9c02087df24e609ca2dfc1cd1f2e4a7c3f441cd8fd2073400387390e6a0e7c7da8fbd0fbe14d47d387dd1f1220ac2df92011d691f7600387390fba3ed23f4c1cd1dc61fa48fc4887a41211aa3f4c0070fd2120423b922b1f691fa6771800722b63e243f4861f0c423ef429d8fa68fd3001c0e6864b110e206c3f485bf02ba11b441e8867110a38028adc095000e456c7cb88891f7e1c9c3968fbd0a723ed28adc0070e7220ac7da50c98c76493a7e0c42321913eee3f9830686e709f4039822b22e2198c17382ed06e53c7621a925a84eb0a9c05e4273812a22247df827d00e608ac0e68199000e192c23691db0a8e3b8c1bd827304da198c13a8fba8fbf001c30f86211f7a14d47d341cd812a001c0e68fb509021ce439687331f2e3efc7de88890dce3e248ad86ea839b073400387df08ee48aa444c07304fa48fa3efc1cd249622247c487df115221fc700c0070c9619b241ac81b0fd11f7e003882b1f2e38e477192531f7e192c3ef883508da151c70080069c73025400380710a723ef43938fbf06fe156491e4889812a0734003807311123e5c13e923f23d122260e6882b800e1cd429c8fbc8fbb1cbc7df86650ab21f723d7c11b005a03543d3c4bf09c90dce139830586e20f920e6c0071d6a07341828f8906e6120439687331f7e3ef437386eb000e1204325835706fe3b8c2a58fb723be11b2375c00711763eec112864b05b6095c3f4881b107e48ca1b9c3051f1207340038fb5105611c423b8fa7000e025429a8fbd1f821c9c7df804b0886077475a8d59253e3b8c08b86eb06ae0dcc8e887e5112a1ee40b481650a8e164c29685e70b5a049478e81fb1cd601bc05b802d0c2e183438d46eb9d6a045c003864b23ba47f43f087e90fbe1f8c455881b115222743d7883f0fde1e9c8f58eb5022e02540ee80070c960c1c21483c106421bac7dd88891cd6040471c922d807204aa444c4f3111211ba375c53511761c7c37583530afe0ffc3b651fd844a095c8f5c2d105b63eec8f1c66123fa22ea8eed1d10fca22543dc920d02d120ae0e68fb5060a3e2475a882b23ba3b8a8f0c6610e354776003864b24a63efc8ee8fbd0c3e221c40d87e923a20d5c38f866d0a8e49e443f4887800e192c443866ca3bb494c7df80070c9614d43738fa70c4201048ee835724d6459e1129166a3bb001c31091e323a120ae75a8fb5000e20ac9505169a53e3efa8b3c2db22d144ae8b3866c90573ed4003864b0a6a3e9c310804124ea151c41585bf06ae1c44941482b9f6a14d47d380070c42480219ac04b09464752182c1cd000e0254039827d247e3efc9208095039a09f4039800703ba0c142388477014e012c7d34305812a07340ee827d00e648fc7df822b1d6a001c3258d590e4e3ef429a8fa710563b8c08b854f23c247ac1ab826d07860f141f98335083e0f9478e82e5060920ae003809504fa01cc91f8fbf0e4e3ef40ee822b1ab20dec136827307860f1433183f3066a107c7dd83e505ca39ac279870d14c909d6168819103f203e4735929909e620e48e580ee839b07348ee42598b7644aa0e6cf97000e073423b922d1f4d07367cb8eb5000e) (ReplayFast.packedGroup 6 0x175c8e68f96a467001c2779233000e13bc95a922a8afb244c0cc8377000e4b2c72a8e6f0afa39b2968c61b08b94b3e7728edf0e723b9a966cee50a923bb2965c913000e027c965522ba4563b72965c4ef16a52d6e21282069227043c1bb8007122644340ec92bb0ee64b040fd923f008a027c0468b5b09de4aec3b992c103f62a8c10485a10a852d6e8e9860b0c1a13bc551820925621684551820707b2049401680c916b613fc5b152c387a207ca960c4731e35244e1bb80071226395492f847b1cda07640ee853524c239447338e7506a23994193835b2582459c96152c18cb64b02964cbff02c62f62963c65d108d244e0878443008a001c48981d903ae3ed48a992ab0c6a117409c808d01923adc115802ca58b01cc32f91a29227043c95f8912a58730441c6865d2583027c92352bf8c6a011475cc0d508b9244e489853506ee001c0ee835124d64a948b481fb1d72043c864820707a21d6421092b10eda1b7a75cc47d1d7144ee1158663249200b418c81249227043c221804506ee001c7da9153255207ec31a845d09de454c0f182891226023489d52bd87a2426a89dd1530512011406492bd0059244e306891323a644ec10452bd8a4e04942a083d307b20c6418e8315077e1c0c3b3843ca57711cc77052b9991e4ac457e52b789c638ae2d185ec910f38ac7738ee10c9613bc033803d110e490295ac4ef0a96323242fc84f105915f6035854b0c9611b441d885f0afa175c72b52b388ba18fc2a052b18b9a0822957cf1f0a963b428eed1dd1f461cb47cd52ad8cb6491a955c47b1f314aa623d8ee49d733f4c75c84ef064e2b62953c4bf01714a9623e8ee6a53f0f7c1c852899dce07ec79052439dba07ec78b52019dbe07ec78c51c78ef61f9a7cfc4530bea11aa3b9c4731cd11a0632c910886ef1a041bb4463a1e649ca1bbc071000e118c1bb8773014e47540e88f991cce3c642eb847b09de323c2f986c91f3e46c68e68f888ee70a041448f851cce196403282d909de095c90091090fc611cc4278f950c6a11742618f19253e49b21bbc07108c6001c1bb80a723aa07448a98f991cce3e6c78c85d700ce1a1e32584ef24850dde038800708c60ddc04f810f25121a1c13e84ef1ccd1a1e00384ef22ce39bc32591b10b2614b43b98e692546471a296cced0a5a135c2d685e71cf1135e05984d70d0d4a8e9398621008247e688c8880a363395c14680071cda175c8d881b3238e48f43b9837f23f2324a8d8ce6d14fa15248d88e76a51301c404f928904fa399c7cd80670c9611ac41c914b109e21fc281866d24e6130c30d845d1f294a26951923321a64a22951d22f14f6175c0d98c8f0ee6471a1bbc07108c6001c8a981d324d609f4003925f09de0dda8d8d1b10e3d0dde8b4925f08fa019c7c6865905b2442493681f9042206448ce8a4706ee0bcc950c3d503e54a7e10a8504a53715ac2bc8a7ca53347346ac52898a0e212c8a592891ab23e32944c2732507192c23551e780ca479a93cc64d04ad49ce310866ca4d711f47cd525f88fa39ba92ec64b248711ac8e6d1630a0d442603282d904ae47340774463800e118c884924323ee475292dcd5924a7481494951f78502001c72b810f1e2e019c27782d90cb247dc12b84730fc63c6c91190c91e461a5c79286c91e55490e00384632485493e27782d9015619648ad524ba39a094a921d1091cae3ed42778b5323ef0a049175109a2d247dc0e99108a483131c8a151099cae13bc884523f88fa11cc7d5523384e639b49008f8aa45f395c78b922b80ce480632c82d9226b44d46ac51fd8c761172884ce571e42019c3259108a3bb1cc48ee51f98a9239da8fbcf1f0e723c828b4c47d1e413ed623d8f1e88c7001c23191d51f6a45a48fb85f322462d4a8fbcb5309de47ac73651ed883e43aa8b4c00722d22d4a8f5c5d716ad477639c8fd49f6b001c8a9910d24c23ade139847b1cda44c47c5446380e20e4c003846304563ed404f810f1d6e164c3b991eb09de477472851eb872610bc8e7d18918d53ade1c991eb0ee6473c0df81b11d6d47ae8f584ef1cda175c0df8a7ea3d7274453d81bf03623adc08d91e9818a00b27dac4630502001c8a981d308fa11cc7378fab09de14d429b8fd307263ae41a881b122f9118e1c98071000e118c04f8fb50b261dcc8e391dd8362473e217918914d9471e1398e511d6646ce7cb865905b244d28c7ca7b18d6085c6474fb587260a340038fb50bae06fc53f8a7b0be6448e364916688c70e4c0038071013e09cc23d8fb50b261dcc8c484631ca210bc0d88a7108be29ca231c4ef085e29c463d81b108c6448c75951898ed610fa8bec32714ad45ce2f385ac8ee7046c3b94fb59cda10bc7da517187fa07d28b4c4ef1cda1ce4737516789de13b4739515b81da473412b515388f611f47e1513b8b42150289ac83f106a095a898c659085e448e16c926ca21f198c138510d88f611cc7d4510988d620e442790df8a0e434e2e985929f7f11f475c4fbd8f62003a7dacf8b05b201947d3c65924d922f633e924c9163068492f48ab8cae45ca454c66523111fa603c87e89127019444948a580ca473a44ec05f238d226e3269166912b1874336487d8ca2463a34bc6510d2d0256221809490f7016c8f3487980be487a438c44323d921be036925290cf01b494448658446)))) (q (q (ReplayFast.packedGroup 6 0x19ec8ee85d70cca1ee413882d110e23e6c2178f1690e3192c39c92031dbd17de03384ef0c9611ac41c914b244621fc939866d1f2a17dc30f872f1f0e3ec47d988871f5d19ee033800709de08ac23884af1f323f0c39787350c963f2c7e4846b0cca21c444388390cf63f1c9118f869f1b48247c44f8785ba1aea78bcee725120694732821f0f9e1ea2759c4ef23623f42739c33d086a0f1a734c27d03ba0dec700ce0103e53996031924a87073c848fb872d11123ca2139ceb31cca0ddc13983831cda11c42568e6f094639a432c927310fe452c43a825705a2485c1ab846d0c42226c739871123fe39da738c42108790e0e003837708e23acc7328e570bae4a648b383831cde129473486c31ce2131492f43838e5a1ccc1c14eb380ce001c277925b06ee11c49338f171d663e3425684a51f163e1c2eb8507109a212c87d914b08d63e242fa8f910d86113c2628f8e9d673c5c03384ef08e2192c2358837107243ec8e5884f0a0e175c7c584a31f0e188422a8003008203ac75981f921be490a933c37708e214b4003525f8c4e142442690fb089d496e0508376a49707ec07752418e5e1cd41c1c3831ced3bae7758eeca28713148a151f79e421ce478c51b3909e14228b4c3d503e93bae77488871dd5437e038919c8877107c21d468181460dda296c06523651416310866d10fe21d48f3415f82be1dd21c1c8871ce90dde1bb83830a0a14b403986811caa45a413e90dea2c719b4939861f0e7239a473a85351cd9437e7338e57034a10bc53e8a6d0a9646242c98e6c8d0314b4039838323ee1a02869d1630a051a06003837707061414296925b0d0104fe09f81249dbb00f492048878dce4782340c0730d02029c0258045110d1a06773864b00ce13bc2358839109e09f486f92ce8a5b14141c18377000e14b43408edd22ce492c73286591caa01a40038e5724be29f4236819b034e20e47288e6d109e14dc8698e690d8614242628e70a4bf196c2a792671ced492e1448e651caa399c1ad8e57034a10bc53087f714d93b763408e6506ee395428283831ab220e44278e57000e29ec0d390df1cd91a06282838306ee001c277924b0d023b72925c00707060ddc282924b24b7001c27786818d0229ea925cf971072213c27790df25a52d6e3b98aff02b2313a3b9c15d02b62b8a340cc8d02ba056c6268b5b15f914b6282838306ee1dcc72a86810ee614b4732522ba1e6113a296ce6f000e19341bb8e5500d214141c18e572456459c296819b034e394473685371cd249cc43f887522964744917c15d08d914b672a8e6f021e19340348a7d0a9639b42c9852d256239a4503927302c621fc43a9216a457193404c8d591072452c427887f0a0649cc33684c325a239a23b9c00706ee14149158383245e1a063408b5b0ee548be282838306ee48ba91fc5030cda130c968522f800e13bc003922b00c648bc0fd8a7b247e081c9588421231d48fe1468aff02ba496c5718f8d0762192c577846b042e4732915c4ef245544c653f92b1140d1dce50e8b5502b62a82340ca1d16aa05745a045058706001c34085051cca01cc3b9925f009615f614080a68a0b0ddc3408e550afa0e0c003806924be1dcc32c863522fa130c89888510b26491c73b85d30cb6153c8b3846f22c61412898c3770d02395400383830afa497c3b985371ca214d473a86590512399c1a8819f064e003422f8a568d030e0c340913100e647de1409169814e011408751318d0201cc2be838306ee001c91f804b014e09f4003926b254a45a40d281fb085e164c958918914093ade1e883908d030e0c3408eb70afa0ddc00385930ba64ac42399131021e47dc95f8f86a3ef043c00391f72582491c864865b1e46224c79251f78cb2019c00384ef03f60b640778a0b239620e43f1846f02ba096a8bec04b22b718d422e513180ce13bc95d8edd009618d4923865908ba214432d84c31dda3ba428282e1109621d48a5825b0e2a11ba7c9c1a514413e164fd92b114491a0600384ef000e0ddc75b8289070615f489886811f0a3c5c23981a51f0e14d429b8f9306a245f475946819d6e0a241bb915b24021a028adc3771d6e0a2489891f706b6018c0fd82d9249603ba898cedf1dba3b440339130a24710bc9364fbf8a6e07c27dac5a30be13ade0038eb70afa0ddc952916900c60b6432c82570fc61f3491f81fb221213f429b821b03363efa75bc47d1f19244e16c915a8afb0e0c00389130afa11ec7364913a21a012c03980a70502454a428c65d0cf115f62be800706ee454c144910d0c6a4aa408790c908f63e2c7e288931f8e196c33c47ab81de14143d588508afb001c9558eb71f690e0e1bb89130afa07640ee92cb1ca2395c733809f011a10bc93e83831cde197c8e9827124920d4473a8423064e43ac60b4383a4fa395c733842f1caa2d548918b490e5e058c73b8b41070643aa93ece571cce10bc72a8e6506b649f2962c207084a109c13651cf87ee07ca891caa1252a2d222bed1cf06ee3954736854b0afa244c0038e570bae324c2f99123191948ce02091f0a39f15f44898377000e48cc96291cf111213bc96b92d51e3e3f2c0fd854f15fd4b5e9668c8ca39f001c27791cf25aa3c7c0fd8afca39f001c7688ee51dbe175c21791cf191d48ce1bb891324654b5695a8006a5a713bc7688ee51dba) (q (ReplayFast.packedGroup 6 0x47aa0d6c7cb03ae06b278ec53f1d4f16842f647cb8f963c4c83d8f1d20d23a9c7914f1d8f963c4c828823120f6041c72782c91ef20ac40d38a1301463c7451841ada0a2010c31781ad20d204140838e9d1c9e02ac15891471f0b1f5c243c79f017906b63e58f1320f640bc0d69051090e3c8c050809f1ef210bc2eb8b4923122d5a791d05120f6121c3e58f131e36040474e8f7903f6175c7c280a322613c6e27b90510462393c16484e90562131c51947cba0a241ec78d8f231c9e04040838e9d1ef241a424385d71f1e40bc7c887cb1f0d3e6e021862f08aa0c8c7cac8330efe08fa7c8c0430c5e44627c7c1d120a241ec834848700e214b47ff867f04fa12bc0534f87885e06fc1104f23808618bc15891470fae1f6c3cf91031e3a114c2638f21a0d2041405e80ab1d393c7623a907a9e3708c483d8047008a026404b8ecf1c9e0b241588a1303663de278bc06d1ddb19648f94eeb8396074481783231d9d3ba62468ede9dcf019416c864d24d90afe15f82489dcb41a4828863501293b861408ffe90e30a0c14388708fb31f643d881309dbf18bc8a390f508a93b4632f86371d674924138824d1f82092a753c1a71ef139e6321824c9cef173c8f74e7587ea10dc1ed82ca9ce7190c1254e6f80920922734c4731ccf14dc828487190e24222417c82f08a9395e1c9838d06b62d1272ac735211d39461fe81f2910f1ce483d48718e7240ba41dc04308a9141632685048f9f1ccc84747ab8ef21ea6403836a8f2f196403682db09da44d2387c04108a11a5e35486d88d03192c23e846b1072452c427887f247d19ee1778663221516fe08d85bf2339118e177910e86ef118c76e4165822e067c0b2435580d64a5a139c665224103be077827306ee11c4003925b0cf6395403586970d0239b42a5870f111239dc8ed883b06aa1e5c8b38a8b034e395a3cbcced00e6198c1b9924906ae3edc72881ed021d1c3e077867b1caa1a04736854b000e0ddc139925b0d2e399c0d68a228d03001c1bb827301de496c33d86971caa33b40398471095a39bc325870f1cce222473b854f1cae4b143938e751cf239cc1b991670d022a2c1098b0c8e1f03bc1bb800704e6496c33d86971caa395c0d2870f22ce2882387c4ad248239ba34bce5500d611c4140827d1cde399c325916310fe452c235924122cd19ee0778377000e09cc92d867b0d2e39b42568e6f0f7239dc039872f1cce0dec91e8e688d2f395c23887b91cee15242eb865500e61a04331924906f6399c0df8a228d03459c8e684668cf703bc72b827306ee11c4140827d1cde399c325842f22c6220c3f9830705a21c843978e768a4b0ecc21b45078a963b7a21ac41d08710e0e01e84c7059d0cf62ee881510d50b3e281884d109643ec8a58f9e839b019c7c482dd243105ae18d852481df09cc039837708e2001c277806702d609f444480ef1a723ca432a846b107220ec9118355039a12b432f867f1e3e09c492492af1da20b441ab8fb71e563a9c0eb8f1d06e61b3c79286971e450736277806708e22224794865508d620dc87d8f2107061c9c78f8f2709463c6c310853908aa010475340ef84e605ac4448067000e13bc1bb847101de12b433f81cd107211ac234870f259a152c7e541cd80e609f432f827105a2472c42784350bae141a077c00704e605ac444827d00ce13bc039837708e20cf425181dd01de198c71c924905a20dec0e6846b08d2192c3878fd4839b019c2778837107243ec8e58e6501da3b9c7708003247103be003806709de03bc7ed8f8905ba20e48e582cf1cca3bb2077c06709de1954235883923960b3c96281cd1dd20b740778ee724ba084c2fbc70b15150b3e1bd826d03220b44167433d800e05ac03384ef04e60ddc238833d1f86192c2358839239610d416882dd1c723f1a21ace6501de3b940fc81d106f6064219ec00704e605ac444827d00ce13bc1bb84710bae49746ae8fd51d661ca41b98fd31fae0cf421a80a1078d07360fd854f161905ae00384ef04e601cc115837702d63c640e684ad0502197c78f827124921cdc39884231e4e3ca431986e70f7249c495789ea839b3c64790872f0e6a3ca43cb8f2682d7001c277827300e60ddc23886810bee12b432f84a504e24924168842306ae1ea438287b9258a19ec35786c302d63ea47728fc51cca13143d2884b0a0505ae03384ef0bae05ac7ca8f9d240213143d5416b80ce1cdc0df8eeb03f6152c73281cd02d519ee00384ef05f20f5421b867b1f323b9421781fb15e51ea61bb84710bee12b4252800700ce13bc3d486c30f9e3ea47e58fc50caa1314869846a8f9f1b0c2eb87cf1f463e547ce9213098a46cc41c47cf8e621b247f047a986ee09cc34085f7095a01cc32f924904e2108c003806709de0be41ea84370f523e647e5842f0e1631ea3d4c4710bae1ea47d191cd24251ea60df842f014229c233dc4ef0bae47340338f8908d2152c77445f78d02001c03384ef04e601cc1bb867b0bee3e6c21788711faa19943dc82711dce4a2416881a501de1ea43e7821890e30ddc2518fab000e019c27784710caa11ac7eb8839109e21c43628fcf098a140a438c00709de019c1bb84710caa11ac41c91cb1fa23acc16e80ef0e164a2410988708bef0ddc13980730d0219ec251800708e217da438c1d3151519ee00384ef08e2) (ReplayFast.packedGroup 6 0x40bc0ee87cf0c9619648448fff095a0a2450cc073014d1f3e3898045035a067c81781dd0f9e42242568289020e040405391d520d23a747bc80731e2613bc0fd91091ffd1f3e3898fa30f9e01cc0378fff1d3a479c43a887f0a0a041c83447cf8e2601140d6819f205e07743e780a704fa041c0808fff20d23a7423e852c8f9f06b425484a320d21f3c8284713953e067c817827d1ffe286478980690512422432682831fb2393c01d82b110ca1f4c43a921f1d3a42e44408fa30e252a7e50c8f131c9e2a7c83481051d3a3de405581fb164601cc7ff8e698cb22292591ca9f20d206b40cf902f03ba12a40828e9d14323c4c7278899014e3b3c02480bd1fb12a7e72781ad033e40bc0ee8b23153e029c23884a3095a39a48284a9f9c9e012c02490511fb20b241588a9e96470164039806f1ffe493c74e4a199c9e06b450c833520a22c8c23884a9095a41a4734d0890c960dda591ce4f035a286419a9051007a47540248fd905920ac43178fc90fae1e7c7908a9f89ee131c2748b229433067c8178283051209f47ec90891ffe188c3268fc90fa642e443a888123ce3a74389c10520d2141623e866c833f1c4c0d68505095a0e4c734819f1e36011408091d51d3a4ac47bc91891e2610bc0fd8a9e833f1c4c2828393035a14dc93083351d9e3ffc1c6858d1e26067c1ad8a189e37393c7dd9069035a1414256905109d2131c2398b509cd33eec8348505050e0a0404f8fd91ffe39a474e81011c9e0b247bc82b1085e3e4c82884e91e36131c5ce839f074a2e0c5c88fcb883a42927c9cfbf035939a67e5806505b2448c7bc47139f7641a40d68505095a3f2c7348e9d09de3e4c140809f1ffe164c032921f0a8e1c4a7c9cf790a0a3eec83481ad095a39a474e84ef1f960e4c6e5810f008a47547898f9303f602340ec91091d9e3ffc78e865f23463f648e983231dbf0d4454d4e698202393c0378fbb20d206b428290d3050e3f64158803b03e214dc7348edf20a1434e7278fbb20d206b428284ad24f6434c7ec82c905622c8459284fd1651434e28280490c6e093412583fb03dd3eee7e88505835a422439a908f0a6a414423b90890a0a41a40828fba9fb748c42354fbb9d3a4224849850520d23e8c7e58f79085e1b34336908d11060b747dd4fd588a63c8e879866c8f9f12241bb8e4f24e621fc8a58f2308d6019c3e74505835a1cd4847853520a23f2c24483771c9e011493988830fe63f547ec86410a0a3ffc13c824b1ef20a9c7ebc42f061114160d68735211e14d48288fcb09120ddc72785050f9d3f567e581ad0e6a423c29a9051091249cc44090b9227a3f4e29c8ece9f973f2c32590889f973f447e590689fa31b548494fcb9f9619647ff4fcb835a12b432283931b9601cc93082811e3a414493d91d31fb23b3c1a8832308e62cea732ce651ef13f2601d82b1228d3f0636490929f6f01047d9c323047d3ec62568049050e47527d7c06906b6485a7d1c1ad0c423e1e30f90510a6a423a791c4ef0f9f040474e47cb8c820932243c171024906b63e58487035a3f6483d87cf08ea11ec82890690a2a0baa3e7c1ad1fb21f3c14380490c6e09341fd84871e463a740378101014e3de416583db21ba3e1c8178f9f885e2d227c3c7cf07f606b47c38fd89e47372c0d68fd91e3a3ffc3e78287009218dc12683fb090e0b647919069020e43645974f8f80e207440534f239b9606b47ec8f1d1ffe41ec2778f790bae4a6278ec287009201cc76848718c6e092a3e7c1ad1fb241ec43881ad1fb2012483d824b0c6e19043e79088952f1f3c83d4487835a3f64024907b08e2028c0508a971e3a41a4082810709563a7472790890156121c12586410f9d121e8288e4f007a06b47ec8049054e3c8c1268641211e47c4243882c9e4706b47ec907b07f60b2c1ed8f231f0f0cfc0f74f239ef240bc21b81bf085e286a78eca9720a20284051809108e206b47ec804920f6372c27b84af1da218dc7ff824d04960fec78e902f0a5a3a740808f791c9e13a40df84c7143d3c7654b905108e206b47ec8441067e423c767862b00821154414914b1f2e3a74775c10103dd2a5e25287cba11206b47ec907b0e66423c39c8441205d06b683d81ad0f96041408090691c9e00ec158847b152e1294844862310ca192c770d0b9110219b254bd07b0f96041483481ad020208c41648e4f056211ec7bc85d700de012c2218f1d12ae2eb47898b21013e2a5c0d98ecf1dc616fa3e5ce9d1e4641a40838e4f01560ac401d8231059206b424f87cb1e2601c4025907b00ce3e1c844917d098603043cd87a310ea1f6c8a382390bea3bac90f8ee1014d3e1e432864b09021f4c590914b013e11b42b98a309e473a740d6907b1e46175c7bc4f2380ce13bc791907b1f0e422423d852d1dc22d4a7c3d07b092649723e5ce9d035a41ec03187cb20d23de42eb8f2309de11ec2eb81fb02a64ae2791c471094a1a1c8444f1d82a641ec2b0854b08f62eaa54bd06908f628c23e5c1531d3a06b4118907b020e127c72782c91ef20ac40d381fb017a3b3c3e5809f03ae40bc2178a97252a2c7a3e5c9fd1462082495885cf147215a451b40bd81560ac401d80630446045c05e876f0f3503a603187a50f66486c07441ada0a241ec23a8f7920a241ec0d687cb013e02840218edf0562393c08390691e3a))) (q (ReplayFast.packedGroup 6 0x2fc0cf8e272242022205fc01d1ffe067c7138e9d0f1621d405f887b211102fe3c5914b00aa393c92d801d1ffe3a74591906912263e5a02ad25b00aa422429d908f1e4214dc92d40559d3a067c713803124b600747ff853720f619642418055093a41a4277916080ab496c29b907b033e389c24186351d3a02ac018805508ba130c909878d0f3a02fa247c033091e1152933c04f0495480e901908ea4bf0c8c11c525b9d9e496c844801d1ffe067c71380331d3a497602d91e70fce475c2428084a4b7067c7138033003a3ffc74e805b01da196490f87e723ae0214927c47f24971b2c8344fb98fce11c47dc52438cb2487a920c7d5047d473602991cca47f18bc41d52398b9e0832074c1fb01d147ce91c9050a11b186c846511980f20dec924434580a60d142008248a11b190c7c3c45520a1221e0298641069209322fcd0fb247100760cf8e271d3a016c00e82ed0bf247747ec8277205e221c29a8e549dbb188c7e445f9833e389c828849106e300dc3108339810a44643c64333883a4372176c2e701d9007674e80ed003a0b9e7e09088803b067c713805b003a0bb417391dd1fb10b9e076819f1c4e0b9c027805700a6393c8288ecf092206d4044878d212643ec3668edd20d10b9e076866304e20b440cf8e2722120b9a176c19f1c4e016c07680791e26121432581a901121e2c8a5846b09de41a4366909285cf067c71384850c9602243c791d70fe62214181866d054e186c125401d833e389c076866300b6372c817837104de492417682e7003a004403c91dd1e263f6419c83e506660c7c300824c86e340bc0cf8e2701da016c6e5837b06ea0dc47898f8705ce0f94846802f23e63f64027805700a6393c8288ecf015612443108117010a1e348eb8775110a17e433651f3833e4774713508da05e0ce60cf8e2700b647747ec81ad0672393c12482a721194776325848523b93e1e1bd8f1306e20dd40768663033e389c02d827100360044242864b1f0e3f648eec0350c4648027c3cdcb1f0e0a9c8468e4f035a4772846c64b033e389c24280310156484c8b0878d0f16475c277879d2296221483480c106aa49cc33684c320f6414430d849b08b93e1e124824b067217fc15283e49da300dc04340eda11a03b48448ed11c9e47cc7c38fd92463188c3238ee11f91484e018913180b602127c3d21320f644c48eb88851f0d484e898878b10ea42340cf8e2724263ffc90dc05f1dd9484e89891d7110a47cc84680ed2112191c939866d20a2186c30f873900ae423c817834104ee0932898c19f1c4e01848f9819f1c4e3b44898520980620212901c53520f53e1e8f9908d01da4224323866d24e63e1a900d199010947de01880850f1a42e47e451f3833e389c076848521113b460769089033e389c2428ed08fb31f6411f51ef833e021471351eb833e3c6c71351dd85760f92768d08d01da4224323819f1c4e01848ee9161005e00dc01990511d9e3b448348e670d02187c25b8539211d477627984ed1d3a040c8344fdb880207ca790c73320f53b460769089033e389c01a803700663f648288ecf0c86025424d8a978a762a5a733c64709da3f6a591c635093a0252076c0ed211a067c7138dcb00c23b442388b23090611e4727907b20a200c429b8ecf1e421e343c590b910ea3bb47ff865f00ee46cc7ec82b11f9208e43168323211e399c8174f218a6e3b3c0cf8e271c9e00c478d80809da34234328819f1c4e018476890510c6a3c847ff82db0f2e095c83487e7093a475c04a9131810a00c47274f219da241448468651033e389c03080ed1b9601dc8d98fd91e4200d48989068a367015c3d24f218c6a127404a8e4f033e389c7ec8035010a1e3485c82c905623f2411c8b210c5a09fc847902f064614ec767409580a20252768d08d0ca2067c713806101da00dc8b0808509da1e343c5878f20d243ec43a914b0fe63bb47ff8f211da23f62790c65f0c6e09ec8d98f1306aa3c828d9c65f00ee09ec13882d10cfe40bc7bc842f060d3b4631784549ccf09fc8e94e658c5a3f22489c19f1c4e12542458e6720f51e9613d8ed081db42340cf8e271d3a0b74076902f122621d43d291b31ffe19fc78984f31cc9244e076902f23ba067c713805b211a1e2c3cd808501022c8c72780ab23d63b3c0ce8f130ca213cc33f89131ffd47ae5918e4f08e2067c713916723ba18d402a91cd08ba3f6426182b1018147760cf8e27005e00d40198fd91d9e4736142863723630cfc12640ed833e389c84680ed1c9e46c40178035006e00cc7ec90511d9e18dc29b907b038247343c5808908e2125404a9068a36303b4727819f1c4e423402d91b10f1647368a58b231f1146ce3298878a27b0c9489e40ed833e389c84682dd00b600c405591b10f161e9427980eca363067c7138085010207040da907b1d9e14dc8b3c47920a1458e3178452a27b18b411f51358ca200c4898c4ed22c1448e189838aa24306f47bc4b23833e389c591847900a24142887c7b10fc944260dd8f78a1bf18d42508678a1a70d6c5a04fbb810a3e8e8ba82569f2718dc33c4f21a0f6129c33c4f1b835e3de2772c65f0cf10afe3288061006213b415f846a9647067c713847108fe11e4772471380b61c4a54fc19f1c4e1f3e0d18f788e273e2415fd15d010506b619c82be833f1c4c02281ad033e) (q (ReplayFast.packedGroup 6 0x493e189834ea497168c2724817902e22da921c70502a60e3291dc5c9153d48962d384e4899b12ec2665221861a424a909c25106d1424e1f79092a407104c2e181630e2208041b588090f8547ce31f845ca3df099c8f5c0f705e5466608382caa2df1d9484651678e161d7a890c9b7042a276285ec0d32179442645690eca17b07bc16582c50282428a85ac5c701ce0802851c63d0499424e19787ff11661d3a847c0d321e1423628e85f2a1131c2c3868c4ea0ff38ac272507b80de03fa834c8b720a321142ec44638802118a3e6c2830f9940be3548fff81ae0b2a3c2c70d06d513d63c284f49fb3173485e48d5884e23527e9c56b0bc13f4620d875f1f8342ac0ff4f978b8a12ec4244f878d721d827bcc70b21c53c8645f8f1ba16243b2424c761109213d2789d0e10e9d3b3e39e8e9d8f06230272ad0e1153d393e20f843c9c4f049c8e74dcb8e2a1d7a6e4c5c5153f105454bc70d0ebd244e2d0853c8bdf172c2f748d581f2469242ec3bd087d17be2bf85ee903703e417c47cf8f0622ca3e6c049014d1ece04f81088f232174462476f903622da33dc41d21f913ae74b8f6303f63c2a24cc8b510861342231c0d303e90f3e35c907e875310741d590a2868b014c1244337883608043af82ff82a61c141c542ed84ba0bca157c05f09061964043915d08d908663178fc8833f072c8ce41658c6e0124125405b80b602020afc1b51f6e03b63ea8088802703b47e08012816b01d485a40ad8cb2095a00ec4c708a1004e0cf8e2700c2067c7138013006e00cc8288ecf211214dc54b4013833e389c84484850c9602d47ec80ad003a03b48f7878d0f161e3c43a914b0f661fcc23682af0026054c1aa907b043249e47ff807705de09dc10d902f06ae1cd4847864102be077c7bc8053069210bc12782a705fd057e00e815f03f205947e9415f91aa03fc4ff80a902bd086e03b867a84330b4405a8fd9033e389c844848523de1e2c8a5864b10ea11b4157878f0f9a02b400e80ed1ef2086c7ff807704ee40bc2179093043207e407f80af0d9a044a10dd0890c96067c713848523de1e2c8a5846d002621d415791d7110a1e3c3e6929302c6086a009cf79003a4224325819f1c4e12148f7878b229611b42a38f1310ea004c7ff929306ae49e416882d703f21e3c3e691d7110a0abc10d42d780ea48940cb421b833e389c84484850c96086c33692730c3e41442b592028027007403a80b51fb2067c7139089090a47bc3c588750c96452c23682af0f2220343c787cd0f1a1e7405680ed0cf60bbc13b902f0026008c0bf80fe802702d47ec819f1c4e42242428735211e19041ab801d00ea08a47bc842f07520c840098e4f009e02bc07f8347005a040c0ba84b311c9004e217821903f203fc00980a904ea093a157c547016a3f64056819f1c4e0abc16b8f1305da09dc54f42ed833e02b47ff829325260d5c91e87ce85af02b40cf8e2703520574817929304ee3ffa157c01d00ee01d47ff8f1302ba4a4a0b0c03522da3b7205ac19f1c4e01848ee9088815b0abc0b080ad01da007405f8fff066e067c71380b51fb200d402f80850f1a43ec8ee908909423e1a157c16101da007405f8fff0cb20cdc0cf8e27016a3f6401a805f1b9241ec042878d0f1642e443a914b228e08fc949825706aa0fb4186841105321e64404839906d5058605a8fd90c460bb2056c0b51fb203b41a290890cb602b431691d3211d02b607683452112007405f8fff0cb2067c713805f066e02d47ec80351fa241a4042878b10ea095c16982d7229611b4949878d2172458427586c9044a037c6e4916f047e3f2415782fd061a1e641e78b49101202b421f876f072605841b54345803a02d47ec80ed017e3ffc0cf8e2700be477219bc19f1c4e121484480ed033e493c71340b581da067c71380b5090a11fc925908885cf013c08940b581da02d4173412b8a8e0d5c92840b5833e389c076801d017e3ffc02f8345016a04ac7678053110e0cfc847824d0c3e244a095c0b5068a03b400e80bf1ffe19640cf8e2700be00cc043878d23ae22140958341211e187c336412b833e389c01990fb211a093402b91f2816b0d14076801d017e3ffc32c8463033e389c02f8dcb205e126472a8ecf0066021c3c6878b21f6444c43a914b211a4a4c23683570a8e1cd484783370c42414402b824d064204ac01180b50406065a095c19f1c4e00cc1a3811502550cde076801d017e3ffc32c902f033e389c1a2805f1caa3b3c0199199010d02d600980b5066e093272ac8871ca90d160cf8e27068a2a7e884902e868b067c7138345067e3c6c7674345953e3c4c1a287cfa3d63b3a1a2c46304520074029811b068a09341248603005a461405782ca88c7067c713801d00ea3c4c3e7801d00ea067c71384632112121424c80ed017e3ffc7898e9d067e3b3c08b819f1c4e121402f833f1d9e00cc043878d222648ea74ec19f1c4e00742319089090a004407680bf1ffe017c126861b1227190c910905090f7190c24d8094893303b400e80bf1ffe1964789819f1c4e017c8bb902e88c73f0407640bf80ee118a02ac8110ff60cba00ec0bf033e389c74e805b00aa414401b80850f1621d400e92431ffd02fe0cf8e2722ce015692d80550a6e41ea02ac0551c9e496c24c9089164641a448980be8933067c7138499017f) (ReplayFast.packedGroup 6 0x303617181eb14da04b44eb84d30a3a0d8663585c7021e3b8c06f8c6d02b649c420d836093af084c10a8a6c89a731bc1088a7e83d70b8c0968463181a313c10a84d325aa2eb40f4840d2182309c06a80cd19124bbc97883a307d24b9c1868c5105fa2fcc5ab825d013e07aa269cc4f224208545d692d52136085405d80d519120314066926b13ae325c34883e90ea622d442188ad0b6607a40f68c8f0b8e12ec2cf84d30a3e11242a152f381be03dc100802d02a604928f5c3d507a2097c8f549d793ae101462587550eb204d4369802d011a044407b82fd17e549ae10a926b25e3427464b526b842a426c1fe86f5184d313e9358c4ea5db027c089526b973649ac34892eca5df1904127526ba4d64bb684e8c70a4d731bc5cd926b25da0bee27d8c6a85ef0bec1ed82f6a5db4bb42d788b51086134405d92d4a5db16bc8974e2787fa389a975c5af20d244ba974c6a509c149c62e19270a5cb00b430984c0a5c7051429f4c0d981a05142c681e703e2321c02280d50b4246f48f9853e990f14742f64c0da18242746064c5381aa43c2625c40503e5303660683b518960b8c5a44c4fa5ae31a2625cc0d076a118c7568b59025a10342318c4b170214742c38bab0b921c2c3af88bf216243b42d98145184a2e9a625c12d081a2cec37a851d0b0e2d542e4870b0ebe22fc858875325ae2d42606c2e3025a118c6064c2581aa07c2606c393077e027c28e81110226037c06a92e51d5a161c9718c0d185232549708c52981b10346258c25181a170c0b18361153d312e20686f5190e313c62585c30e16438c3a94c87881a07a4186920325ce321a2c3c5cb0b0e17b2973c6f50ea622b445988110ffe0cb2972cb9b182e31c461f8c6907e21bd42e48a9f21c21d4a971cb8f17022eac970c30d24054b7e3578251083e0bd2137c66504dd4b3e2d890eca56314ac09247ab8b92106c38a87aa85c7395417152af9e1e07ec74d50b7883642da72ac3f72135389e0a181ee96b716cc3a848278e1a0c34413875e95c7097c13383c291871bd484948a785520caa3f6c73d1d3a1d7a3d5c1630f0f1d8c1b0d0ab04010b8e231812d0f0e0fdc0f981270f5628c43b58e4f14f6290c2e380e708361ae414c8ae3117e230c46287fd0fda1f1c1718201231210f450e8393083a0edc9678a6114a62a041b083ed114d2b8e3b58a7b1c9e3e1c52147ab88c604b43c383f703e61eac3b4875515ab147496647ab87ee07cc3b5851d087a17cc2f8841d0b96064438f8b5b02a214e43d5890b8e1a3c523d5cc53189e303438586f521311e1e3c38a7f175a0fdc8138c890b921eac64b83f10d2216cc3a888ad21522a7c628841d086e0ec45ab47ab87ee106c0f487670eaa393c21f843d03e62fcc1c98343083a0a646138c5107da1c340ac830d0f551e1e0f485bd042628c41fb841b204e29e42d7878715021d9c3aa8e4f087e10f40f98a430686107414c8a5314c20fb4485830d104d1e1e34883f107ee1d4445690a9153e298420e8437076228721fcc0df0f8904b60968aef07f20e4c56a43f9825a2bbc3c38a071caa2c0471385bb07f222b48548a9f15c6430e20e90ea87f304b457783f916061e1c72a8b010b6243b48614e55940e4624713c3bd15411e1e0968aef0f0e2b5656a918916012b562318ab307f22c0c1f8812d15de16c49578afb07ee1a4421b841d0b761d4472a8ae28f0f04b4577878725622b8a3c3c12d15de4b7c2318ab307f22c0c1f8870d15aa389c37a830d0f0d4b7e2bc857316022bfc3b585ee95ab2b541db8aa08fd7097417a43f9825a2bbc2318ab307f21fac1f690e515a94b763b3843ea57f190431e8758a55f04b4577902781aa43da3f5c12d0fd622fc8138b0115de1da41fc92af15c61054386843d083e2b143ae86b915f9409e3f588bf025a2bbc1fc909b21ca07cc50383f9204e2b143b38e4ea04f2b541fc84190ece1d5429c890b0af20e94571902725630ec4550490b8b762a5a3f5c12d15de1d9c0968aef07f21d540968aef07f21faa417c0bb21e11fae37787fd025a2bbc21f839303e6049c1a18ad5065e0c3495847538d2216cc3a9459d880a1d5a15cc5b3225d04b695f8b01121606642318ab307d2051484d90c303e210141d180bb01aa2c0c57d85b121da1bd434888ad116622d43ff87eb10860bf42158ac51542027c19682b9046208cc11a812d061a2b8c12e81eb876a0a2a096c811212616740f584d3105e04b2196c3cd05520cb296dc3c9065d4b6625d84d0a57f242c2318ab32136101495f8afb25af035496ac14503e14afe58185b3225e22b485492bea5a7172c2f8490b92162c0c503821716024b4620281f3259f14743b28755259b14e42f9490b940e085c58084631566103c17e8ac515421474966890d12163b8c57f85c1224a035457d8f799ef244ba966c90d121616cc57d80d5224b07c4089810f029e04f40479124914f1bd41974787865e1cf43c388a6a597099c8cf477b8ef6215234ec6a30d3a1862960c5c122cd4afe28e858d1dc617b457f85b525771c2c95cc40f0ebd149620e8524a5632b8c957c41d08794aae37a92208f231e442a852a9876210da952c869253342a494bc5bb153d461620080d303de04d40a0808d013e461485e528998da49f62e190a924e3106c8b3526b897631aa92dc0cf018e00b2928c2430515))))) (q (q (q (ReplayFast.packedGroup 6 0x4d1489b53af80e609b29d6c45909c14eae19f82c8a7530e9c7a350d1881243429d3c82508614e9633b86d8a74710340ff4fff88023ffa9d0c3a708614e7e0b185c303f9169e2d384e081bb03740fb539d85420bb29cdc29b058d4e6635e86bf0c3146169c09184870711cc1c1436f88ee0dba9b4c03f26d14d8e326889489a7275c26952fb87d64bea972c44525c94c7e02f931ea643120c990533389064cca196c3ed06593ba60218ee89ccf11f473345058c9614121bbc48906ed45de02f9176a63318b49b143618a460d82935c0f724d54b3627d92cca53700cc98c4fd18b923f4215fc47f057d487e2ba929a8623019490f4227844e0c429c5c5c92715372e20a8dcaa2c7010c8b140ad80da02b20cfc071033d1d4e1f8875284e7156413941ad809e06b28edc06b23b54e5e21091a48aab13cc32882dd0aa949d631e92749ce7015c7394165850e05928bec4a522f939ae02b8e6aa72b108456a539383e607d40579100a723053c0fb538f8b9222b485690a903fe4e3616e90b6a717106c3af538984ba467a6e5c5c11b954e1e2e490ad215207f41af875ea70b16ec2ee538384be0a3414586c300de0bda9c0c0d31c4d4dfe13086bf21d14df643485dca6f7336c2d6485b90b607f29bcc3db07a20b1a9bbc5c302b607f2445c76711154dd62e6876b0be14dce2ee9371a24e1d7a176c42305d94dbe2cb8595081e1c2c3c8875ea6db05d42128386a6d70834096454d8a9a205293ac04f0586093a8e1c63926510dbe01b86212386192c01b86210ae649d21b6c36f07920db29b4c329026149e602f9278a6cf01c408d81cb03254d962bd85790ae6324a9b1c329047d44ae8958256a6c301d407f535f8c42123444d535d877a0a2a7cac62f00863e5243ec06d10f93e568f883291f294d6e021862f228d4d6613d934ca2ff00848bf53558ca24d5299bc4ed266d057e317815e9f6f18bc7db53578cb221e29aac4f322c14d4e26d82eaa69b013c9a6535189de32329a7c04d02154d3631e82c30495491e32e9246a5930b8427992c9159145ae8b587928fb318b419487d8a69718bc021916da2da451a9a4c5c903fd217e42f8452a68f1f7c9a2d0af08611a1e23e8686a687172491d90ab226d4d0676e933fa61a0c0a89ac47f22694a1616d92851dd93ef67de8130a67b06ac2a582aea1eb010c31790f504314c8e279897aa4bf18ec025849f264543d687a84529dc33b743118ee0801313b426380088103020492f533b864a2c6a99cc65922c10026239803d0a060e0c42680090f3a030243bc05f10ee3bb299bc65122c145068a080c0a66b42ec77652f180a64bc2999c06122be3ad2998c60f0d59477603091dca65f01b444d532d8156073627981cca4c7019c931532b80c211b2994c68322f14c9e1be871ca64b18ec24d932389b61172990c061263f0704043531d8c0e1ab23bfc77f0bf54c6e31a84a11dc902063ea808081db03b411e531980ba067404053158c52192c2409314a62f02ac06053159dc208f2900c0610c3a12143259200a627114c988d16b01094c3e446910308a54c3685c87f0a61720f444b530986f64722983c5bd0b3d4c1632f8270a2230b6c8885303814619dc2595301a2ea021297fc40d08614bf6051828e90c73b8443246a187fe218a34dc69b0d42186297dc5b121a21d4297cc22d04560bca05bc0b7015e16b497bc3d703e94bd6878804d18954bce0c0818700594bc61a492eea5cf0a8417c52d98886111427052cd8b5e4b6237fc69f0d32186237dc6fb0dfe1862944c5bb252e449c2ee4189884a173c0c4820aa2cf10940ba8206981b173c0bb820895ab173c0bb820a91c710940c282068b3f07fc28fc7bf0bb90d862c192e285c740ec23c8e1483d70854465412d86c207ac231812d042228c41f482e313ae134c4718a7914f6171c25d8ad515021a4415c88ad116642a428f87ff024e054452990c50dea4a242cf4ad5825a07ac17189d709a630346258ad5224130361b081eb025a084453d812d06c208440f582e313ae134c2318a3111c629e42e384bb22ce303454081270572147c456512589d2139429b8e2a91c7035428988e511c60bf452191251439303609685c706c207ac231821114620fa425d916715020ae445688b3181a147c3ff815114a6431437a928985620cc2606c4bb181a04b42e381eb08c60d841088a312152459c540859f0a3e05445295167825a0b8c0f589d70eca134a2cfc36103d6118c096821114620fa420682e313ae134c37a8c4f09ee3b8c8b38a7c8a3f42b41f488e511c610340f481f1189607cc06280cd15020f4c1e883d507fa16cc52990c50b3e4b9c28f82fd061a290c50e8a6125e60bb2897c25d05ed30360f58463025a0d841088a3105c6275c26986910eca2a021b0c2e303d604b44eb84d3181a31a428980d506c229b27bcc53709c5303660682e3025a07ac2318b9b13ae134c20d85c9225e448463885b30bde3de4636512f825a0b8c2e4841b03d6118c5cd89d709a614743b28c710b6644bc45690a90ebe1c2c7718c6ca4d7023c0885121880a1d52606cc0d21cb0ff48724c0d85c6118c5cd8c1707da1bbc09681eb13ae134c60680d518d244849358c710ea63b8c94488aca4d74484171812d03d6275c2698c4b0eca4b32890c2e3025a07ac4eb851d09a5313e2d984990ea5) (q (ReplayFast.packedGroup 6 0x539e24284792089539611682c6a9c7054c2b044878a56121aa70c41b260d537e2bc8a78a9bb18cc31b834ca9b7194c93654d9876e1db2a6bc3ff0df61d629b9c5bb26e54cc63009330a9ab1c8c2d647218e42156a18ac33f0629533611494cca9a315d463640d181a200b218ac2eb29a104fe18a813ea9a7181430986ac890f0c54243531d8bfa4c72a68c3410a85533e1ec8124a99b08ac14554cba0aa121470953c1808e4f0405354c989962e9a3dfc7bf03f9147e2de851f03f9531e2d885af1615531627f92eaa98716c42d78c78a9830ff49ded0db277a0f92798c2dd05b23cc2a5fc8450bbd3fde16e82d91fed52f606a81f4a977084c46f54b9a1620ae2a5bc5bd081a52d62ef87bf03fd52ce0189200a9631034a57d34503fd408e48888ff057224827f1cfe305b6408aa56c56b146d52ae17e8a148b3f16f4206859e989f1a441f88c4e87f342a4856829b08460fe2a54c5c302c60802a53c09f0221510e10894428aa3154487650a38596014c85154a5a1c21d42a51c30d291d52868dc834503dd527e3208702a93b021c3ea9146a91318f4127547ba8f630f206cc0d9028207baa35d46b2912307aa4dc029032551ce0e8820a848f08bc014801f031e0e4204ec3bb048e0274145546584da4ebc03c81dea21351cc88440db8282036a74ec16f28c91cfe74e873ea9330ecc21f549782c6463206ec40101b94e4620080d927215256211945ca91310a4a44542387ce0cba06dc0db03e14f9ea11832e879b42a49f383cca9270fac3a8547387de40d685494730b362a7a373d037206a49643739454a9234fb43e188092919523e14c83ed0ef1523638693f0a83b16cc8764fff8d523ffa9f8c30d072e4fc29eec41b283a4b029c4c42304ba106c2e4938927ba0e22a45c3f71ce15226a3583a714b5501e33a940686d70e5c1b554878cd201f414746e98dd21c0aa42c4312907428491d432b824e0caaa21c41b2885435620790d4a9032b5438f431d8e8a0c741f2547fa15a42a41fc4ca38b821714651547d87ce51c2954c41d255151ce1869472a8f70e546335479845208ac146547782ba4632a3ac42107ea10f2a39c70d079951c62079466a8df2074a36d0a92581484e3869212a8d70e8c1d28a74a42710541cc830d03d217249c58fd1104e230406f82971012484c17946f38a9607f22fdc6f30dee17eaa34c42111151e663ff8798a38f01b48e380aca8cf0e8c218546586324e22a0dc3b1087d429e12e8421214d463620a8715231a372a9b6d16702ea506c9b6546386320f92a30c6370499517e8569348a8bb42b485482ff07be0fe2a2dd0e125814f2628693c8a8b3102421843f988360fe2a2bc30d117e23043fe88090f060cbc1b581a10e794e7e209939ea8ab17f438154539e4248ea73cc0571cf151463198702a89f013c3e5544d888e110c29e540d8e1a5032a25c41f111551262e4841b03f951161ff87010eb14d2620d9348a7f34fe4a22544787fa511aa1bd43700920d2aa23c1432856389a9fcd3cd27f151169e68c46a88710c485793ec8aa3165c2a854418542032c953543f881e171421890a1153d50f635780df05ed50ee22c853e86c70d8c456543980f20bda7e0d0b7083617247e05437869650a412552158e8e48528cfc2e5233d0d8e85483630d5e42da1b1c41303d242b4854934906c6037c408829705f106160c2817f00590d8e20a85c927160d8c0fe543585f20bcca19c66324915056a0a9120a8631c048cb542f8f861eec0e249e393c62794016542da1c24ff2a15d42924ce0d2a17fc5c9083642b485482fea8530d2c320834ea84f1c142b25425884a0e22a11c127189550864628762a83f1a943ac541d918a1f1c9bb43cd882242a440283cd1021458e26291628f5b1eb4098541ba8060e2aa0cc5a90a7d505e1d388f2a82b0d0c625485b8b86216aa09cc4b06861d62424c5c510914b2e0bc92caa8230fec164834903ed4f169e28b4c85870b0c0fb53dd8e0a054c9ee540f8ece1a9c2ce53db883617249ed90b6a81b1c2c63153f388364fcaa05c20b00ea0832a04c8ad2152372aa03c6710c31501635c8f7ca807199403b8270a803197438e53ff8b86106c6e5816327b54ff620c92c0a7f701c40c953f9873e29d29fbc80906d94fce14d82f321d2037c35793f326914fd60399248a3230a54146807323214fce85590b6a7e305641b553ef82a60e429f6c5c9226d09be137826d00f215829f5c409073610c20c3c18704114fa61f5874ea7cf166c3af43cd879a1d729f2c5c50ebd4f8e21182f8a7c31c143578762a7bf090c1644f878d520b22099c5c51f0d04be9d388c6800b04cc002812ea7bb4e2c9edd0ab03f90bfe9c582ff03f94f6611793bca7af103c9eb43f9a16e0fe49a453d7915a22e49c3d387274d1bae0b986eaa7ab05b404951bd8b06148c8de53d3861620421e6c3cd05be0da29e8d0b10ea103f62c481e481f703f407d53cf8276053401653cd874e0e7453453cb881a0e9c9a29376a7931164274519787fa465a9e3d0af03fd4f161d38a2481f703ec01653c38c0a180c1ef83d505420d3c1a68053278304dc01646ed841643340c94317862e1bb29dfc96312ca18623dec7bd10454ef618a802c8b4f11642d3853ca7774d341a953b984be03f417b53b7809e21c29dac07724914ece121828ea763) (ReplayFast.packedGroup 6 0x36046d08db31b260b6c92f80952aba10dc6a182cb19b610bc15a8b6e9f5f11c43a2847708fa1c6c02481d307ae0f842fe86610b263ebcac08d6d1b4e364429a8537250a0d3c153824e9f5f041428982eb1ad635f46798d3f1dcf10bc773480d812a0b2a3f2c257050609e41438d831ae201b432c87e5101a0d5c1ae8dc11f5e19846de8eed0fce20f438f854708de13b427995789f5f1d14ab791ff0e4920366c1874507ae16941ee8743101a10dc6a2842f1b861db47d788bb0d9a37042f6870b0afe31127d7cd7107c60f7417a8dbd05b63eba406cd710cb201b41ee83e10712555c3308dbd1b063514217880caaaf1d14ab7871b23ff36542ac8d5788ea36ba406c2db24d91f9614382791ae20a0c6c183dd07c20e1c696886706b61f944068d830e8a0f5c1ee8743086e35142178d5718920c8437a949f1b7d3ebe6c183d707ba10dc6a2842f17a5095e12b82872ab621d41418d8304f235c47d78d2d2aee4a4a7d7c74700d23ebc1ad8eed0c8a094cab68dbc84af556c8a58875050609e41ee83e12ad20e1caab82571a4a47fc69a835d252547fe03680ad22f63bb4168854723fe34c212bc64d0e8e01a47d791e504ae3bb46c38d8d05a255c2aabc27907c20f741419569070e556c8a587451a46192c03591db08da11ac6bc85470e4a1984aab55698c96556c43a95832ad2485cabbc3572aed561638a917aaaef556c8a583d722f6151c9b381f2aad3560c13c955b229611b423585472aae55dcab45557aaae35d467784ed020a35b2ab4c279050655a2ac1c06d04f20a0c02482292b0e019c677958307ae0f7421b9585085e028c09689b701e20612ac3c06719de560c1eb83dd086e56142179587013e028c536558780e206640df81b11ade34249b391070b0226dc07892f2ab0b01b469d558380da35a2ac0c06d1ad955fe37786890e9555f69b58d3aaae71cbc3968d80aab721fc1418279050e0f741f0955b1b0635c403695730e0a481c437835d01160e246d78d2d0fce074c41e917b0a8e4d9c6898d8307ae0f7421b8d452af710bc0d88a5eaae70a1c13c828310fe556c6b8865900da3704ab982570fce20f48bd85472af655de3309576aaf735c46de887d0f2e55e667c81051b4555de3a2871aaaeb17f438d5573850e370413c8d710e8e0b4416d8dbd2ae31984360556f8e8e1d1411484430c861862ab6c2d10d8155ae3978d9caac7225439a8dc6aab70124114955b2ac6192c44a92731b2e1b146cf55638e8e1d1411484430c8618643309562aad335a43978d78aac7558cab3c7390e5a3632ab1d5631b02363429a95658e4e3622ab1c7352ac355846dbc72f1b6d558629a872f1bad556e325955b1b0e225439a8dc51b9e55846cc85350e7236caab0c6210a0a369c3698dd4aab7192c8e2866d0c36187430f85111ad6365c3cb8d9f0da63642288c7470e8a0f741f084430c32199caad806d0f2e3bb43f3883d22f6151c38f83872abe1ce4aae84a30a6a074c22e8da90a22164aaafcd8524be35faaaecdb124be3682aadcd691aee1ce429a8d6eaab3555c677932f19f9555e8a5887523ce3e246ba55559b2a11e4660485f8c42187c6cd4509898a189c42f8508a177196418890bb26b5554e1599146aaa311dc2408e3eaa9f019416c912a9c770acc71d554d85664d6c986d30d061144ae326912aa69f011c9a754218b9210643ef86b90f8e5082a92c40f0b625492aa5c20b025955261ce9458aa8f1734210820a8dd353b429380290056150c092864122661ba2aa2c0370c4e1152120c03f0c5a09026abc1a51aad5276159949ca89f0d04a2751d9806e192c8ec9272a42301c40239210aa870c4498b879f0fc555061ab9292aa7f0acc58d4e23aa7e388c23c904aaa7f11d42418e10a2cb01b416d8eed22ca0c02a97d52f209611cc82e552f88f654baa9ec0d509d1115e22b888caa770d5c43a9292aa7300d4042553780be02128bdc65922f554d6143934ca61f132c01e930f246d4c2e9858554aa6711d4809553188ea4022a97c475208554b622f8c7e9bd3381c0d38de8a97f52fc95c4457a206115a9b8c5bb26e154ae2bc85e0aa530564209851ea16715fc8595527861a51daa92c3eb270a4dcc4358873216220949f495238e5610c2a90c8a327d1547e218912d0bc154762f0912d28e11aae35586fd0eb1519e1f39466aa3716dc2b585dcaa3301dc982551788360802a8ac41926e5429e1d890a686df01841b7468780ce1a1a990c035264152a620994a89d3b0ed474e4ca38b76328a9eac13927a904ce20c8132a63300fc98c5513806a001a19bc5c9066d209e20a8826a17b100485e42cf88e60b3a72bc1531cad16fe03a85be915701b44555511867e39429ecc3fd279e4f641a9550f882a2f4a9c7c40b271d44a62dd91290bb954361098908a95b15e4a56550b8af227f274cc34d0a760d2a73ecff71cfa0b6c74c550987e21d3aa83c217119152ee10a94baa7af4f5c15c55059b962b829e8c3eb27a1540e38d838c890f04dc24355018a6a0d3aa7fd4cd0cf153f6028845ca9f71ee42ad42c387f60cfc16154f9a9ce53de70684771c3d52fea5f88c4a6e34dc42ef54f58b764ae2a79c3d907a20d32a72c22929c953c62c784b6a9df103c12c54ed8a4e04faa75c4470c2a182c38e855aa9b70b6ca6d54e9888e1854305871d0ac9))) (q (ReplayFast.packedGroup 6 0x479293cc8790c9a11dc939434786ba49a443c834710ea21fc242959d06ba21e41a387e723ae21d443f848524d220f48bd854700be48249b192790e66338cad0959aa4f321e42d585a50b52568c93c8db124ea4deaad1d56f10f20d7414283ad2b421c7c30f87270cce141400986c71b5549e68f292790a0a187c671959ba4ea371a93ccda524ea3362902c621092248721a3c879090a0d1a8f2ce6b232b015c1f183d724090d1e1ae87450e86465443c83472b3a22148eb959b00be0d7443c8347110a475c43f914b1dda479c326921706ae49e41688cf32b464794693807522f6151c91e808500663432ad1cd990e8e55c46ce559d90be1934336559991024a4687d921ca4d31d143a19194868f017c43c864d06ba3bb4acc834706820cfc6e78d170c3e00cc75ac66d24d254da1a3c05f1dda479c67e864d242e0d5c75a8dd3241a48240448ce124ea37149b1887f229645ec0ae8d3100ea0d1a906c78b229648348bd4eb580be3bb43a287430e4e3ad21a3c05f24ea02bc6e2834726c6046c4428d1723ae4a42accc87923ce55bc326805f242e0d743a287430cc24c0490495992b3a4d8c39395a12b4649d4a4f8ce2ab471d143a1949f1b8d568632187470e860d041218dc719c6137c356559d90f20d74326805f242e479cab786612602566443f914b2b09566602f920906ae33fc6728085011200cc0cc8d1b067e49d4009936310fe452c8bd854702ba34d488bc075222d4c0632687450e861e2c8eb914b110a45ec33687110c3e375c8cac341293d45460818ce09d6b527c6e7487986ba0a140068229198235c4980959922a2568422180572ade19143308dc110de34b475a87e710f233e48ca959c9d6b017c8eb883d24123ad466e887b1b5d56861ae8285001a33046ca803722a24c046b8959d0fce475ca9b559d80be56746e08657242e5614acfc83f0f2a54daacec7470e8a198445d86c106ae0b441295151ab324c041ae8285001a33046b8805f1b7a3bb43f391d722a23654acdc0372a6d45466b8805f1b7a3bb43f391d724123374027883d0ca608a4221887b1b5e3564279835519f234b48ca9150ab334c041ae8285001a33046b8805f2b3236f477687e7250a475c1538085006e00cc6ca8d13067e39aaaccc35d050a368c9808d712b160a14006959b2ade04acacc8dc0ab370a140068cc11b4608a430586611b8221bc696959900ae22ac8cac075006200cc66e91951a2556666608da31b2a00dc455558b9ae214b467c530186ba0a14006955508e20d74142800d19820f5c321848308fe36bc6d18537012a07da902c87b264a0b2a8a8cd7100be36f49808eec913b021c0dd8d4486bb0d74006829286bb19c41ae480d8e16376a3f2d15114c20e74536435d845218dc1ae958b101a00343a387452ade18641ee83e10fca00dc23c9205071222741f083dd071219dcac4c70d134122766bc86590cee26841cf889d1bb60b6c3648dd2a40b1f9423c87450e361c742a3855902fa0d5c8c18d6f038219dc4725183a4a645ea3f2c7451ad619648c18d9d0e361c742a3855906ae1f9494992052655460e6b5865923061f9c41e80610e16367c236847f0daa36421aed5892b1620340068229198218dc338956f1976112465b87470e8a18641ae8cc902561f94acbc5590e3504ae32c806d0e8a1c6c095871c86bb32dc1ee83e10e0a0d741c495970cee2682acbc473197a1b5466555958e721cd46da5593806200cc66655918cc23312ac7c72f1991563639395730a6a3622ac5d58b1afa55bcac486711b05562e0068293001a32e423c82290c6e19c46b4874707c61d141ee86192b160bd46c382db0cee25daac5c6c91b1d562600686690525561e2658452aabf1cac3988dbf23ff14d46d74ed189223b4268ccdaf090a32fa406c00d052619c44064cdb8e162f6a4d4cd9f08f2332a406c22907c20f741c3800d052618dc12b87470e8a55bc30c82930b4a16a42b283e107ba0e1c33b880d19b626a466484791b3926a64d4835d06ca349266dccb708f235aa4d4c70b135120362d285a90aca0f841ee83871342275438a8d8d1af20d6c69a47e58fca32fc23c8d928fcb11d42418cba84af1d14a00400d84f20a0c12b87e519b647fc00683e107ba0e1c2d285a90aba1c7a006c04907ae0f84ac386430a6a14dc1a7824f2b0e14dc29a864b07c20f741c3847107c60f5c23e871f0a8e0034aaf8d7f0d122032006c7351aee34640068d32ab0f192c1f083dd070e11dc6938d6b1afa1cd438f8d9b0a8e0034abcc5391a1947fe3f28257050647fcac384772af1561e29a9565aaca363439a8dd6aacb1cbcab255839a86124c6a0557b8a6e07caabccd9d0e5e35f2ab4cd8f0e5e376aaadd5671b6d3ebe2178d3e99b71f9412b828304f216942d48faf2ad2190cab7955b19b6156aabbc4811a85556e7d795690ab214dcaad556980e20f741f095572ada074c2ac95690712441c23b83d707ba10dc1f083891b3a35ac6be8d0d1a7e0d74abd4faf87ba0f847d7838926ce47fc0e981912ab655a4ab6c47d08ee3642ab4c5a507ba0414106555b88e201241f183d707c2190c22e8535069e093c06b82cb0d12497c23e8dab0e5e557a8ffc4811b6f36dc6c04faf9f5e555c8ff956eaaaf11dc2408d92a3ff17f466dc66107c60f7417a847107ae11dc240847d1ade) (q (ReplayFast.packedGroup 6 0x76c88c95a11ae220a4a9d83c2a2b355cc693958f22b2566a9b1c0050cd94566ad18d2722b20034aca92690b524d8c8d88542a6c71884002800d0bfa18f488c8727198e371c6bb921d21e64d8aad1cd2722b20034aca92690caa16a46df8cc10c561b8cad088290a8646c42fe863d223236ec6b882250ee219f46de86cd28c9568631580052439456600285a507ba552c6a285a507ba0014aa5926922b1563e693958f1b5d55ce69395a12ae636baad0d5a11a4e4a3c6e155a1ab3a1954002800d24e621fc442914b23ae476c3978d252b2a32e494ec06125395676693959baac236528a4c389229150a62209428ab2b012425491d4a363014c8d8558f8e4e56069e08db4aaf312a40ec80a6a8cb370ca1bc7271bb150a63938db49a4f349c25385a90a7a4f0600688872831349e1eb8d272333040c0fa4d278b4a1b2c1ee800526d60f8c17c8d4919d60b742798bee90f70b6c597411587c60f5c8cc400588e204540028d2705d621ec8f2d1e508fe11e46c851e5997a11cc65d4d27801a0f8c1eb8d27205e39ca7fbc47f1a1e35b46d38d41006606bc43b4d27822a00143d0887b8daa26a23d0c00d0b56138c9a684e08187030c65e847b197d030e23f84831b410016693811508e20034aaa8cc11ce639e4175848308fe0a9c19084c31a32368c43d853719ba344cac98d45035e030c00287b10f41349e08a93c11a47121423b8cba86bf11f42428cbc822b003408a8e790092518418a810704910c56ab691e4822b045467893c12ada01c4039806f004211c400687470e8a16a411491e502ca18dc15386191a460c542fe956d07ba0f8c17985a5041e11c41f085a9070e3fdc2398d951a4e214432d856506bd4f0623892c9801a39cc1758d2387c60f5c8174cff801a46547394cf1820e4bda674c3dd07c20e442d2820f06be348c6988ce905b213cc598435f86be33bc67893c119fd0d7e9648d691af235d42a7835f05ba2f6a964d2c91b0e374c9e0c54f1cad04560248471001a029c08a860326f7092c9c0824ca3cb36542398da2822b11c40068049014e0f8c2d583d707c2045467b937b2b1e479473c537b801a11c42d583e3022a33dcabc927b238f0f5c0f94ff79b4635b4ac0865b250a369a67bc107020a02e208ac00d009211c4053874707c616ac3a283d70b4a0f741f085a9045200b408a956b2b1e041c0828249278204940e8816f286e50a4a1a82cb0c32519492f95572b2a36bc9bd8d9319ee35bc32d8ff7007a02ac11291c6ab2b11d466b8cf31ad6343401c80ab044a0b648e3558f88e200341f183d72af239ccac6d02f05d555e6abc847508e63682abccd9108f6364a124c00d07c60f5c124824d0c7a0b2aab5d1d524f604928f2c53523c9558639787271afa49a46cd555f9ba61c9c6e75501997e14d4a6cc727198d52ce6d08db3020a33dc6b793b380ca4a128f2d27b03ba0d3a6c4d54b1a890d1eaca8d890e663602139cd7d1b2a1cd46cd400d84e600349d98cbb23ca0d1c13d8cc10c9609dc65c87450e861cd4663949f06924a8c6574cad8cc61d1c27786c105de32b29d9c34704f600341398cc104ee32e4ab786652b1d47961a3827b001a09cc660827707ae0f8423b847d090232ec65e91e5197d0dc629b950084e70d1c13b827b001a0f5c1f0827306e2120c23f95551b5e368c8f2c5350a6e0d3c8f2528f87ae0f74905c5eb23b310dc391515d8e8e198c36082ef19f213bc6d186cd1b850dc61a3827b04e61d1c3a283710c8a19543288dc11b7a1c7412e86c08aaf45742344371868e09ec13b82731b0601841b886410c8636fc6ca872b0e6e00dc6e08daf10f2151c2ac932b241634b21b8c34704f609dc1398d8300c21d142d285a906e2365401b85571b7e1cac6e088790a8e4cac41f8795010e22a42ac81a91a59155e01b834704f609dc6c187470e8a1d0ca4f82430692344c0da80870f1a43ecaa284511b76130c3564371868e09ec13b8d832ade1994aaf8dc084e70d1c139956f0cca0dc439a87392ac10dc61a382732ade199413b958d1b1909ce242864b00c20d1c13b82731afa4a3c939427386e20d1c2ab836f04e636d48ec81a91a661cbc6eb92278ab221e28ecc48500c24762139c061068e489c1a482731da21e34681d0fb240909ce1b781b50352344468182730e5e346a913c7450e86527a2abc3711b36155c0e081b52af2364a2abc4850c96489c9958547068e12142ab8d272ad649e63a28665070a1c922abc5470e8a476c2ab8d9c86e30d1c13b83710e6a35f21b8c48500c20dc243cc7450aad0d763259272868f003443c8347196e0d746b584910c9649cc44090fb068e21e40068cb706ba48146b551d18e4e35da1aed56f00ae00341a38cb706ba21e41428061093635bc8e884b71ada1a042768d750cc21cb46bc51d1868e0d7443c800d196e126c6b791d10066342429d87331aed47461a3835d10f2003465b849b1ade55bc14287450e8648046b984db0e664c746bb93b3293d126e32191d11ada126c04a935319a652cc6b951d1a4d235dc30f848500c2141444291d7010a00cc29b8d08996311dc9194347a4f221fc43a800d06ba0d1c43c9269198e1c9c66494d906ae0dfc8e88cb0a9b31d1445d8f17198949e6006835d068e21e4326874324f232ec9348cc70c3e1ccc3368cbf199611f465e85eb29b2) (ReplayFast.packedGroup 6 0x367268bd14b10ea56149494773822a115425786890e8a1b642c091e088ab0ce408a8005001a08a431b84551b221d1c3a289350c32196c6cc84ed16a511566c887470e8a19bc6cf86190d923664228c4ed12750ce608a87a1000a00343a3874504521dcc228863722fe114431b87730c4e0ce40208127022a00140068d35283211549348829106635fc8a587951a2e32f402484ad23aa214469491db1b55345e0308d169a6b049c65744518672049c2d484511a4f19042a14ccda28643cc1ae44518672001422887730c4e1a2419c8041022a1e84002800d0e8e0f8c3a283d71b4613145a8893908a612cc41680491006092c15392571b7a45e416581012b151dce19c8115000a1dcc6d28d2708a2368a3b9c339024e506419c8127022a1e84002800d0b52150c22887730b0215fc5aecb5116ae13ec5a94773800a00343b98b5d0e162d542c58b6509f62d825aec70b16b922763858b608ee71904002800d0e8e1d0c3b9934d0d5a0a9c44e8dc119ca1b0c0048dd2913b1d1496388790e3635c433087971b791dce6dd92c70025114632592a2867304543d08005001a16a444e88870a7a3c8c19c803d098e2d4449c84510b0220a45ae88750e1633343b9864b06ed33363a38745045218dc8ae47739b8221e438f95411ae10ce6791800d113a221c2d4853d022a1e84002874506721dcc6668689098a2d44227858121f62d74440870b06ba37048f086d8999b003444383390ee600143a38ccd23620cfc2fe863d068a36ec15385051102220c87d87f308aa00047338dc524fe1b02666c00d110e343c19c8d35269a333269acd850e6a36ea687c00d1b8e4d3467147738c4218ac6df4339801a221c02994610296465c3b98d0f06724d343158dc68ee7473431b8005001a16941ee83e10b5212b47d8927b143a21442b2806f07162d541078b410ee61c5469a4339800a0034687934d1986018401b8338a32f18dc002800d0e8e1d14114917f898a2d4449c915d8cde1862791c00d113a221c029811507c23c8c6d191cd232e5182791c00d113a221c08a85a90a7a1e84325800d110e36a431580050cda220487d921d197a3c8c19f846306893c8e791800d110e00142d283dd22ba368c2568fb12a9635028aecd7f1b4a0f5c1ee87430c96558c44187f3086e35048acc42f169e2d2c3488308a22f00f4ac34f23801a221c6d4863d236235fc69387351b45349e3678dac9a371e5c6e24d0f800a32ac66f80370d864cdc6704ccd99aa338c39a8cdc913b04546878ccd0f42001400685a90a86506468d889d1a25333600684c5098e34549a68ccc9a372d442c08b5d258e1c2c68d489d8c9622741bb8ccc913b1884002800d269a345444ac4c52456225208ac1150ace4f0408a85670b5214f2180c10703e9073e039837b020a50d49d74115822a0c040e7889d0e6a360244ec1cf0602045444e8115251d34261eb83dd23b1227639a8d8e839f45646938dc11b5e365408a80050e8a16941ee83e1039e17f438d871d0a8e15646968387113a33042548d88913b01ac6c18005006e06a4043878b229611b4234865122ba36f20e7d1591a4e370408a8d831b5e36541808005001a1d1c3a282291a12014c0e78665244e21e430c917f1a5a55e466081a9126a162446741cf9b06001400683dd07c235c40e78cc1095256546968867870e434a0e7c06d006e04ac3308dbd10fa33e40e7878b1139073e43a914b10ce4a4c8bd8d2d06ae151c0e791169a131bbc657c5a90a850c066578d27022a36bc6df87430e8a45646e08d091b76527c00688871b2a001468980410c4e115441687f31052452c1eb83e11b8617ac39186cd085236f49878f8919ba33e4a1582a706020b4416d94031ae134263698dc2995f32bc310861d1b2e1b4c6cf4caf800a00342d283dd1a12220443f888521f6475cac08caf1b36487466384a92b2a552c6a54caf822a4564002800d045219044438caf1b3a35f46868d11095232ec6c9c0610066345e0da80869a23452c43a87470e8a24d430c86650cc235ac6cc8d590d7202b2657c00d110e001422a9205008200f4657810719993426325936284b7552c6a74115a2b2349c0029269022a36fc6eb864b10be20ac6588d7700da192c3a2914b08da151c38d8661265e373a08acd1122b2349c08a8dc11b3a096c66480371bb61b4c1bed2010025096e002800d0b4a0f7425495952a96353208acd111a4e00140068cb1022a35c412d8d13236217f4095425b84b6365208accb124d2001442f837d1ad604546849233105235ec36986cd1ae635d498795590206334a08ac37d196235ac00691b1067e0d1431e81151ae632dc01b920099631d14332932686fb49a442f8005001a0df43668d93265e04ac6cc85fd196246c468b4d938c963c8a1bed2690b52364c2a1425ba46620a443a914b06fa191433286611ae236f4036917b1ab2151c12d871e86fb1d1438d871d0a8e0df48bd8d709b27001400691b1067e076c2fe83c306fa04ac6bd4d119a4e36bc3258d1084b70d5c35c825a9a23364c6d780052546344400685a9110e14f28accd272ae645649488daf285212d2948d1592ae6349c93484a9252253646605291aae6567432a8d27000a00348e391b10c364a44acc9362a52300348d8861b000a563c69691db252220daac7d2691b7e00348d885fd067e)))) (q (q (ReplayFast.packedGroup 6 0x415401f811708ea152c0b3903b0f6a1edc86491130eea488c82f93690152155483190610a6244ea320c6e903c50d463149552801f17fc0a280a102020114083800f23aa074426e847b08fa11cc8228ec92042432401f842f20e203ae31482b3261a554a007c5ff04460514050819900e6040402292c508fa19040ee83d90152031c239800f01d601ac3bb81fb1e7a0d44757477784463a1c7298351864600fc08b8fbc81d708c47528ef51dfe0c8c29a90c906a254fc787400f846203ac0078ef51dfe0c8c29a8ede81d708c47608ebf0a6a0d4476683251535003e0358223007e045c3bb8775001e472c3da87b102ce04c422f832301d63a1a320c47d0bfe05140cc8101020e078c44484dd09d611ec74b8ec91e1641d403384ef022e153c32a816723be11ba1ecc073045600b4293956b22760f641ef831905f209b22ffc5ff08fa17fc0a280a1008a041c003864123aa0744374c7b920c919060508cfd00e608ac022810716a219042a281dd08ee402439a90408bff0514050819900e608ac0808045020e17fc7ac80071d8e3a4c67e903b00821ba40e981dd16a23c1480b85fd0c82045c9fa827120c60d5c168832701d21eb2374d03b08ea41522ffc0a10202041c45585ff19fa011405091d500e64d340028145020e15143208eb30cc61b622ffc14500e608ac0228b510c8619042a281dd00e601141158b510bfa09c432181450bfe1ba25a8c24b049a53b492d46e980e608ac08086e90536496c17c8527299d1ba60398045049646e42fe93c327c64fd22ffc045000a01cc3318eb30bfe18049fa8271084605140f1858304561ba492d91b90e36448a455c0ef0b06454a275c78f08f611f4275478f8cde07ec74984811d2119be78284811e05199e2ba92ea89bb0b0c1b8c47b09023d62161ce5b1eae3d8c161847d23f609ca161cf63057f188c282400d8cb211fc8bb4005800a0afc1618da1022a55bc0068e7909ba35fc1a08da90e661ca41b844dd8e621ce41b8cdab0cba368a1a7cd8f0e72370a161c00d022a39cc161851b05d50b0e1f183d709ba136c1654005800a003408a8e7907ae0f841b84005857e0454ab7800d1cf20d0400286650586455c67f811485870454ab780050cbe0afc0068e73232a368a002c2bf022a003473983e307ae46540028da309425632002c005057e003408a8e73232a36ac73c83410e4e36a2002c00d022a39e41a081152ade198432e82bf001a39cc00291951b5235b46d18da70c3e4cba15fc115001a39e4739805707ae0f8427b82bf0586128c29a853705d60d3c0ee80a700de035c087451189da3712161c1152ade19bc33286610cce0b0c15f8d0d0c86015c00282290a211a5e6d887391b0914462888d690f2e361a288c6690e721cd42888db28cdf0b0c3339567058636dc333c2bf022a190c00685a916a1126e6e985491b650b0e15f8d0d022a003473c8e73093612946dd82c3057e045424d84a5094636bcab780051b06199c6b886650e623702333d2070f2e37043308dbc89374b2408a42bf89ee0454ab7864308861d1c3a2849b0cbe45e415f84b7001a045473984f70d2e0baa15fc667022a55bc24d86650e8e110c3a2864322f2197c15f878f0cde374c3978d868cdf1e3c08a85350cdd1e3e686800d1b7636f49a6913519b90afe00681150c8646c473c83410cce1d1c2218745093645e4ab7865f0f1e34340068dbb1b7a344c6a2934d035e0afc66e478f8cce0454ab7849b0cca1d1c22187450c8645e4aaf866f80c2343489a8e670c3e343a333c4f71a1a0034661934d0225126e00281152ade126c3338d0d001a19bc32d86611b7635c46e0934d19aa22aa337c78f1a1a0454ab7800d000a1e5c6e28dbd269a19746888dd3006222aa333c3e307ba32dc660865b05ea331427682db0cde2fba24dc0050936199c65b87971989199e33481152ade199c686800d000a01843c78d15010a00c4688934d1a3534563c5953b241934463cb8ce08f1f34340068d731aea4d3489a8cd2893719a468681152ade00343308d110f1e35cc6bc934d19aa4ccc6b7849b0e5e35a23c7c1152ade19846868d15000a1e3ca9b4d158cd20454321800d006633549a680131a2a1cbc8d88d848f1f0454ab78661001a39cc15380050f161e3c43a914b0fe64a4c8bd8309073a1c449808d8c99ab0454321800d0062564c8d88cd49a230454ab78661001a39e4664872f19720d04a6c4d0d801a0454739868907c60f5c1658115001a034c7394b5188822d4267ecd0d1ce5339627784ed19f9335666e8ce50e5e3352686c0d705d52d468d88540926b15e410b95249107193475a434585b60d1242fc4c516a11e8693d85428ee707740534455820a4dac6a4434580be3eea19cc1052af9092633186c0822b04543d08005001a1d1c19c8d910ee6343444384551b2a192c42f824919ae4d346cb866d10fe220c8a587f3126a46c419f85fd068a0a9c18182d11a2213b43608d989a2335649418d6b00b209c249acd3f07ae0f743a18d7d086e4562139c06709de4a0a124c0bb08aa003419c87731a1a221c0298249067e09ca3b9c339001a0f5c09387731b2e4d340fb4773824e045419c8005001a1d1c3a282290d1211546ca864b0c3a19b443f8773126a1b646938d1122f2367468b8d6a9a4f16a4693477388aa0ce46ca87732ac2) (q (ReplayFast.packedGroup 6 0x11d4221952f08e2182c30186790886086423d86cf207a1b2481f8b5d02ce0a1c1408e491fca0acc8b24167843211ec72e81670896110c2388b5d1cb654c42178db682cf08642408e5d1b42110c0b386d5085e3d320b3cb5d020e041410c84811cba36842218167013e092c711827d1b2a3d347468e411fd217a40558659114a084410a88f282cf368410c816704971b543f94167803200845ae8471014e066408381050432120472e86030886388c7c788991e9a3a347208eff1d82019c055854b03f6045c05e803902ce3eac3da824b0f3a09d272dc60b0c06396a72ec4750431396e14486789c472d741448e5c9b43388c10c8e5b1b4239762388b5d00422264305844323a61512711c21916ba388c1448e5b8886396a711c2191b4336842178e229cb711d4240904e9c47086422184751ea9368622195329a6b110c223853e8fe7110c23a84812019112e221848108f640ea10ccb5d088608642258e2305021fcc7f3952f2072388c36486cf1a6a411c448c4ed0cfa36823f9c47308961fcc82b84431c461b3ca9747f388962d7410c84431c4611cc1448891050e392415987e30fae1fcc7eb8f569123402c23990148897224410c8b5d08960a1c7e68e5b00da22442258e5d0886412c83e87e30fa621d477686cb2105396e4488b5d0432112c1408ffa91231b5422547e385664d6a225ce5d04322d742218e870fc6411474b90710c4e39cc36690730ca219f427982dd0aaa368472d88911fea112c85c82792aa63f0a739d0770fc73a1c72e844308ee3a2c8238e73088611dc10c8b5d1d0e3a2c72e90470fc63ea43eb823d020e55423f1c64b04f23f9c18887e31ce7488c2aa8e7320913a1e0828b5c9ce71b348254e5ba0e219f46d086bb1fea224413c85631cb6495a6d0c6511b41397672e86d10da641da72ec47708861b4c825491991de270c10889188433006410c80210c062d74238937b014d0866238860b0c0619e410c4e4988864434003421996ba110c7118107020a086423b95511f523a2c01d80ab05623e1476e4219888641147e18e491d2e010c05582b11f0a086272dcfc3056641c2718c2b11c95388e711903908ee4152711c47d08e6411269ad05908e641225aec4431a6a2d7469f86d51c4534fe24194e69a6b2d7469a86d51a7e110c693c4750902383a5aecd2716b934fe22194f69a6b110c711434986920b225aec44316ba38342398e1296bb11fc221847920711426213820c822b147428485f31ec204541618445088e16b42e6858b13a2243427786f389da3f02284c1150a3a0b0c2228443088e1dac28486f30b5a172c4ea8d110e163d4c69a8f5e8a13147408a85091a1e110c25884af16a3118c0b245099a1e1dac16185d308862d4437984af0d9e1b247ae8f511eea3c9402185088de7343c1618445088e26dc8c3840f0b5a24342da85cb216e275468888c50e161f1c3798f6896a31114221844716ba2d4427685ad0b9634444f5870b1ea52d761618445088e34d45ae8f57000e34fc4e8918709e616b448685cb1fa215244ea4d3f8c5e110c25884af0d9e3d6c98782b31c6234fc27981011cb134fe069895e9a6b111422184ed13a234d434484c509c2277a69ac4450886111c2d685e70b9612bc68889eb0d9e33363858012822b147416184430b4a045469f8d4f1a7235046668d4909da46dc4e84ccd80861b243628d45199a351a161ce5b058611dc2398db71a890b0e69a8e5b088a111c2f4917308e636dc16145e9888a111c2f485ac9a6b396c69a847516ba3daa72dcb51088634fc7aa847b1a1e3d2a729c2b1217536de6db847108f2396c7b08dff0c06182c33c86d1050e0a043658f7b1e563cd47bf86271ca5396e6db847908e2182c30186790d921b543678f5d1be63d6c14382810c4e001c7978e53808601b499a95529b6f110c7aa86d51e91368603682db249a3bb26c2c44308e611f47a64d35888611cc7aa4d278906110c23a847b1c15346e854813296bb2d746a08d0f1ec1345e05084b09a2b110c9814b519a2a2d4422185e91a7e432a68ac4431e91344630586150e35343e2f390ca9a1b103c2184cff89f615e405088e699ab239c27d88ea96bb17ac2f28d4f21952d462218f5486eb18a4a4e430586ea0c12455c07311311eb602e87ac8f7321d48a5922f242d1ede030803522d91ec6311866c8f5b00d40d480868f1f0c84381477787ee393a374c3f7272519be7ec94808c83131c87a45ff8c4e445a275c2b525090f6631682b1267e3f2211dc62d064a10bc986823a86e313ac161c3711ec611f47ab40b18a96152476d400f814201cc0808107028a003c1ec80b103a24b1409685ff05863c7c67e84410a8917fe083800f07b202c444481d1014201cc08092c5025a44fc2b080730bfe01cc962812d1db64ad473045ffa58a04b42a4872d26a23972058c3d9001e051405080730202011408381e30f7202c409685ff1eae3d7c3988f38816308ac3759167016209b421394348bff02841ec814503c6003c039822b008a041c0968aa10bfe0324016816f02e22d049ff8b548bff2d74298c5ed0b421376959853e87b305140508101008a0f62007c1450142040402281070bfe003c26e83d983a603141ec44dd833201cc02286411112074496284dd0f1e158433785310902416c2a78aa48a6301ac1118ec71d26) (ReplayFast.packedGroup 6 0x3ef47e0cfc113be13fc4e84fc189f613f44e64fbd8b7605dc76686af19fe3eac85b841b118a44a43e385af03fe13bc4ef4fab922a13ec4884cff8886159c25888fb19fe15e44754fa98ace23ec48e4e8d8ace12ba4e1c539069515362218e8d0d92410c23c8e1c82ef43940bb43cb8d5e21a443590a90ec21d6c1e5840f1376270c4df84bb0a9910d61f9843482ef1abc76684f702ee1b347de86c71f82096420390fc82ef3ef476686cd0d8e3f0427b86af1f563ea47e185bb04b2177c20d8869121242a4430817713853f0e3578ecd09ee1b343638fbd29de3f062ce899a9f573ef436386cd09ee3b342bc85e110d642c47e0859d1f553f064dd898b0b5e43b42ce89ca9f7b1b1c36684f71d9a1abc7de8fc11f5216747e14fa99f5223827e1c2170af226ec4e585bb08c64bac4aa4fc187ee1b34308860b1c9e1b027dec6c70d9a167430186150e063eee2218447028a150a7d5c21709ee3b34357899b29dd3ea647385af0b76103c3b08fa90b3a23da7d4c8db07de22fc46290b1108a1d3c2ec86ef0ace51327c2c6110c161b027bdc7770d813dd631080431fa93d4606f8fc08a1303e42844ec981f20832749d4a5216d251e07c9434927311142218ec8924b3a4c2d885d910d642c4759902325d608544aa4525924a24e49758946863f00ac30a852521ba0c7a7a1c40101a607bc08982c921d60a0c8d84f3da24214e46254f2b800a0b1a791d129216e3c8a792cd232aa93c8e20789089e1b21a443590a9216242dc8114eff800a0f8c1eb82c693ab27544724d859b0a110c7a484771eb107ae77f81eb11c13bfe10b950c93ab15b44ea4e49888639247aa4eb3937608544884e93924208544e54e8d88860b8e1718477090a382a73fc2b911a5397629c8f6a9a6b43b44c94b5da25a10c24fcc4fb0bbd263e28d890d81420442333c98f121a244447f8667124127ce2d885af13961fcc4dd49e58bb2271e78d886a935f21a42f049a18d4a16724cdc5b10b5e27a24c7c5b90b7a24524a1cb5d137524762bc856b11dd23ce3b391210dde16743538c4b0eee049c445843f2916101c20e8393282a14e40b388f312b225dc4d0898f121a0fb414c830d03d20152479ce8b11f60f0a3e2c7c5138e39543e289c7123a27e4872899b11e622cc87685b3204e2792479c91d13f21f144e390e513360fbc47983a50dea0fdc74987ff065e0c344d7841d128527b6301861521ca1c0a48ec91d0f8a1d9c4e34943886e0ec44a1491d91e61f144e383f70c1600ac0108615291610f448e841d0e3a26bc0c6870d02b23c524f1c0051d6505de2e78177031253a24ecc0d3021d260e06990d892cb0a1c33c47c59dfe10a43e288f3028a3a3469a47c59cfe118c4b289d904220e8448e840f1e1a16d42e789f313da549c4d7842513c607d41ea8e5d02661d844c180f90f8939764ec89f9117e42c415c8ecd13c9278e4b289f90056008400c8027017603544f185b30976397415c88ad116a42a4421876109da1342786c46312ca432c1ee820d01f20bf44c149d9880a39cc4a18e8b21362762782c6cf0eb127664ec81671cfe23cc2c982110b9e247273fce7f189639fc78291210a72059c4ec8e8b12853c1673f8e730b6a1d9c4e38f0d1e0a20748548f2325721c344d783ad12853c1673f8e731e1a1d9c4e3840f1e0a505c20286110c16180c30a843107d24efc06986a728221d62791c40f0b6a42a495c92c10e1a27cc4d785cf062627b448e82ff1a36108c4c14f0d9cfe1d9c4e3840f0b6a3c14479899b07ce39eca3889f313da20742e78d1b215a42a448e89830ec207f40ff81590d5e037c4d7912f08460f1ca2e4f05a13a39fa3f9c5150fe539fe73f89c713f23a4c01580210032009c76689e30b663b7c77fd0e513353b7e1d186f507d643b484988b907924e9a766c44508861454764c0d509c539fe4a190e51cfe266c4fc860b0c0618541d8871d0e06439c4d74e7fa1ca266c1fb8437083a39fc1cc89ae9ceb4eac73a4ec781aa45c2760d0e1216d3afe2e794ea9d6b431c97f4eaf880a1c0a752c3b7087d3a5e06a81f69d27049c22384430a86180c30a90e51d2539ee2078e7a9d27312c3814e91880a07da21ac3ab08693a364e38567189630944fc89e50b663a344d7839d21ca266c37a870d2a413a3662589f9184a27942d990e5138e27e42b386030c2a266c38183a30dea43b445987830e823a341da89429d1b19a4221901108ee276428d80a109653a2e28d8d149d0f1c2c42d4df788f237da73fc3210c0618544fc87030dea3d0a73dc3e728de51c2739c743219539764fc869112c9396e27d92ea9c9336dc23b8f729c831c6c4064d178886367c1eb847313520c046d64d11a24e17625aec4fb137d23ee221851b1a2d1fce222844325d1145e3f9851716ba19dc8c388fb0fe6145c2f991870bda172c68881150fe6110c28b84b10ed62d7433b802b004202840c789191c462384385815b0ae63c32711c211119d1fce0b387f29b43368427984ed1cf536867f884ef1cfd2d760b38b5d0fe7045428e87f296bb110c28b84ae8fe7461c09645e9861a525a225c5cb0ab9092e209949082cf092c0b34219843223cc2b889f2843315a42bb88ee82cf08640b382758aea15ec47941679caa059c10c82750497147412542758aea271a125c219049611d4225424b8432))) (q (ReplayFast.packedGroup 6 0x13bc72f41658f021d4200cd0270031009e2bc85dc803305dc3e280271f82009c305860308a219e4221852505e240f422880270c16185400c82890762385c38e84792b12004a00cc4430a4a0bc481e8451004e00641408e1708f20fdc7ad8437084204b200cc52505e2110c81e8019000e18bc01090671fde01b40b282db1dda1f8485c8fc91c8e040474a82f7264505961458019804214941789067088640f422880270c060064127828504f605941f98fef1c2e0b6c23c918112ed0bc6308860305e114962288689004e05dc3e280210c16180c36d8767133619e43c481670ace14944b485bb0bb221a443590a921622a7c87689511f962532292c1770f8a1a2401086db0ece009c3c481670ace180c3058679133614944f485bb0bb221a443590a921622a7c87689a31f96264a292c603004e182c34480210db619e4348876702ee1f143c481670ace266c2dd85d910d242a494b89b307970ec4861430b8c4e4c3a013c8f31a2a11444f68027095a5132013c02702ee1f1422184b10ace0c2a18fc2e506090c2e2dd8524804f00843088603004e1b6c178c8f30d59009e0bb87c508a21b3c3b383cb095a044421482f105d2184401383f713da218421080f921d60a941c983e5061616040bb87c50c16185422184470e3643942a18127119613ec18f8ccd13d5232e4f488c31325218606f81770f8a10a417885671f565384109858f19a9114601086110c061b7436c87670d590f2e47986110c061ab422184b1095e05940bb87c5004219dc67f83cb063e13ec4ad84ed05663f1a1e5c02108a241e2174c2e90796040c87b4789939a256434889da87971d0c1e586110c061ab4002842908861e2418f886109e633b4aa68cf290c3001401084431b3255346b0478980420f8c1ee82f91b8a33ec27982dd12f50f2e28a82e99d9a05dc3e286110e86180c35682e9063e0f2c4ad85e50566001401084ed1ac1179600282b3000d0f2e0028021088613ec0038da71b2213cc26582b319ea336408091e5197a01849a5431f93e2277c348895e85d300846e28da509da3f04745893a82ef1dac0bb42c387c63caa10ccce51b4e13cc67a41778a2e0084308860311e60ba486585e508c624e4015c6ad0db50086308860b02ee1f14010876b1ef500861e5802b0042432c00283e307ae0b0c357831f0d8a086416392d9121225544dd90b70a9b438415c431f879600ac0bb87c50042432c28b84431b3e36b4239858b136d00ae10c802b02ee1f1401090cb05861d2435786110c06103c18f82110a3a118c49c85f111fe1ab448890230d921a4445689ed1b76371c85487270eb90c7e0bb81150f8900ae18f86af119642dc45f90b105860c7c0bb87c50a3a118c49c88d30572239a010c31f02ee1f1428b860b0056008430a84430b96179c2f285cd031e153438d811511de1e24465870b20de414c71184731d1623923c4c1770f8a0c7c28b85e70b9a172c0158021031e153430586150e3623bc08a85b50d5e2184456840f0f1123be48488e102b61c2c78a486182ee1f142e685170bca0b0c3a4821108c624e4811454d82ee1f142e685cb063e246408a43cb82ee14743e242c382ee1f1428b82c30796162c4ed43cb82ee1f141e58516858705dc3e2851705860f2e202876503e614e43aa42c3863e05dc3e289cb11ee0b0c108821912410c7e0bb87c50b1a145a174c3dd07ae10f210cc1770f8a184430588d50d81071e86583d707c6001416241c381fe04420bbc1c703863b342e986af063e266c0bb8f8505d2109c76483cb0b9e3ea410c89d485d307aca778259083624220bbc6110c161b04766831f1336071c0e185bb02ee1abc301841f0eee1b243628f4305d203e42a642e99336110c78685d91d1a0ba22a6c3f72302107c2dd802b0042081c946819306fe247485385d910d242a4430893e863f071c7668e7311e60c7c47082f10af20f2e0e185bb1d9a1abc2ec8869079642a42e781eb1e450c7e4798e7303863b3435785bb081e1d844628845063e239c2d794ef0bb207ac2e7891c863f085ca9542f1933623cc4f942e98bbe1764096856702cd071e0e181771d9a1abc308860b0d820b440e380df01f20bbc17482f111de23ec18f8e8b013e1534096431f8c16185449890eb07ee0ecc18f871d125a0f943868daa91f73cbc0368fa691df16ec2078761118a1f1c47794ef269216bc48848ef881e10a475982151f2e24520e3d2bd08860d84766860b0c221b040bb810f0222529c0e380a1038616ec2e985d101a639cc4778d41219523be09681670ace07748758924838f00842139167181a081ca1a93672541070e0bb8ecd0c22182c47d86c11f8203e448681c31d9a335410b89430c1618440bb88fb0d8203e4088807d004200ac3578ecd084e3f0467f9239040e064c0a98e8b0c061854221844728960ea43818543024e43ac1c9893f10c21c2c46087bb0f06071c39e88f70dea236a0e1cecd02ee23ec357860b0c221b0421380f91f8233fc91c85bb0c0600ac01086150886111c103811102a6064c03e89e11286512c1d4899b0e061774434886d21521eec2a18861024e070c47749e1881e44a42d7936f13c123ee7e184fb122a3ef47e184ff025a1abc85b8213117e42c473f858f11f539fe0f588f308c639fc47b4fc39f7a3b344888eb3042639544734fbd9d9a) (q (ReplayFast.packedGroup 6 0x11dc23e8d9f1b5a497c36b88bb06ae4a4c3f090b9047e185629b8d1c870b022c1668cb11af600146b38623025619849978dd484b7022c166864b0b4a0f7424283852656151c38f837f04b50e1600286151acd0b361668385199518ce9958615907a22143d846118e1a2e3a1c2c4850c9600146b387b1090a00146b38061006a483a166cddb01160f8c1ee81dd0c6601c4166827d06f647549d7894723910b366bd806d000a359c3118615113637543088d9f070a36b408386c70599185633484770c2a367a319cddb000a359c1f183d70b4a0f741f085a91a6e15942a786331af60e44437836508ee11f46cf8dad24be0b1c6e682b3172918ce045827d00e62d5405384770096367a30ac53528c908fe0028d67007e1d143a1823f26320c848d48dd88c2314d4a1b4385800a359c2d283dd0c82339c080936b1a9d0d3e3968dda8117022c6c7834f04ae376c39587311bb222746dc434f9b1e00143a283d70e860f846e1834f0e6a55a46dc8dd90e3a17f43c4408b80321844115808b1b1e00146b3874707c61d141eb83e1070a370c32f86190c6618d431894dd1bb226a46e682c7064a0acc5c043858c22363c0028d670116332c01a87450b4a0f741f085a9090a188c1c28d3707161eb43c690b91152185411f43858c220e14ab4461186ae363c0028d670116332c01a83dd07c235ec1c4838725261f843f390b923ae44f49908dd91b7218542ac823f258e188c6e1408b9b1e0f8c2d283dd07c216a4045806f00e601c468082f31af634dc1c382d906b61f146ed85650a9e2f6a045c08b0c22206c2d4889d119e498414087a0919f1d141ee83e107120e1c32e9596913b00143a283d70e860f8444e481b8c22022c00283d70e8a1d0c1f0881b113b270ca28481b84ae376c6c7872b1bb118466c7808b0c2a18423c4c9c3235918560028d67064a0c8c6ec85391a3918466e1808b000a359c31186110a6a367c0218477047e1f6c881883a8c23370c6c787351bb1022e0458d7b0e8a16942d486111152156a308cdb9087218446c792790c2918462d283dd04b510e600c822b0e8e1d1424084751b86367c32f86350c31022e6c78db901161f8485c825107ae0f7421c83e30f1218446ea82f505b61fcc5f0842f1a9d1fce0028d6708f6120423a8dad1b86367c591925f19ce08f46e647c5800a1d14596940123211e266dc8d8f0c2b1cc46ed46118cc204ac23d84811b5a1b2c6e1408b8e8e01b40568eed01160b446ea95711bb5182e330812a89cf0f741f0870522910b366cf8dcd000a359c1f185ab07ae339c16684e7056e532208fc11f258643322a9d1870aa6082a301c3df07aa0d2a068c2b12681032600c80c901a1179e00c80cd23d1167e00c934f23d1145e2888a1b0746285a288c3a5074e2ce2285c0190c7a4ca2228d26300064582223c44708a239142628e3e88a313242659038888f415c72584c7208d111609990ab0fbd110e1f3951c85e30e4ca4a42cf8ad64dca13ac0f922cd006687280190c06185484d8eaf1f75086607c842721fd07ae1f383a10861071e1f492fe82cf13c48944115884e206a015c59f05ba44a2010c5cf0a1100660e3801900421f1401589b711ca085c2bc83a72a4a103c4ed87f3139a16bc9c28873104a10c41f4908f12b100ae01087c5038e059c13a85930056059c00c8ecd08c63cf468b90cb1f8216d42e789251c9100ae0e3802102ce164c3e28019088a111c3b687f31f8253542028c4b0b9e14e40f587591b6e1b4c6c24021838e00ac3b285170bce008428e84631d9a343c1ee83d7022a07d417882cf0202083410c42f18c22180c356802113a21e242888da4859f110c8f2402b8042147428b86110c06118c7668f3d0055071e16782f10a2e12b428c80210dba146401085171a1e0f7408a81c7234a086610c88f2838f1d9428b85e7095a146401086110c06111422181010db2071c28586ac85e30b3c467860b00321db428d80a321e2040422882f1127511460108f5d08a23962305c8cf00321f143b687f30a360b3c05180210c16111430a844703d6535487888ff0b9e040438d90e5078e236c741901d203613cc44e48cf80321f14167851b119e07ac76688ff11c212b482e891d03123afa470c0210db9233e28d8019059e028c0108f7f1ec213b44df88eb0af24ea4a9288f7078d0b3e47788fb0f8a0b3c470851b1d163b3447f88cf203d23fe00c8cd5042e250a470c8fb0032110c3b6851b080a312c25984b10a723c12467c01912620e9c46742cf88860b3c7aa8dff006e00847bf84710a364cdc7b042cf91de23ec16788db0032110c3b6851b09661b3ca2242cf8042110c79b8def1e8e3d0401b80610a3612cc79c86cf09da3cfc26282ce91b7236c00c83a7074a262a46dc01911c20e8c46d48fb8b16145a479c01911e626fa47bd41513e123ce4758211122923be00c8e8b11cf43941e348d38b9a17c200cc463003105de20e81769197107c8744861a12a0b6c802478181a60b12333cd11252d0ba62bc85d882ef0eac891401980324394813860311e605dc3e2899b05d2432c2da8e5509ee185428d8703289a159c2c985d90b9e21ac786866721622184a7087811a6a27a23c0c78109e627c23c0c5d910d642c4975878090c3084c73f88e68f0343b44a64525a1da15ac834445189e624ea178c02109da) (ReplayFast.packedGroup 6 0x10c3628dbd02024cdc660434f8446022c0028461000e364431786c51b4e55b41a744618446030c04584610c2a1b14244849b0dae16941ee877f1a91126e24d8647091200141bb8cd1000a16941ee8d390eff04049b5449b8c8e122424d46d7800a35843208ce08d171a2c66246158116030c11184610912185434586c519891a2e0028cb50c420d3a30ac08b0186088c23084890c4200148ee86c51ac256648e2434f869e4712230c0051aaa188c23082b119ae18546b5868b1976125c347c03511051a2e6b580051aaa188cab6954f020233ca30ac019000a355423082b119ae1a2c65d804504fa01cc30a468b800a47746aa4461800a355423091dd197511861f183d7000a118416286c51b321a2c6b58101276633ca345c019008a0f842d4822b04fa22ac0398f8f024a496a230c461197655b41f183dd16421b1413e8d991ad60bd416d8b7088c300146aa8497006a219436290b91b32220432387b08447030c00283e30b560f5c3a182c709c211846c88d551b2a365c111862905661b5c5d78ba716421a2c2648cd70d1e0a3c65d8cb1006a367443286490e0e1dfa347c27d0d1d1b5eab68d948d1f04046b5954f19e5118606184610b56138400283e307ae0b1c36b868f0c921934ab68789098a2e9c1598d65196235423c4cdab196235b236bc00507c60f5c16380c31aba368c15984c508e62e9a347c4770c4e00143058895000d185600780a68c17189c02182b310c511860028da51abe36ec317848908c219243268013196235ca24dc62f08c349cc1a7c34f1101030e00c808b000a1d1c1f1874507ae16941ee80c30456197c13f867f0c321b3c31a86d5058e118424d954b1a8e001469c82b31641126e03b91e507ae2264775446f856a3342230c0c304fe022c1f186c907ba0be498280730daa044212dcaa1165e11145a9423d85b6194c02f8fa32a7108e62d584e107c20f741c882391ada35e46b98d6b056613143868b90847308e411e806906ca004c6e982b3250908f6698823d1a5d08e65968b1d05b60e12061c08b000a0f8c1eb83dd0472030c36a86150d921b3c17a82c708de0894230849b1ad6366412d82db1661126e305849b1ada35cc23984ed05662ea2305cda7070a11cc590449b80da0b6c9428b2f056611cc6d2446183ba00141eb83dd07c214dc29a833506a60e441e14225800a0f8c1eb82c707ba0bd43a18d61000e35446af8d650ca213b411282db0cfa2dd460186bb0e0e1a3c230446f800a0f8c1eb82c707ba0bd4237849b165e2d4c3058b208c2b006436a80050e8e0f8c3a283d707ba0a2436486cf0ce219d417a82c70c3211bc24d89cf12ae25d4305c6b90709126e8f285371fed11be65e8cb7198a224466140c381161b24045823908720a241f183dd05ea00642d485a50ab61d1c3a286d50ce219d4061861913a6273c4ba86b9093510e62d485a50ab600141f183d707ba1b2436786d505ea0b1c21c8d6d1ade35e46ba847b09da15246464439847e0e1416d8b2f1662117c5994385800a35841598dc4847f2c94590845f164d08f616d82b3163108e62d285a904ae0b341bf855d0daa0b342a3825706fe0d5c32e8239047e196403692930fc21f9c85c883d08de08f41d8857f0e4508f636a86cf21be1b2411e825b08e61f8c6d2425b9b2213b46cc423f9ada11fc2398cb71ad60a24923423d800a001c2398d54847316941ee954b230634ea045c25b047e370c04580051ace16942d483850cba32c412b82cd1af60d5c1bf92930aba1f8411c90b910a2437c3188d9f13523734239823d1b5a041c673438584b608fc6e1808b07ae16942d48439070a156c2b28d7b0472182c6cf89a908e648446d6810703ed182e03690df066a196c6658dd508fe36b43688b231b9a13ac673423980da096c11f8dc3011600146b38289199626a401a847f0c6a14dc6d680951a3a339c15882390fa621d477686cb1ba908e60028d670e8a1d0c98c82390f1e376221ccddb0dae096c11f8dc30116182c69b84391b721e2413f82891af6332c4d491c10c291e26045823f1b86096c36b8ddb0c1610e46dc83dd07c21c345a283910cbe437c6cf89a908e607746d6851d0b2510e669b8ddb07ba0f842418439199635ec1c8828906ca2d12305c25b047e370c045867f1af61c3494987e12172182c6dc84830fe6332a305c25b011607542c9860b1b3e11cc28e8dac8c1700143058d668daf08fc6e18547059a2032305c5350a6e376498c8d1c859b1d1432e871a84b7096c2a382cd1af621e440642cd847e370c12d82cd1baa196c2a387451c810b3616686af04a20f8c1ee82f510f50b3600c86af04a208fc6e1874707c61d141ee82f505b625d4a03425b847e370c04582cd04b63754328860b107e20d41c28f171af5186e35c8b52870b16942d483848c1745ec2368d7b00d619fc69b425b80320b3411f8dc3011600146b387470e8a16942d4865b04b624cc30c861b0c6a367c1a7883722f635ec1c2c67f196215921a7d0fb1075096e002825b1acd0b3611f8dc3011600146b38b5504b709fc1448d7b199645ec01a959e847f08fc6dc834f011632c46bd825b1baa08fc6dc8481000a359c311932e84b708fc6dc87450b4a16a412d8d7b115208fc1a78db884b70d3c240860a847f00146b386230cd2022c3a282cd196235ec12d8ccb070a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf841a7853b069a03ac5bf412b800a35746c180c3025651e414680730646344c10d8d9505860f5c1ee843706e207646ab43719a8a10bc0028d5d0646344c2d283dd25ee04040838cf9041a167c08d8d2d034a07ec50242c387ae16941ee8d452a96073e08d85e703e904ae06180051aba360c2d283dd025636540e7837116760c8c1618d1286e304ac6ca81cf018600141eb85a507ba0f841a582c3a4223622095c0051b060f5c1f0821b1d3204aa10dc0051aba0c941918dbf0a76344a0e7c3d707ba112423a8315241636ba061c0051aba360c1eb83e1052a030c1a68dbf064a2cec792812b800a35741a78b1b01d70acc158821a8187001414a8d8307ae0f740618d45086e3e7a061ccc11e4a120c8ff400f8116030c007812b01d633c466040eb800a357401a81cf196237041618daf0bd61b4c3918dbb085203aa161c0051aba00d4999421b99ba43246dd41cf9ae2017c03e8005051e357401a83e307ba1b3417a8dbd05b6194c43b8b2f0af636bc2f58723085249b2095c00f0186022c00281cf025601f414784850d9a0f8c1ee82f5165e086c30d8d748437001402f877f05b635840b0915083ab017ca9c412b8116003c0e781d50d9a04ac6648d791ba60dc403692848257022c007812b039e1204366847709ee030c161871f070a156468c821b29650e162d285a90aba17ac3698723085211541c284c906724592264c3d72af635aa1c2c3d72af63662161c08b001e04ac0e782c30d9a13dc06183850bd61b4c391842919e2115665b8cc5093645921c2c3e307ba0bd424095771a3235bc10d8db305b62c642d283dd06fe0ec41da820b16de28a41088aaa83ab04ac1c2800f01160dc40ea421b800a356c159821a85870f5c36982c286e31b4c19cc10708c1086eaae955683ab11dc240808b001e073c0ea8727043617ac3668723085245946e785351b31086e1eb9557231636d20eac48108ee35bc6b5853523a104ae0e7800f0b4a0f74095821b03aa0ce210dccb703ab1c2c3869182825700140ea8cb7196a3324311812b265e56420eac00503aa0dc410d86230c4218746aa925f1abd0dc600287450b4a0f746a88d3b2a960dfc08388bb19a648c46ba421b8b4a0f74095932f0cc211520eac5a507ba3534082936a839f003c061808b1962073c0ea8cc9070a32c46648005196a16941ee8cb32a964dac1bd821b198a48c465583710d16432465d4371800a0f8c1eb82c7093618420eac485003207541ee85a52a9601e49b5822b07ae4e4a0eac08b001e32c426485471a9a0dc42a785eb1a3e07542c944c99962001469c8d4d0c9218ca1c2cd23090254021b8cd4d0e5a350a0e7c01907c209f445585a906e204940398107039e32c411583e30b5616941ee810519ee00b404b83851c72159426495570bd6164a264c5a507ba4dac10743858d9a0be21b8c07304fa0f8c1ee837b03a23e3c9848947275d073e00c827d115601cc11583e30b560f741f085a90096073c67b91ae84b709f43b9423fa972207a111ccdd08fa3362007c223001e432497b420f800a34e46a48d452462333a007c01904460e1402580c30b5608fc107837104b609f445580a703ba003c27287a086e316941ee820d0032012c1a787470b561d142d283dd01f2040407884e508c2082c22e895716e22ea40c285fd25e61ae45c786c117561c9438a8dd284b7030c11183850bca08fc025834f0992096c1b8852d1ae2019c2778680899304b42d5810109ca11845d38d471a821324667425b825a33e46778cfb0c460acc036912b156611145d4420f847e0e141f185a507ba01cc038806f2a96083c179808f04b50dc66d18d6d0c46553a11fc0c304460e141b885e50b4a01c41a785a9011e1ee43db855d047d1ee6046808f07c601cc1ee806f05e601c4002874707ae0f8429a86d90d8219841c8853706a60f0a1b8c0c304460e141b8827d0db20f5c0fa83dd00961d1c1f1810105e61b042fe8eb88f6f11bc159847b1b610dc602585ab0b4a0f741f085a91f1e2264053812503ba51cc3d084e5019204041b888f88f4316a4959478f9ada124c6b7477f8b5616942d482d9222117961a780051aba0014003847d1abe1874282887f229609cc67685e50c2b040423045e5800a357c00385ab0202139466884c9174d0e16111834f0186022c00283850c2a1dfc0038d5d1abe32d424b861d0a0a2c8436c887f051e452c13985e519d91dfe002877f06be188c590828f0f12220443f90b9229621940008035197a399c9418cad19891e2632587b08eff368c6dd8cc10c521b5e23f87b68c2b0e141a787470e8618ec86486ad0d8a18546d18cc119ba44d46de461580321854002874506be255c5908ba90d360a3c32282610f622dc444086b921723b746704615800a1b5a1c2c005070a432436286150daf001c65a8cd1226a358230ac2b119ba47746554385800a11bc24d83851abe47746dd43858032126c2308051000a0acc6ae84970c3a14143258061240221fc4428e670d0200cc8eb838509de341c0448ced015e17941478d5112661ee405a8d208bcb1d1c33182ef0d81126e0028cb50566330a237c5e51b491186002846108de357a230c2b30562337a1a7c00507c60f5c16290c90585088e061834f1b2a368c23980c3069e36546d1822301160f742d28d4526d600146ae864119ba) (q (ReplayFast.packedGroup 6 0x470a177c0190d390b3600c939885870064979414980320522148c0190dfd098600c869a84af006437d42498032440211dc01924b5089600c9184844700642df421b803244ea107c0190f5d073e00c91788257006489940c380321862016c0190059022e02987a480d345ac247400f8116003c0618069041e04ac947800507c20f5c1af8669062a14d41ee828d086e0cd439183872aca3b8c38f412b841e030c334800f000a0a3409581cf001e083c2d283dd07c234ec69e820d04362a84462841b0b921f1c0fe815310cd086e007820f0256073c2d283dd1a7634f410684e727162a82095c1cf001e030c10780690ace19a4002874302560a445ac821b16ae16c469d8cb31a7234f402f862309ce5454895421b801e030c1078669000a04ac14880df039e01a41ee8d3b196634f42738fd11a9a2a843378a1d0e6a06d46a585391a0905962d885bb02c904ae00780c3041e01a4334800507c61d141eb874307c201bc146927b06962cec09587030c720b1c30a8b20839f083c0618669001e001414689330b4a0f74096940b2a960f5c0e781f2841f088c130822304ae003c06180690cd216941ee821b2a9608941078005020e34e46a48d411a3e188c0358e66844b095c124421b8492489c10d810125ed086e10d85a507ba4dac6a4823b000a1ec4112423b8b4a0f749b5887f22963e2467542259aa61cbc6b2422384ae022c00780c300d20f5c1ee82c3241619a418a8535044a0b34080822308fa00146bf80071b520ac411d42cd84921b64864810e84931d1c12442c381860d7c04580690bd6003c68442578116003c061806907ae0f7412b82c324160d7a161c25704c3030c334800f000a0a54045806907ae0f7421b87231692163450e83a71aa6477465c42578116003c03480c307ae0f749478257086e1c8c2e982d1000a23540968d391a8203443438ccf020233aa12bc0190cd20c54025807304561d1c3a283d707ba10dc391825705de1b6431d86190b1a09840534257844a0f7433483150a6a00141f182f90d8a11f46bf80071b5211bc11d422588fa350210dc6490c8e374a0eccd1b115901a603480c3001e1d142d285a91152556a034c0c300d207642428481197d0766061800f000a01a43a1808b07ae0f84aad834703b214ec1a591aa83b300140ec8739197e356c6b786230d1d07660028d811aa632e46b48d7d0c9a017c9af860b1b0e1b1434b406981860894abb800f000a030c334828d01160894034921107ba0f5c21b821b03b210bc12b41d9800a0f841eb834b07ba1d0c2d48b3f16720e240ec812a84370f5c00283e1001e0d2c1ee843701860b0c10d8b3885870e7412bcd810926123412b8d7f009614543d0406987ba0f5c21b80050cd20a342d283e1070e082c16182cd060236046b48d25092601a46bf81070d9a1b4c23092851b0d0c0621783010f1e0d6c69584931a510c0600283e307ae1b4c1638339163d0b362d28b3f153a08546438b4685870f741f08387000a19a414683e307ae560c68f8d3b1a7a041c369835b058a118458e422587ba003c00280c30cd20a342d283e1044a48441c3954b1682347c69d835b1a790896007800507ae0f841a58b3b043704ac3a287430b521c0c31f853e83b346ac29f40c38186003c04580050e8e0f8c2d5874507ae1d0c0ec822528a2086c36a86cf058e0b341618301025614dc2708323000e35fc1928da886470c8c193848b1afa0c946cd43278e862d6459086f50566371a191c0051aaa357c245885e860300141f183d7058e2cec58d847f08dd0b3600c94cd280d0b0e0028cb9196a126c99d8cc68437022c00785a90e861d141129451043618d429e421b80321d1c3a2821a844b006400287470e8a0f5c1f0834d29ba227410dc21b0c32197c32e86710871086e30694fe83b3030c007808b000a0f5c1ee83e1086e07641a6889d0435076600c808b001e030c0ec83dd07ae10dc3a385ab0e8a1d0c112807105861b543b686cf059a138418083270c3219d4191432787ae01c43388323a4f607ca166c01903a601c43a387450c6a0cd493086710afe233ca4d861884af3ebc6be42258116003c1ee83d7086e086c00c85a507ba082c3a187450116514400781d907ae10dc3a3876d044a095c31a804b24c242cc2c688cf059a19c430c898711b2265c481898904224ffa166c6c9059a0f8c1ee82f5014e01bc67442578116003c11287430e8a514465742398736510a112c1d90a6e03ac467825700320f8c1ee86c905ea1b3c36a85ab09c200141eb82c70e8a1d1c18082390c3219c411242398d921b541f183dd05ea00141eb86cf058e19d4112c23904490c0600283e307ae0b1c4c689911296265427c846e83b30f741eb843707c61d143a1832128a204ac16180eb0daa1db446786c904ae0bd409581d901d6233c180800507ae07d42bf810101de0c8c6928d691b1a0d943bf8cda86470c946a58d331aee375c21780690cae1dfc936430180e2046c771819285870f741eb84370437169439186d50bd904ae002812b1aa6358c1938d068257455419283291a1503ae039828124f5030e007808b238e04ac06183d701d60c046ca8d831a8a10bc1ee83d7086e00146ae83e30b56368c10d810119ba0b1427182b1098e2e7210dcd450b4a0f7418a936a81d7360c6a2842f07ba0f5c21b80051aba) (ReplayFast.packedGroup 6 0x38ba3c2c2b11dd11dce21888210f0608ac11485790926521c3a04769920e25c422289bc8e5f16f489b47278b624fa237dc57925111ba69a4943d216d1a2e468894f268623f2342c96305fa2602286d0b1259d11be2de857908c316c42ee44338ae611821dec22b045a109c37d43b987ce0fa44a541db8d16261c4cf83a111b903fe30b81db083a183438e843301fe107c21084070456007c01483bd076e0ee40c688f90b92249c466870d02b23bbc16c82db0f0d0ef611481db07a203fc11783bc886703fc0ed841d07a208bc114892b076e0ef60a8834a81ff076c20e83bd125603fc0ed83bd083e108449388f9124624a40f485c907e211ba1dec1db083a107c342896d130e253c1de80ff0e92143430286170e061c9c21994790e4e08a4367872d074a1ba446e472d9f420acc816472787e208ac11490070dfe0b6c760874c8d0b03fc3a4850d03b6107c20e860d0c0a185c38e87030d0a25ac1cc870d206610cc84c46858c0a185c07f87490e0614340ed8617083a183438e822b0e1a426443084330d9251e21dec0ff0a1a076c20f841d0842101c47e8903120a2404186829907e21ba44648397077a1c3434243bd915a1d4c813890e81ff14340ed841f083a108420380ff11fa247c481890512020a6418683ed11f20ef446483970e1a1a143fd93e68d0b42a4402881106d2166c34243bd877a4b7207fc50d03b6107c07f8949130a1c9c37489268e4f107420f896d12d60c3420388d702b20e5c39388070f091c9e20e841f12da0e5c18683ed0ffa4f9a07fc1db083a03fc393872d0e5e11144d2472f8052107400f8421031a185c306871d080e1cbc46c870d02b23b6a397c1e9061a523ca4888d08e5b1ba439381db083a1cb449546e9813e1ba2396c1db080e24a40f487728e4f076c20385c901fe1f040ff841f0c26183411586c11e6103fe39781e903b6107c20e8421080e1c9c3c7872d0c2e183438e8613003e00943b485ef0d8203fc3d089a5134e1ae4073870b1d3d1e860f4830d291e25743bf89608f1f26744c387690bde26544cb877f8d72039c3d547278e4e26641098e5511b11c9e0f481db083a101c393878f10ba1dfa3c7c1db083a101c21985c30eff24ac3b9c30d291e248a396c967294626c2393c1e90e4e528c396472f8b92076c20e8407117e1cbc4c3870d0ec61ae44ca472f83b61074203872f0ee61dfc96889b08eff201c45f85c90e1a1d8c9f886b911d11dce0ed841d0ee622fc2e481db080e2a5a3b9c9b10ed22174495472f9caa201c45f8727291a4a5c478472d92c6084c4684727935a084c46e472585661d4234ec2dd05b63a02286c50d0dde1d9c890450d83b619bc286902729a51436210841d083e1432319c6f5120516ae30b860d0e3a16aa286d0270c2e183438e850d0b5716a434880130dea1c344c345a98dea2642286c99d123e26c44c283ed03d21724237c299104d076e319874307ae16ac87287250e4e10dc007869d0e5e076c28689e70a3611bc27d89ee83b7439431987430e5e267430286170e061c941eb843d0e5a003c21b83930b5616a4a6986d32272137c2a1853d0c92076c2c083b111ea27d4a9389b08e5f18cc87286050c2e1d0c381872507ae10f4393872d0dea10dc34e85b107e2003c2d585a90b761dcca6986d30e5e44e23b9c6f507e2003c2d587730d222644286c50d27591dce37a87430ea222b48548649153e0ec44c3472f845608b434494d30d8a1d4426f82f5115a14f44b590a90b024ff44cb472d801e11c43a1822b0452358c6bb82b10566338c6e394d30d9e130c26f8dbf1b3619347ba469d8c0a185c3a187030c1a1a744a083b10e3a26b43868dd68e4f18cc00785a50e451c9687286050c2e18cc3a187030cde37643b590e50c661d0c4918967001e252c4b185b10b7619dc8769479115a0ec48548a9f129d1c8e28c91b68dff0acc7ef46fb81f20bca375cf9d056238f2374c22b04524d7234ec9990dea27da0cac195036606f40df8de2832b065470381b11bcd06560ca81af1d791a6e0dd81a31de51a5e115801f005208bc0c794250325170e04f94cc88c3170c0ad84608d171a2c1cb839511bd1a2e46c839b13111a1616d87628c7f1d0c31f46758c1a08ac30b95028cdf252c37a89668cbb236437a88f48c9324a437a89448c7f101486d463387ee436a30dc1750e360e421b5c30d06d5126e211829b05f210041f28319063608ec24d461984ba447230ac16307321c4420990be8c234d140fe426b84d60bda2fec15b0ada147a2f2c42701f2081a2edd0af0fbd16fe1d392fe8b3f15b42ee456587e21a440b244e787ee07d427381f28abb0834a0583148a1716540ff44e7aa8e0d649cb44e3905e4b3224dc29b0935132614d90ff09370bcc86c850b0589124e0e487bd086112362e691a50032082a230c211081a50bc0fe4455a15a1f7a21cc40f26e50f8637a83a32a410f7628c85f285830dec9d742bd857a0b041f243878cb2567c9954385856a03021acc0af009a0062180c20d044f0f440fa416986021a0c37c86ac823304641ac82270f6a05a21b8c4e91cd6001a1b2c5bd0f7e176a05ac6850166130200cc01901690d7e00c86e8869f00649ec434d8032535a1a3c01927790ce600c94c0864f00649e7418580320612191c0190dd503ee00c80fa862b00649c943018032))) (q (ReplayFast.packedGroup 6 0x22ac7a28fb31e51000e0068e611d623df402c8471094a12840e68dfd1ed2000c0db871280b3003427b80590c6a0224060c2811dc9022627b811080b33ccc0058f290222043c14384a519f90036758808900ea01bc03b8edb1bfa3ccc0058f290066045c0ce805900224cf47b4800d1e8a0a1486f94610cb60c847be8131221e3bb2006c033001a080c7af40899d62022479488ab1e66030414382851bfa3d14019823d10ee200a101c23d10ee20aa060c0891e52015c0608f6911563ccc0368871054e080c9428f7c8407196c86f40c181123ca40608dfd11563ccc75881b70066017c2b38d4d267a0abc2418edb0a8e021c3c5887524363df410186cb1ebd080e02f80870f1621d49498357015a0b4416b82050406015c27b82bb050a079c08984d70dd90aee438946107f6044c07882bb068d03064558f33050e04147af847b0a024ab47be40899d62002c79980891ebe2c8c71a80811ed20304076c1b7090603b4118c6d100250206158803f24c237f4030931b04fe3d1411e808081133ac40058f33007e0c447b4808908e212946fe81b700c24cdc1ba88fa81130c447b48231011237f4140810122fa02fc71a885f1efa11ec15884ed1751022627b803f00fa12540db8113011243243c6801321720d42188c4f7094249846fe81132192004c31482b30dad08f60e081b51ed214dc75841d59ed214d439a8f80818304146fe403b820a3d7a005c06d0d1e07540058dfd08fe11e42418f5f1ea63da45918e350d963df477687e1217214d47328f80801707540058f5308e623d2005c1d508e21a3c32c806d009645f4261803b1ebe11ec7b485350a6e3e04758803f26321f4c3eb88750f3e0c4490b8e61020201bc71a82b10182002c3ec8199014e0a2445741d583aa37f429688f483ab1a3c03681d51ebe23dc71a91f70c5208f447dc0130d863df20eac0350d1e1e5c7be81d50f1a42e435d48f7806a1a3c47d878b226223da47dc06d10ea3bb4415c6cb1ef91a3e7b8862311f620ac3478dfc90573dc447d86590a5a3d7c770882a91f73dc4242847d1bfa23d601d8f5e90573dc44158485007637f2415ce3500da20ac6fe88f510ea4d5c47bc1031cc123d601a878b010920ae3118659105621f643a810123ce3982296c6590a5a39844148f711dc2213e0808e34905b14ec7c048298f2e200e7be86c91f051aee1a886478d86004a01dc659020e041471a8e61056200ec188954321761f842618f53217245f44328f708a031e5c43e8f5f020a398224bc56101622d52244d1752435119e24b9336889f1cd47a242cf898a191c2448621089e13b433e8829105a452c4478803109e119c35d86930a0210642d882ce91e71ce47a248ef894212b47a98dfd098a189c01b8061262523ae2d886f5114643b243dc4050eb1089e113820686830d043e54015802a00440c9449b809228620e7c42325f20a6c1798267039e126a3a3c87b25fd1a8e73c84e8839f108c14d82f321fe1d143a38eff0d46073a264c42305360bcc133874308061324a31823a8993100c3a184230536447c26448e9a7d21ca4a7a48e58d4a1454a9e48e1a70242f215ec005057923762dd92ba8117001404548db80be482246cc3972a4d22ae00291b28f4b00143d240eb895a03aa194c27d115509ce23e827284830ca412048cf8b92545a26cc0051e3902d626c80b491930e64a2b46eda8161bb245dc2511cad22a610a94b6848f08ac123489d88264fc244dc4fd113315dc2f0489589fa1782448c41d111521eea4a881c90f33f4c437d27d10d1219e14d8ffe90c72d742ee445588aa21a2406c4031019217e06b8f868d3b1a7475082d9200521462bc816488571ed4215483b8776052a3dac22d04521e062008780885710ac491468b8f6a4bfa216c22b045a0bd417986af1ea110ae07f895310a21a2c41d894908562344108821711fa1a142e6851d230e17c42b387651dc6258438593fd11821e0c872866f0e7910ae07f89530d1610ac216883b1292170c1da83bb129608ac4a7830d0c26183430b895d0e3a1b0438681330d72374480088c705a6206241dc68b10a203fc4a9883b129e0ef447e82150422258c46890c112960c3428e94a70b0e037c9018960907720ec1de88fc907703fc4a9821111a20ed42e1468b90a208ac116883b1e8e51e479685c30d923d0416d8949077a0bd4211868a9077214407f8953045a20ec4a783ad0772217c17683bd01be23f44ae840d25fe171c9e3485f9076253c1d6894b01fe254c1dc88511292102c218881d215a42a473d8961031223f442ed38d269120ee41d80ff06ae0f0442e894906ae184c306822b0c2e1c743868f3305b61b047be485d86ae183400b822d003e185c012868b0e3a1c342138d4d067120ee07f8953076a0eec4a783b9129603fc4a99549103a42a4856830d0812214441d8949079b1c341e6483b84560ef441d4851872621442e188d090a30e9c07f8952907f00ec8a0914690771ba447e4835a11e03fa417d41321360f0240dc395061a508a406c6a729c91fce1a183c08f8b0e7449547bf8d8e0bda3ded299103918661d686188f73144c83f414b845e08a40a5434b8b1a0d2a3dbc21127951ed640e90ad21521ba21a5c51d230d052e0a5834a8f5f16c410a87ab87d60e8c75a90ec8f4343e4a8d478f922617b23c3c2b50566) (q (ReplayFast.packedGroup 6 0x43ec9198f81003a38d4a2780a8803b000400e8f5280d700246fe80391d6206d40ce8f450cfe3b6a004c0391d62197c26c8f2900d638d40048e61021e12ac3688013056e00047a984cb00824c5c3d187db23a609047c0400980d638d40008f5309b23ca431780391d6202fc7be80091ebe1b4400984cb246e2234881923480130ac400080091ea501ae08381011cc201147af80811db6018c0008f5309b23ca4317865f27ea0d5c03980391d6211cc0458f69095a096c03580a6811702c4458406b89b23ca401c8eb10cbe078c03584ad23a63e02040c0011ea6136479480391d6219fc7a2847300023e6c7a9406b80023d4c2398f948073197c1158d4d0072151c0358dfd01d601cc9fa80471ed24c1421180b10236072c0cf8381005a088c10682a10b460f940f680b880d701ac7af80011ea600dc245808b1db601740408f29239a221c7a28f81035218ac041878d21f6114c26284c700264d6471a408b80f2022c794808180023d4c0358f5f091600dc03080851f221e3201cc03900d71b547c1403980023d4c01c9519260a01cc6fe8479010100e67af80011ea600e48e68f29008619fc76d80d11bfa0ca40eb847100d603b473084ef08d220dc87d916323e2004c7c086cf06861ddc1e340ed80023d4c05f81011efa38d4276838281a33d7c0008f5300724734794862f0cfe3b6c32f8d4d00ba122c0688e61276a0b9418291f703da38d2068c07d01be044201cc03901a204440688e61007237f40008f5308f200dc898878b22963e2441540d1807237f40008f5300ee02fc0458f7d1e5203447af86d1002611e403086510fc6453423640d1817e3df40008f53006e122c99b40a9a47e3ca2040ce611bfa01840008f53006e3d7c2778557010900e61158073008e4c1416880392422046c23884ab005a03cc7af80a91cc2019c040403980e64c14168865f27ea108c26c8f29008e08ac0008f531db60e2c18c802d015200e423884ab1ebe01ac0408e61015e190471a408189de4864234403981d63da40008f5308ea15845aa4001810237f401c8f71000249847994001800200e47b885371ed202046fe84a501a2484405885611db6002c79491cd11763d12068c0391ee202046fe80c1850e015a040c00100723dc429b80811e5247347b48f450a76022639b8f808103000401c8f710a6e3da42418061006a020476d81ab010e1e343c590b922960d5432886bb1ef902060058f33000200e47b885371ed219fc7a2882d0c5a00d499083252481015e0058f28807f3b6c1ac8e608073000429b80010a763e04019c7331ed1000e0058f32800300cc0008e6100063dc40828f5f08fa000c7b8803f0a6a3e0430f864b0cda00e47948643006600fc25180011cc201bc02b8eb11102444c040824d014e0cd4190819902023b6c71a8117245902060018f71006600fc29a8f8100723ca4141844e80773da401d88f2807f000c7b880331ed200e4794803f0077110401d403f81023dc201dc7331f0100ce6fe803b1e66000c7b88eb1006612140448f5f0f2e220c7be861d007e004a044c0031ee2121401d8f331d6200cc0448f7d0d8e0df2044c64d068900ee0018f711d6200cc1be803b1efa00fe3628f828077000c7b88eb1006600e4794803b08ce3d7a01dc057264a3da439987391f023d1413b83408073000473080031ee23ac401f800b1e6600e46fe803b002618ec044888121723b7443293191c6a0a9c7c084df020605a47af84671ef902266fe8f71090a0afc0308f5f02c2040c71a403b9bfa3dc401f835121722204242878880733dc401c90b911020afc01d40399dba213a000c0031ee200047948623007203046fe849f1ebe09cc8fd850480730004794800b1e66000c7b88eb1007e00e416882dd1efa022400983512172220406880c11bf903460018f711c723d1432587b109020752060c0031ee200048ee8f2881130004794800b1e66000c7b88eb1007e00e416e8f7d0cc60b44311863b219238d40558edd056220fc3ed84c323ae1174008804b04e2442c6fe829525360dec76d403981a238d48648013001b0d44159933e8003000c7b88eb10c8600340008039006638d46fe80891e66479c3f3883d04e63d7c24f80948113190c02b80df04f201cc9a689e30026198c7be84f30aaa030444b8471107a4a0a006c64300ae037c0018f71001a37f4044827900e6278c33180671efa13cc060847125064cb441c8e3524464d342aa8012818309e41758cfd0a2a043a044c00d1bfa190c0018f711e66479c3f087e70f3a20f41398f5f093e497c17580950026130c71a80ab070900360018f711d6200340da819d1e8a3b6c044925d1e6502261bd827700f209b492482d10c8a198c242845109e63df2040c8f31ed10036006847100b61e2c8a592010e2609cc0098f7d00b31b1c7af400d80b61e2c8a582eb240209cc00984db1ebd000e0068e611d62000c7af8b23093a38d401c80591e6602248be82eb1bfa3ca404080ed1ed102265918e350156130c26d8013070a1e6c4478555105501665918e35093a19640058f2926a60bac00984c3056a550a001c00d1cc2019c31a8eb109de000c32d805901120304799800b12ca3ca2060c63501810226006808880b311c425284a11bfa3da40199339036e3ccc041878d0f1642e48a5846b08d217d405880790cfe) (ReplayFast.packedGroup 6 0x185c38180ed0182034431980eb0002103c1f5871b237a19749c588c7104a4e82076c22b1392247c4ce83e7074651f42e4868b103a43544c290ad0d5e3cc49a440d18112181430b8703018218cc075840f01a103ae37a898881a310ac1f895230452207440f90ad21620ae42d480d50a2a1e1c087949301be142a060c6130c0a08a4793842b05620acc1538e331eee035435640bf8e220002058c2fd085502b606f92028117103c20d8419120e0ef44b8406b8112022c03540878b9a02a2035c08700d620d4497406b91f201ac11580ad08560bf4493868b085a108c3e240ad845a08a41f487811245021e4a288f9010e022449740878f6a248c1f5806b05fa249c21683d1084652f449593d7126d01ae3068605045a185c114806b011224bc04388f90422233486087811252248c84e89450e06192428e8587127a1c6c938870b117e3f7485882b3228902a628e91b48117118c491892f05fa0ef4493406b810e02240354087845a08a4044892f077a1e0404340898f6a03fa043c92305fa249a040c60d0456185c117842515aa186a034c0690102246a041c95313921a444dc408180ce52ec10888f080d724bc47c8215128101a6a5d950680cf241ca5d89c480bf27dc10a891e807f42a485685c9007e07f202ec70d0001016e385800080b33c4c938405787fa20ea020d0ad2152512401fd243271500f6291857f0abd00ee1fe814a80670fac11c401d8dba1a0c36f400b8b0a46fa004c70b258215cc39f400385260124146400180063dc40008f5308ee00246fe80011ea6002c44291d72539002e0018f7100020d747a940098012000c7b880331e66002c794801d1ebe12a401d401d80660074799403380063dc432580011ea6000c7b880330c4247e4336403380063dc40008f53007a01040218e351d623ca413c8887269a3e04009844f08823e046a681ad06e63df40018f71001200fc7af84a9006500fe0018f7100020b3c7a94009801237f40008f5300063dc46818881106e1e340008f53001237f40018f710c420dbc030864b0a0a3da42368ed11ebe151c0cc85930bd63e0a004c0011ea6000c7b8862100123ccc325803f00ae016441b88810a0a47147af8f7d020e02fc7c18e610bd6019c236854725aa164a02cc0011ea600fc0048f3300e6015c93d8eb10082000c2fc8f7080af002479980031ee2192c0008f5304f23ca430580131f063e4444082bf0da63d7a01fc0031ee200247998f69007e09f4479403f9ed200fc0018f71092e3e3c479403f80063dc40008f53008a012471a87851e5100de18c92b0801300047a980031ee218840048013265e3df402c801d80063dc432680011ea61884282887f06ee21f471a400980023d4c0018f710c9a1884336888121f617fc71a887d10fd000e0048f3300ae000c01b801d1bfa00047a98637009200fc7b484ad00ba3ac402d81dd0882029c33c8f8100de196c9198e611f1a3df202dc01d1bfa00fc7b48fb11db612b400180370012016c799405d803a37f401f8f691f623b6c2568003006e002479991cd00b73d141c690d2807f00fc75891cd00b500fe01f865b1efa00746fe800300ba3d7c0828e610da23e24985801280bb00fc32d8f7d003a37f400180091e6600047a984ed1ab220dc87d870f098a131c00995351c6900fe00e8dfd007e12ac7af8003001220a4799405b9e8a00dc4438088807f00dc7c94003806e00047a9800308ea3da201bc01d1bfa00240608f32800700dc00e8dfd00063ca40008f5308e63d7c36581051efa39842798009003a37f47998f451f623b6c1ad838d168500de0048f3300ae00746fe8471051207740048f3300023d4c31b80491f6219e40538edb0cb601bc2398f7d1cc23d7c4498230803b00047a9847900023d4c0048f33006e0074758803f00be01a43138646803b00747a280091e66473402b403f9efa00dc00e8f4500123ccc02f80031e52473475884890f2500e643a921a806f00747a28f6900123ccc01b80031e5218dc142921b1efa196c36186790d96004c4778f5e806f002479980570fce475c3f090fb00123ccc00e8f4500023d4c8e682851d6248cc7c0944f11b638d200ec0091e66017c0008f53006e00e400e87e10fce43ec8eb931f010e3da40da8eb10a72203c7c04039800211e47a9401d80123ccc02f80011ea600dc98880091e66017c0008f53006e457c0048f33015a356400e80130d86501200ec0012a8a3d4a001c003001300047a98009050237f423c801d1d6200047a9800904f63ca431782811bfa00dc13f8f45045601848fb8e35007e1e3485c83510072004c7af86c3266e3df201fc0011ea600dc89887ad007d00e60008f53001209ec794862f050237f403091f71c6a00dc1a880130d86040c7be93551cc100760008f5300120a046fe827f1e8a09ec7948fb70fb6475c23c8d92801301ac0048dfd00023d4c01c8eb100820174730801d10661e5402d401d803a08c40048dfd003a00e4758865f00023d4c313848f1ed2129c8e98f8108f248ca02ec06b001237f40008f5300723ac40208077017e3df423c806100ba004c1ba830b1e5238d402787a480bb1b4400ec0091bfa00047a980391d623d7c245801d1e8a057c794805d00ee0b9c3d2405d8012044200ec0091bfa19fc76d805d00023d4c245806b00723ac402080830f1a)))) (q (q (ReplayFast.packedGroup 6 0xc9605d90f686471c34148c89d10120a4215fc539057d0c4629183110e0251140a891712192150a18ac5cf251a10848788c4b02c2082a188c5230e0205442c085408617031404542ef8b72396a175c5cf029504fe2958181027d0b9e1f5954882f305bc0bc813085cb4f5416780d1040d089e1678226855f07d41e882cf040e0c040b982af01a10b3e07a80f100490b361638425040e08340bf85a3026202e415b42c781ea238a161c5b10f4243b215fc53b1e950aee37782938e160a4a15bc06903e10abe2d180b884db03d4136414b87ee10840a54293874a1cf2148c8c1271509fe289918684f742dc278934884f3309406a8f7884e7144c771426d81e201a4612403d8b9600f2130c0b5023d02fe1ab80be84af1c7c00040bf8e3e02fa129c5190b9a46da126c6ef0ea21a242d3424987d64bfa123d0ad0f8e207446292ff0e624ae2120c0a103c108f607980f700d108ee2e5872284630fac9f4872b25fd08be2bc8a70845b1bbc3a0422ba88a1c049dd42298626493c1a983ad24cd088e14d83d306320b1c86c804f0049083e211825d05ea1a2c1ef83932711081685690a910b9080e200898283db0e741cf839914a107761f590d127d102e609891690171076e09a813083ab1734075820a839b16c479092968397103c1f595250b6210c439887371e2653d20e1c5bb0bbd047e08f85ac835b1ae412c4015802a3e3a0cbc0f905ed063e77d85491de5061616c806504a505a613c849a801f003c2644161801e0d620afc00f0919052e007855c8293003c2734131801e179a064c00f0191006600780188257003c1af4117801e0d3a07fc00f069903ee007832681d7003c0c240d1801e0c8a061c00f01f503060078314814b003c1774095801e0b32045c00f0585022600781488107003c1484081801e0982035c00f04ad01a6007824880cf003c11d4057801e088a01dc00f041d00b6007812a8053003c0614025801e00b200fc2132a51003e035803b00ce003c01440178b6215d42dc84fd13c9003e2e9808904520ef4060842b0c0a08ac30b876d001e0bf44c289750aea5494041821700ae027c381896b051e1bd404a400f8ba61db4007822d08560ef4309860d0c0a005c00f8617004a27244b889b50aea01a4040842503120ce436089bd0b261c0c07583ce80d30fc42d8860d0c2e08a438e899f252e1c3445f8fe121621c92014c03b011200a411682290f020ef4052402980ce00ec035851d230e16340448229077a0304007842b0a3a022c2e6822b002e007c014802500d207cc0f88c2507a2469c08092e505160a3c2a983930cd2034446f8009138101a60448069018308ac11480b080d30ef4309860d0d8210ac28e91870456185c012800f01821304a5e83fd1dc614e438d80d1139225c403480eb10c1034617e897512f2117c4be40c18a3a461c2e68830816319dc97e4067807601ac044880d0c7e10146258407084a109c093909d00ce1674417887b0eca1bbc29c80a5011210ac06080b105fa020a060c60d0c2e1c7446f899f0af21c341cf902480cf01ac84e803b0c7e109c2128089010e019c0769478814b1a144e2408392e2085c46b4067901a43c484e8c4b024e18fc2038089045608a436786c322421bbc3f9828b02021a744b888d71302085c058405f8da2167201dc06b018200ec03385c30c0a01ac060803b00ce427430b80570e0602240cc8613045608b411483b501061e0404f828f012a19bc96b86ad0b56017c4e44095845608a48038fdf1c5210ac01a88770dfe425c3619090810701ac060803b00ce0ed4302909d0c2e015c04a40678112019c28e85f10b96029487292d10782020c1e880fe814b183404480670a3a17c42e586170e36007c014818f01a243940ed90371dfa01a42a7815e8077030403580890c1a181411586170452029414686690daa1b3c01d806701161d9423181170e3a04c4872870303b6052c0af870b00121974819415f91da084448b414b8c0a185c381822912a62724075872c82633b8c03341179dc6034630686170e361a5c33a403b845608a414686d5051602243068617045e427401d876d0b0e1c6c068838d0712067c96140d18c0a185c04a40a580d6022406086050c2e034484e83bb076a1db404ac7030c0a007c014858d25aa05148de85410a8a065c2d081e10bda029404a40d18112019c28e80d107a20ff41e08ee301ff183430b871b048d034604480d101db43941e040d18112019c3b2808380ce184c30686050c2e118c28e94bd1dc61ab438d824708460344041842b05fa240410888d681a3183430b871b002601a4385897d05fa2582034c70b1381019e03480668183030403580ed01fe10141168743213a4394044947907820de4000863f08460e4c076807d1896049c045880d25a21da41dc80b101a21ca424940ff80d6427462581270112022c878880d04560a24968810101fe1b3c36191211cc63cd47bf82f70dde01947988653016249b207fd2d10cee439484e8c4b024e10144068089045621ec3ab86ef0a721b2417b80b11312237c4da8971138a0e942bb8fe281db439484e8c4b024e022404584050c7e2034115822905160a3c1e0842301da21ec3ab86ef0eca02c43b440ed803e009436881c281630344058894913020fa41d3877281a3235c17e88d081834394044860d0c0a) (q (ReplayFast.packedGroup 6 0x34c26486a7069107f601880e50c5e12b456389ff0b5e103c2dd85df10e620940f58311157d00c607284ad0b762f8c2d785df10d642c40188beb092e2dbc5f592cf0b322f12018c0e5148218bc561841b095a16ec5f185af0bbe21a485681fd02aa055c43687bb10d64dc412c864f0a6a25bc2a385790e0e0c445e283a517ca21040f485af0976038c35888150a421fe43be8853025211340e48031099d0396072862f095a0b541bb86490c8e531a324c6470b5e15e4188844315ad191e2bc85f5840a26ba1bbc2d50c5e12b42dd94ef0bbe1ae44348377040a16ec2ef8873104a17d21bbc4ad05aa102c07285bb0bbe0bf443494ef0d72081431784ad0b76177c439882503d62b6455b8aa30d4e0dda16ac62f095a0b542d78af1088a31ca16ac4ad05aa16ec2ef834d840a21a21a4c3491d210b56256862f0b76177c43481c5a15204cc579418382a6060c0e28131069906b601b813081cb06b431784ad05aa03942d78585888a2a0a072c4ad0c5e06b416a854701ca12b40d6862f05aa161445480e70c8e295a2c2c5bd0bbe21cc41285848c8f0bf445480e7146a1a9c45480e714420dde06993de85ab28242d783771415039620685bd0bbe21a485681fd10e6209443590b11152039407381e9151e0fac3a782490f5e0b5440c86f10231191662482b91719166606991708933125c15c86910b321262321ca6f14ee125c517464187d218fa310ca29148e1884526463f8af20e9ca8f463d87d2103c9d046378b5e0dda319c13f183518be05a84ad0b53174c3b6813f0b5118b64098854835b29c45208a6f095a16bc20c81ac89eb173c0a680f501e2030415b83d1019a022c10544ad895a085410b84f513fe118c17e89fc89eb174c0c480b5027e07b41e0876d203e0c2e2e78523029a02dc07a8103056d0c0651681cd145502d62e9862f0169082687182b8829b173c18580cd060104fe2e7813f029a033406282cf011608220a6c5cf027e05341678300895b12b40c484f504262bcc5618af10b7215e42d7850188321ae4688876089eb29bc5208a710956281216fc2df06cd05361fe814d03dd12b62e9862d042612b46208af10af218bc25180b5298512b631685bb0b5e12b408fc5bb09ea140205ac5cf0e86167487892f5016a047c19c462f8eda101497a9193067118b627a8a6f1482297c53885af0d72128c25d88490956159c2ba80df140a29b429185cf04121c842ad91e301be146c16c8da08c572b84314c579094518963868a5e8c47310c11792888c4316e424b405381f63a42027c24f00a6013c74842238536088a30fd24506f6158218ec5811ead02969bf829b04ee097c88a939b00ce0c74052461da52e2992111c26704460f9230dcad916220734573431b94f631349a18afc84470c6c1348222858b5444162461788424e540c483c3086d12d62c084b48a7f012c023853e896b00b433984b48c272b3c9678abe80531c5c0144037830600da306cea91bc237bc0dc8df48c1716c42d78a88803b1b7400e86c0833b3b14709819d1e051816165863d058917fe2d885af17f917e62ee8d1b10d117d60e58b1086eb16ec1ba45e783962b7a2e1c57515f916b62dd94be8b5719dca7845a98312169e1e081ed1e8d16162059466890b121423b8df6890b3d342428df08abb42b41f583728aab3dbc79391dd1bf514d62de94b483db15540f685348aaf2b4c8768af88aab07b42a245538316060c0124545874e0e8c527454385920b2c13b929e8a6b297c1d28c0a8a5b207486a84f128bd14ae2078869270e21ca293c36123e646f2285c3130721141620781ea8a031d8426c86b9252e2f4a27ac4192a1d139e73c87cb0a79136e36982c889b34a5c62144d7a52e3182262c17b0989132e35390d889931a9c43d40c38b9e109c106820b0302030a263c127118513160b88024895b15e468844ab882e039c1c2446d82e204d40f14305860a11b404a82f48953025417b448b874e0e8c52c42578916095a090c12105e508ce11982350ef50d6e293835a894f108c3f544a38b76199a250c5af193d127e9fb88c088d30a6c2348c44893b16342f6449b915a42a40998c7a81b3100406c44978b62177c87c82b8892b1c345ca448f884243aa246c70d19b5122e3868c568913171486a446d8e8a447a092c125004911a6211947e88cf1c3462e445396ee04cc5dc404d87fa0132228c6b50caa1d6a227c5b9151511061d288ea885b0ea49448c5680bb0174632442b87364ec2126c24d0e9d0fee1f8886910d642a485890b7271654243a886e30c9e189434686e0879f15e49be43bd9492111454543b98e1a2ba2026c1f503e601340eac42503aa02bc8d2438d98960584878438b8ede4b32111c0a504450e1635c84fb1f2d0e0e870929686f316ec27d84bb0fbe039c35c84f4824304841bc43818d7243521bec3a710c50de603c819286ef13ec35c94ee86eb177c439882528f90dce40e8869115a10c423087370e4d0dbe18983ad27110d7e1f58a9f214255221aec76b0eed0d6e09e943a80bb1c7c02e435987b60bfa1aac529062d0d4e394874e869f0844a3e434d824e3a421a3c13121e10b9684d92d507a60f4406680c505c90abe61280d501b604d41574345872a07721a0c08d03c10c2e2e7830a8673173c167830b84120c2c1804335938e1772193d2bd15a9) (ReplayFast.packedGroup 6 0x21ac8588869215216bc099809909ae39c4a3a83f30595096e033867b0061019e2d7825b00ce14b42dd84190bbe096443486b9215215e430e431ba15207e418d85770c39019e12d803108a216b4033824507eb16bc09f84a3158109162f0886b21620bac30940678062114412d85ad0bc221a485485af0266019c2dd80990842429454f8b428133128c57340678bc221a4854813309ae178443490a9026621ac85885bf0842173c946940b0416060416582cf00ce0fd430b8099048a136c08945bf8bc221a485481330c3516b62aa90e50b5316bc2d685e110d642c423185a88b5b293400f8bde8b5316bc15c8301003e2db22aac5af0bc221a485687df10d642c4854861d09ae007c87690e51821096e2d7818904b6159c296833d8b7610649b885df0e0a21a419e84858aea15e4503433da15a538ca24425b806211442d7825b075217d42f0886b216221a4854818902662b648768b1085970ae4137d2cf1709096e01884510bc221ac85881890752184c20e90eb10d242a4856842926924e2c85b944901be018c327826f1eae043c08880cd04b649b4797426f8bc221ac85881890752184c43490ad2892054c854938b0e0a107487583f7079616bc2a386d30daa0b2c1378463239e1884a5085370a720ca4242855512e62fbc5e384bb0dee0cf2165c39107be16a406982ca8b532cdc15c8b188ac710fc2aed0e50785132e7ae82db1e5d114626584510aba13fc27d857914f515762658451006214b42d7841904b21ae42dd85df10d251a410285c288a300c41b2c767224239748e7433d8bc221a485485bb08a207a420d90b727160d9419e86b10dca0554316452d8af215d452145218af227fa265c031099613dc3b3940f239e43f489092f1087e1074a0a83c3014619dc147801d0cc61b7218bc06b062d132e265851b1ec1140e20c89fe89971d9c01844c98b7211ba1ffc3e907d62eda1c2c419070900560e8801484570ffc115446f8b5e27e2137c61f04dd06560ca860c817f151c05f4443842611ba12dc07304b50f3610b8504869b100c26542c184fa0b02162c4230c310a7e3ee829b07ea0b120fec411079904a62068610816b084c2fe403183fa00c4094829f016a085c54184fd14f102d614f80b5150607f45fb840b08862c142de849119360c4461581eb040a207205ac1fd053e04a401884fd17da102c53c85b90922322c05a844515f50a7e0fe803109fe04a427d85d3231e29ec2bc829f2a4a324214fc03109fe04a427d8a7b0af2174c8c78bef0b5e02d457e85bd069a1772094c1fd09ea13240948217042a2822094c129099213d40fe829f17ee2a0c5828c9b081616f4248c5b109210a7e09484c909ea07f42dc829f081a140c29085ff09222ff2290c40d0fbe42b440e81eb05fa16fc1f58c310b322eda281c40d0b722914544855d0fbd0a7e5048ac7298e2c2c2058490846f16c42d64129899213d414f8b050b7a07f45fb840b13ba2a0c2388031074e0c4461583e703d6184486a881d103e140c0ab81550d6e1acc85690a90ffa213442581ff29ea038438387750ee204a411b86f706610a7e2dc8031099207f4290840d0ac60a7c188844516e62f241d383e90a5a07aa2b1c4c9088a2912290c4c909ea07f456382fd053e2ad2264c03103fa13d427d85af0ac613242d485f9081a14841f583771805148620685bd0a4117e627d8ac91622102c17e83eb074e2adc218881f21624b3c069917115b116b61f588628b5307f427a803109f6158c26485af14162a3c1f585bd148e102c1b990a9271e23a4a924563842e085450544c98b5e00c427d84f503fa103c2648563159216f41be83e9053e2dd22b1c4c903fa00c427d84f5081e16bc14f856307d20ddc55b45638b7614862d7837c899f0fa41be43778af20dda264c1fd006213ec523829f096b0bf451a429f880a1a9c06984c91d220b2416588870a760a7c05184b489230fac1bec57906f9110e05a85a885f70bec63984fd18d10bee27f82fa83fb00c40fe844d08861244018438387060ae2256c2b9145d12460c4849109f631e4620813f039a3062248cc7f18860734319445587e21a4442841fd888600c40fe845485bf105c0f493ed02b20c341cb87c10f864f6c3bc880905bd11560e4849117c62bc463c8c7308aa11ba248c4fb18fe2bcc237886b21624b3c15c8c1b0b322e7a0fec0310392110ca6181fd17c631cc2dc85790bf107f627d81fc888700c405a8443089b07241098af109f62bca221c0b5088631cc578844517c5110e01884fb016a07245798be5083616bc117837786060b74983434981220442181c579225107f60c48622839329bc072c4fb14e100c625680e50062072431785ff03fa0c0c20685bd0bbe21cc41281eb0692072c5e843498b7a177c4398825081a16640e5864116f50c0e2ff8ac7159e103c2dd85df092e21ac4398aab21622094069949303d61a2455f93df153107f652689ff0b7616b42ef886b10e642c44128230839300c407284ad069207242d783110af2110c5e441c9869200c40fe840d0b7a1d2407284ad0bbe22a4a77886d10e6037c3dd8783104a07ac1888579074e18fc1f48b6b01a6132474886ef0a76049c3a081c900fa043418186a70a361fc45e58bc70a72158c358866b09221a548234349806203942568a450b5e0dd41888a3c85ab))) (q (ReplayFast.packedGroup 6 0x44dc0f5831103da071c5be406b835a21a2029c743080a108c18983e505424854134826701fe01ac02980fb0d3e08a200fc02f030a084c2de85af004e0d5420682130b7a16bc43490ad226e007c2bc952506fa0fa45cc401f842621a485690a9216e4d2443590b104061a24a49857909e6007a1aac2130b7a16bc0d683ce860f21a44358307215a42c48b8913701a619120c2c03103090d3621182f725ce099c03441f781a60d320d6c423215a42a4a3f86e907aa0a841338069035a07da183c86910d642b48589137189243b46054185830a00ba12ac0690dfa1be407b82670951061610985d3030a1db487880c5189616f42d7806904aa21a42ee846f045d095685690a9269242dc374826709e613620c2c21321ca0b442d3856506ae09741838f350fde21d40c282550cae3f42067caf925d62ac2063c677014612e4735828e806f42a4856842328fe4e2c37482a30e0a09a40358355010603fa007c74308460a6c201834d001e033c06380f7004a047401b4565878e145c7a3430587520f2c122c29b063500c60178305289616bc018824515da147c3144245a89600c41e58aa8806300c42aa40a585360a7c18d841f21d643f41fb8203014a1b144654031883e43ac1fb83a900620914556857907930bbc56c4245883e43f412283c9098f0fdc87b919302610f262d78267031603dc17982f707be1abc366839102221c14048812d090a13fc18e4245883e43ac1c985af048a473c1e484c6860b00bc2aa8305005d158e20d8244853f034c14f4555883e43ac87e83f721ca43dc8c983c302622b8c07b926b0a431b3417b43058836084c122403181a600c2122c3f70b5e43dc8c9813104ce03dc17b86af060507f694b8ad080ab16bc0134031853644543028005060900be0178031048a0154522821305d62b1a02ac05505d600c202ac03103fa091450481e9083214848478a330532423c5198c4b024e0fdc3b3888b087e1d5420e8393282a1bbc5318a55061a0fb402a452183fa0914018832f9512439452a81cd14c60f2c50f41fd848a00bc10980310a421d9ca078c4b1116448421f8ab5024e10743778393282a2b9456b830d07da0cbc0fe87fa8a4309140178213160a084c58594c7026622fc85890ed21ca2b5a18ac4632a1509160178031048a14843b3859d2242503c62590f10d121bbc09380bb062a28a487e843f083a0e4ca0a8a3f147a0fb4186832f1002210c2b14315a1e202ec62581270ece4484377859d0d12503c18a8213155643f421f841d072650545608abf07da0c34197880110864b345644521848a00c417585210aaa29322b1d2cd148d15562318a29057222b48549297147e0f2c50a452da7de0802290c02f04260914567852108c62aac1778ac8848b00c412284558ece0e0e21f941504b10c068728300848b00c4175824508c600c422a83830a5a28421c1c52d13fa0e0c501452d8956114226bc0a31425115622a84ab09330f2c510424580620bac24c802f08c6084c2d784d715da0914251851f89f62c4226bc21309ad136e55781cd21ca2ab226bc4190b76135c15c88ad215204cc3af870d15cd135e2d78ab72a162abc265c4fb09451266017821308c600c422ac18908aa09141c38b1088ab0f2c0c48aa3070e04cc2a6950a88a328d4547854d0c390fd627d8a0a87e7024409643878b5e16e41bbc4fb0a010c762dd8d110eb5007600e86de86370fdc069878121464a02137c4ff09f629ea132c419294509662ce869f281e013c8908699005a0fdc87e841d087e43c48c983c3026219c4132808f051d05de43590b1259e0ea456b402f805e00c40bb8259148a2ff4a348ac70ece4d0c33d8bd684b305dc017803105d609643b3826f088a28242bc8f3d1ed509be5418b05268619ec62a4259993611145854177805e00c412c8a4517ee16e42d887490af21774944886910d62f5c85690a921620c6ca24938b259e054c382817717910966018802f04de10842e7818904164a340c082cf083216c412c84f706ee1ae427e9129063a537a1bbca830df6315212cc4190b76177c12c88690d7242a494b8c5484df00c401784190b6209bc5048b050d720c0a137c4190b62111454185792686110ca8a851f18aa21ac3828153216205dc9678c2a805f0ddc137802f09f61144523845518050dde018826f005e114417584fb06ee2c44165856486ef106427d85af067a0ddc547433d85720814456426f805e11441378030803b4c7400e426f89f609bc2318bbc84df118c27d85af05d6026655b8a35088615e4435809921620ea4137425b8b5e1262122c5791421007e630801f151d02665c9801f146900be01784510062026412d851b048a148421085cf251a03c4105808b063b026c0668112863742c40c483a90c25091612283a907e90266017825b0a3616bc04c856708324dc412c87050d5e1ae429182cb0b9e39dc39084ca859715e45054099813200ba12dc0990ace16bc2de85df10d242a485694492716054c38285608133146c18e406793fe15dc562402f8062151c03380990ace148c12d84850842173c946820b03023d8439082cf020a3cd40178dff09060e1a12dc5af013214b412d85bd082e177c29a886901ce0c6a12dc56703120cf204cc0670062114412d809905963a942b142cb8b52091204cc25b00ce00c422885550bc2) (q (ReplayFast.packedGroup 6 0x19dc2b242698b5e001411885bb0af2177443490a904d22bd45f3837918f509a605a93fd158508c6002823128d2118c134856d0b5e0014165818b8e3e062a165c2c7098d09a62dd805510d221ac85490b108a60ae46038133194908c611885af0b7615b42ee886b216221a485480b500b610741d4888b27fa184a118c5bb08c60154434826911161074118426990d642c413482bd8e3e017400082b9092909a643590b110d20ea412a8c07040a2c5212ac2b9259e2e1a118c71f0002123410283b880b71c7c02d422d95ea2e849448468816b106c05a418b8b764a242ee88692152016c0bbcbdb02663172017d3fd158100160c5800504620c4452a802f00422824116817714de51f440e90a9035a4a5c5314231831600140bb8a6f0c162a240e5822d800a05dc0c58a6f005e08540108a0883970fac20785bb2a4a072c1b9881f215242c41a994f4831700bc0108231045a00bc0fb80050316095410b8269156a2b941f482ab8f7a5522134c5bb000a062c1d3821726862e441f490d51a1a18fc40e90ad269213c462a4231800a062c116823084ab10242068ae48463085c2dd840f0922316c9a18b0a845b00bc0e4818b042e001401780ff07fe0e9c0418d0d298e088e0d6881c831705dc002802f0446084c0c54223805e00840bb800515e205dc002822326863102111c02f02ee00140d688690886072463c418b80422bc20bbc005005e512c197802f083e05dc2e7928d281604aa0bbc18b005e512c0bb84f7000a0b4405284c701ee088c08884fd07e5062e002802f0316107c87e8767065d062e0178021005e1554017841f21fa1d9c87580a502ee001416883a9044613f411685b10316322a116c5790b7608b42ee8ad7161608be286886a8317131c07b809115c6062c03d41678836059c983422d883615e418184f1260d07f637d8ae482ef05dc3bb802e82ef00bc0108767000a0cbc3b38005045a084ca638b0b0b7615e40fe81770bb108b6017952b0aaa0ea4002876710d221ac858822d16164b3c56b422d835a00ba111cc9b160a27745d885b107f6110a0fec62915c904661f48082800b00142e78509005d020e2dd840f06f9018e3148b8c801f146c0518112800b003c0028063005e020c87880c51896046424281fd00d1046687880c518960fd42d784a30232280a041c5bb140a103c508808313fa0ae445690a90ec21abca7a83f525d6174c3b684850e62439428d86dd203e19dc1e340838b5e0fd4153831501fe128c5014063805e512c017800f000a284405289fd057222b485485bb07ea020c54f80631405020e24b80a513f900160028215001e00bc041944b089a43c40628c4b289608542d781c914be128c2ba806913ae07f607b851b0691072687880c518960466034825501ee448443d86c5069902660a7822d0699020e0028215001e02642318a2f14ee0ae445690a9271622dc42288b510861a442d785d30eda020c2eb822f0aea1cc487292cd13ae02ec28d8113203e028c1e3409988c6003c04c84fb0932114204cc02f08c600142de800f0aaa018e2d783a90796018c5138691057222d44218a21064a4b32031ca3b14564b3c45b88450bb215d42638269025900de51d82e714590016002802f0132003c01b84fb00c642a40d6861c80c720740e4947d0622295a01bc037083616f40f485af0a8e177c9b8853510d221ac43990ad21522104412944900c606b431283e925fe14ac2a283210e0e0464408861d055a0aac966403783ee16bc01b84fb146900de517841b0b7a177c9b8837510d21c345158037145900160178099001e16bc00282a7044616f42ef806b03f9001604c800f0b5e08c427d8a3509f6026401785bd001e16bc0028a8f0c460d7c5324231883616f401785df26e221a44358873216220940fe83f90c8608c451d41fd883616f42ef8873104a21ac85893710c4a08c43868a6a813300bc007944b014a02640fe822389f62a3c15c88ad035a11420fec41b0b7a16bc2ef9371092e21a438681eb835a29aa04cc0a50b7a16bc51d8301075228ac04c92cf21f211ba0e1cabd21da2ab20c1c6db0dba18c4356403187aa51fa007c031001e085c2d7801f8af24e12007c031001e007c0178869215221cc4128217081e07ac0fe8183062216ec20782170b5e133c15e418390e6209410b840f03d6034c0fb91710bcd00c6018801f001e060c9528ae0801f088c10b800f003e16bc0e184fb05964e1215ecabd2a165492134c0f704ce062c048807a8447003c01881838b5e15e4041c5bb0bba11342ec400f801e085c439882510da1eec00f802f030618f484782172a16020c1e68aac8307085c2d780ff0b76103c267821709222af207fc42308020a6c069878121b2073c15e80f301ee0c649c88024801f00bc018801f001e2bca041c40508460c4c0299215030603fc04185290e2e0c5a0c1c31308461afc38c82f70a160e2407b83930305003e43590b10b5e003c55882b915f2210411184e2845b04f4114c0f301ee0092111c86b21620ae457c868910f61be437e809518960d340798254801f108c14d8203001e1e0415e83130aad071e116887a830b084c2de85af060d009e12e929f05d9001621184010536073c9f9878101e60014111401f806200bc0c2801f03ee084c2de85af06aa009c20682130b7a21a443990ad104a) (ReplayFast.packedGroup 6 0x8c454a85b30579077653a8a6927f216640ee86f514b50af653a8fdb0b32049c76f8a5a846309a411842bba15204cc546426994ea095e17e8a4a84ab02fc5484231a11e28e2116c44514e108163868a6283fb53e469f8d26838f4394515418b8042046608d8dcb023229a208dca9111aa292208cc8d5147d020e38888ea80b7104c388885a8023020c08c808300b651a400f80050022062c2b681c70236439473d936f02ba303a08dc5970b2a046c62041c7823e016a0c5c11f04ad016e0418011000a007c0c5856d06ca071c0fe805b27ba4dbc0ae8ae483fb4f7473d8ad6838f4f7457841c38ece09620c5c595160e4d0c20d8c5700b630b411883cd07420f9c40e90d5215a1abc0ff80df031608145fc418b869a312a0a5c6690d9e071a041c0110b62007c0028c9f0106084c8728b0b1862047c46c8c5a8237372c0ae811a810700442d8801f0b2e020c5858005193e02fc08f8c5a8107001400f8c9f0ada056c20d8e86802300440418119a1ca001400f8217042604640a5946918320c0446c8c408297084c10b801f15e22b5c46c888b083a2b9208cc269160d020e0088119038600440a58119003e001404183e905aa2eca0a5c119003e00140e1814b18590466202801f000a08b40c5811910d242a46e581fd28d2016c62041fd823221a485480b515e207f43b383ab27fa10ec563422d803e001412a8269023221a48548dcb045a51a4620422d803e51a41164269a8d231d212ac405046215b405a811915e22b5c43687670f060aec3aa4231880a31d46168b070ece503ca25843d17662fe420e83ed05be315a008c011003e001410b81c30396327a008d0e5002108b602a8230831731d42bc842c802308b4109801f000a174c12a818b18322b5c21090eb023e00420c5c56d0426007c46c8269023e062c62d429d8ada062a134c56d03162c2a12ac00518ea327c6168b0702ee4b3c64c81d917f108c65f1813318e508b6002801f045a046443490a91b9602d41188ad7181e4ff402a8bc88463001400f822d023221a48548dcb04620b0c62d4231803e001411680b50462046443490a905864ff402a8bfc84630b0c585422d8b76327c616822b8af20cd20a8c13103e9047e16382cd01e2030415b806907a6033409880eb012504662db859e80b70c4c0a8917128620eb4115402f81a60eb412190cf0c060a7407d808f04c6494200fc02f042e16bc0e18463005e001402d82170b5e007c10b85af0c7a085c24a94ad0871016e08f802f000a08b42bc840f042e16bc21c91290e0a1abc02d811900a6108c17b838d0a15046610b811916ed016e10b85af270a21ac85884390e0a016c1628b2705722d9a02dc05b16ed08b610b8637030b0bf45dc401f9046211400f411f805e085c2d78005023e070c0c285af042e020c1f4908f170d047e01782170b5e001408f81c38ada1c2c21c411f881e16ec10b811f030b085c2d7814b87ce020a08fc4911875046e38a8790819f0e4c38588ea80b70ae4603405581f20b32017c00500aa00bc1098185019e16ec231811f0bca03e4166805b21e2312c08d936702620444031c079032e1efc366859c80b715b42d7805b09f61764031886905de42a46e58c4880b71364870805a823f15b408f83010295047e2b685af023e231442285d909f6310c46c90e51835052e0a58be5285a016a0a5c14b17d60bbc5b7418b8e161102067c00500aa084c01781850b76062c109856d0b5e113431580ff0392033a0c5c2130ada2b0c0a58af2830b2bd42d7818501f231ec16684fb0c5231120c2c5790b762f9c63d814b8b5e0dda017c055000a00bc0bb814b0aaa05dca25821307962aa41d4856d0e16029422083c9155905de1fb91811c9e03e42f282cd239e4d9c118923c8297512c052821315722c542bc82ef161900be1098177005e0b2c0a540118786118c008948a8297439421090eb08c6522c2e983c30023052c26385a1002203d40479295022201e428d86d5051e164c73592ef0a7900be0c28455042600bc57688d921ca2b7a017c213005e22fc85882b908c6136a017cdcb005d061620e888b079615b42db82131552118c1d485af030a1764975886b2162070a0c2c3cb09f62a8a0bbc18528d2118c16585af0b7605dc45f88c5216221140c584fb05d1062e5dc82b9194905de94b8176830b15e45658387161904562f28115032e0f541bd918082ff231427d905080b731fc15c8b9e80ab16bc002818b00aa16ec2bc85dd10d221ac85490b1030a03e42f2846302fe372c11690f125ea0314075805a845b118c166864482ff16bc63d8ba125120bbc6228c83058e05fc1a341858b5e00140c580550b7615e42ee822d030a16bc2bc85dd10d642c443490a91b9602d45588ae10572072457c418590d242a407f81f7030a5412116c5af0b76177443590b110d242a48568af5045a4a2437482a70572311412e8c83292a014c1e34055883e43f402a80f90bca473c87b811b026201c4118c0790a42044202ac41f111602942d785bb00aa15b42ee886910d642a485885af1b9602d41188aed05722aba118c5af016a0ea41e581c305722aa202ac5bb00aa21ac858841f1116029415e841f111602941d482550ac62c520c5c5d3000a08c42bc82690b5e062c1738301a1e2031462582c700d10b9e231876d1ed6164c28d90e5003a))))) (q (q (q (ReplayFast.packedGroup 6 0x766a2d81d88487106c11141c7a58222fc85890ed21ca2942063c0c7038e0452111c54d2581071e28e8a6f25a229dc7718a730446281446a8a410832071a111c41b14de4b4453b8a73038f118c51783f1258222fc85881c683b316cc15c90ed1455031e08a80c703b2173428e8ee3236e2a1453c845f1505076628e8a09081a4b448728ee315122954542851d25821bd41d1870b11821e0c39e873b143e159c2b7866914f204fe05184b6818f118c08a801d027e031a0cbc1d9057104fe04388d50446065c5148a4d0b8a0ae445690a92572372409f8258832f2354043822321ca3ab409988bf2162071c0cb4223896a291a063c51d0446031c1f581c7115a3b8c85490ad081e4b045068a490b924e2c85b923b0e0a1abc53384231446097489782f501be0f7c29640c784464b445268a8f0a3a031c7718a92818f284428e9271118220248728a5d0c2a29ac513825d08be04b42c580c68447088c1f581c7115a42a409984b4838f16cc15c874f0dea071a111d2d1032f0bf451d4189a8120ae208cd0e514a904562318197044628e41218a95150e062452580211522328c38582b9115a42a408c875b0d5e04520c4c19704462a3451c8243152a2a1c0c48a690a9a37220c4c18907522a4452d86f5285a1d4a121c19728d2088e5078197044609a454385b3057629a491d88bf216243b452d8a2504860edc85293792afe53ca15dca0f0752296c87688ad215242dc54686b9060a292a134ca87032e28e41f886910b6607a415e8a5b0dea1d4c45688b3117242b485487ff144a09a4534841307320c34196881884d30fc420e92a907620f4c1ea83371d26037c16e86af05f2292a111c197152a503c54a8a39141e065c2e4888b083a29a43b3843f0726101ca258a4b03d21c345128ea514b6099418688bf100e1d8c16d8368832f118c0cb8a95150e28e4134869114ea0fac2d98223149600843a888ad2152015408c42238d22088c53a426994ea283c0cb8a95150e28e434883eb0b661d4445690a905fa292c5128269247629a2154c25105ed09a62d98751115a42a4856842304ba3a4c9c586af0e0a44bc17a80df07be4fbc46742238b660fac3a882bb1159065e8478223032e29d40e48a69279a09a4010871f0e1a40dc35083c084d329d45348409279a28e41f48a0f0b3a312c89081e9024e1bbc97887f31f4a0aa451293830276296c18687991035065e1118a7514722a342e2826914d24f3438692b911822024512825f059617940a9885706da296c12894450d8a065a165ca7507d21c3495c88bf0ffa283c625813b03d2049c1658a5a84bf03dc935825f0a410b2e413830d114d09a60e4822384d228e2102c0e710910076231801c80a728fc38a8a48806f2a3c52b8a650b664aaa00ec03700a60d7400e8a450ed6052487e8a83141210741029420803b1dac28e8223003a05242f88a030b9602fc506401d8446462400e855c84b31c2c524401da3120edc111841b0b921dac28e85f10b961c7c0008259003a19dc14482c5022216cc06f81ff0f823c6c12a42c58e162a4a111c76b0cf500de2318053006e088c46a8a0914de14749688a89058a3b8c54242c58b920d7c5318e7b14aa0dbc50f42238a3a088c51792d114ee235450285c908360ae445690ad21524d2437492c1153e037c5398a5f021e0444005825d04ce0334053422384464b4451d85b311aa0b2a111c3e911aa14749688223081e0ae445688b9215a42a44128431059a04eca3e82c4859b03dc935811113f601cc37442c5872607b4a4a8a0082770ff4728813b02a1088e28e8ee321ca2a4c73d8a5c806f00dc08dca6f14660bf4522403780a6088c16285b3006e290451483eb0d22103c3a888ad117242a441292c12a92046c09fc189147d00de3a482cd145e0fac51782d5146e062409f8037145a07b4515903510390b5673d80bf1456013451642cd85fa0ae445690a9026629c2162c5b3058a290451489ff07d6103c34881dd0ea228fc3d588ad295628f41d68e5107fa00fc09d81f504c604c2162c5b3058a28bc165c9fd0f56071a162c2fd067a281212aca5714a6117c52c422380a64b440fbca7714760bf4526405388c6014c5438a3903ee088c52d944b152a0ea453482c5141e008412a42c587e2107c1b182b88447014c0fb8a8704460b140108176858b283c54a85b3152a28e41f6841f0dea484c876805914d222b40d68a908447014ca2581f780a607dc50784210446296c8528a24844707dc5078a3900a62a1c1118a9514961bd43a988ad21520bac9fe8a90844707dc507946900a507de5258a3900a62a1c0fb8a950446296c15ec3a914d208c62a6923a844728e41f8841703d20a6437a8753115a20441868a69079628920fbca4b00a61d9c0fb8a5b086a29a43869421151907de525841703d222445348399061a1c342e48265117e1f04403876326920b841b441dd87d24f5a029c053150d062ea41947c80a708c4029818b152a16cc54a80ff03b9062e02981f70461014e1188a7514720fa40298a95057222b445c88252a9229a402a8a0f05e20922029ca7514720fa411882d100a60c045349549103a42a40c5405394ea28e41f48a0f081a014c53493f9290904be09792b880a7283c1188a7514720fa41118a5b06de014c9e2868a844729d473d947d04462a42118c2691472) (q (ReplayFast.packedGroup 6 0x47ca03ac07528710f3e3aa86d30eb10f263888a02876f12b4537433d800a15ac19e4309881a0c221d6ca63145a0ae453543ab8a1e44e21c6c4df021d0e2687094f4870f153c781426b8d7e09aa090c3df02410e0e313867d08ae1a4a1bec3f51411016e9cf8163215a21a47e9951b0b2e175402d4379890e050c71380c5019a04c4262808d03bd088604b822086eb05840f24365888a2a3a1b1c3db07a240ba1acc06f014d0d26087907b02250cf60088a0c8057105c015425b802229ca0ffc35902ea2afc0ff8215178a39541a441ff83fe44141a441ff86b20d2419e834906b22dac0ba8abf0b7a10341f4836317a20dcc85681ff25ae4b5406f8bc90176096c27b94a716550d8e84e834886bf21bca8d4359a1820d268728a3d0022409c8728a3d02ea2afc1098bc5002210342de849118a62f4201fc41b007d0766688927082ff16bc184417582fe07640ba90c1067b39545e2417583b20d240ba8a3d204e00420bad46907523b1c0028011148a182c5248a4702ea28fa157c60928a9076623181d91caa0764872817f16fe0abc60c8c1b026622fc85882b9213a30820ecc463069251a4872902705d6004452a833d14b210640ec4349a1ca05fc52880110a2a0d241aad4bd184a03541e8811f04da04f41038353a7f6042a1a4d0e502fe29441198010868f0a340019488867315aca68432581c2044218acdcb14bd05fe872832506722f242d783150b760c9c5e68bcb0ad605fc46e4339855e0c5619290e5147a085c0088c5306290c968728339068e0abc19386b905fa118c5c38b830ad61c2c2d78324868f118c17e8b84867343941a380050022295452c8339067a423c1a943478692314c84f8347042e0d4e17e8a2a868f16e4205831109220d1a1a4cc5314ae24d461b434785fa2e2a19ecc31003e297219cca57070a04cc06f88bf21620ae422f8a2b14a6146c4ec432f8e3e1234000432589f60c720bac56b099504de212831322ce0ebc0ba936d058e04da18bc5b7089d0c561838bd086230c1c52e4309aa3651b443443078b62072a182c56b2a490c062e9921f0b263daa17fc51501ae1aa4351885e857b0c34208948f0f510a669e982fe852b145406a810e851f1bd439e889f1142216485885508517105c85a4269a5aa051415e42618a2a03549764125812e075c092425781e65102119c26d029908161e98eb6831705140f0415780ea446c9b041399c2a1204a6540e39c4a06f483840e181360244012405fa11e017a01fd0ad04d200fc9a4826301be03249538024818f146c088405fa1ca427402f40c381e64b9a03fc3190272024a03bc2991021017e0e1805e80c70fb43fe88a70ef1017e02f8b8900fe2e5c1868a3927f2101403192f528ee464c19c8bbe80c72e5c5c48a3917462aec108818a80bf01fc62590f125ea031402f8077018603e42f293670222018c034407780ee05545a6407780ee01fc87880c5189644842ce869901c501de03f805f21e2031497a8c4b080a464c03482cf011e044436a829480bf101407094bd018e017c55382111699017e87880c5189601fc1e0804f00d2023c14a828b00ee044436a805e81c700b40348671011e0a52070c07f07824fe402780e101c6307c52d8c1315ba0fa411c40e380fe013c9fc83c101c2038c07083ed02ae2bac57b840928b21c3440e90a927ca2c3a0abc3ed0496106c2e48c4721aa10c440e8c5f215a13cc9a440e394ea29a40c58a0e81c31d0c87892f51e320b9c15985cf0672098479f407f91220724070807f169903860718405297a0384063415585fa2cd2071c07f278a0c040aa8b8916f22aec1f380e282ab2a9c1f48205103a42b49a48b3501ce2d8a013c41b215a42a49a4944901be054c89793e1004d01fe0e4946b009e0c0420294bd018e43c40628c4b00fe03845f48af718ee106463e80e70d7212ec0348263011e0a3c33b84d309f22122070c3010422038203fc30100fe2fa457b844518f901fe03f80e1959a0bf455d407f881e013c2e48257060a2de44bf8bcf07d251f440e881f21aa04a485690a90ffa055c0aa8c0126924e2c35884f10d6a03843838233000e146c6258bf3024e15ec19884930bf601fc3be4305888a0bf45dd425784ae28e2181ce6b09d10bd6050858f03cd0bc617881bb034a37b2178ce0903463be2177c8c90ebd0ba608f83c0853715cc14d42e78e3e503400042cb8812084421540e385962eea070c0e301c2300216fc3a316790b561d38432852b0f040278294804f108c01342cda4ee0e42027c405257e013a07ec0a101f90b2e2ed820485371c2c76793fc83df09c41c840898112078209bc0f1013e04dc0ef4147875e051a06cc29b11c2100406c80d303de1ecc09a8228828305040f842bd82f2077a15dc30d072a525a134c3df06b1095621790308443023401241478626511a09bc137028e0092102d2ff0862102c56641198732442208ac41b0a05016637a83ef00b1007606381150ed6147496980c7022a052406381150ed610fc1c9908d0ace0aec00e8a8514122a24385927111821e0c39e86f5023100de35c8204803b007408a80c70ed6423415d858b025a10fc1c9842921ee473c1ae90fd21ca088405d8127083a00dc3e88269097613e43fa8309189e1bd412a42bb8ed60e0a134ca8f15262844526877f14d509666e590ab2951) (ReplayFast.packedGroup 6 0x16c067801b002203942c28a4481cb006c20d817f019f006c10a80c78036016c0088a6f0b5e096c07281d880c70014008831706ee2a3c38580538dea0fd200dc05b00a6006ca25801100c628440028a0d21ca47b4500833d019d018e02d800502ed017600882f5000a2a3c16284fb0ad60c72016c00500220c5c17a8a33146a050451d401b80a6016c0028011003628145048a0d08c6103c4fe82fb21ca280423189fd140a103c5068c4b0392049c50191a107821c7c1e48dcb061a362c03188be8037014c02d80050022142421380f90bca168c2da815308c6439408f801b024200b402e8a5d14aa29645158189149d017602d801105ea001408a805d150a29bc15e8a6280bb016c0088005018e0ae445a88430d22070c13792eb00ba2a2c53e84750999017615c88ad2152017408d41c38a36043c08880bb01464b34510411b9b96298208aca6b14ee0af454940c7946e28bc15e8a2c805b1014625921526ce01a4088826b005a0f3a029c01100b6014c06384f7098e0df407a929500e20442063c05300b6004419b90e5000a131c0638a09141a16ec2d781c30a4a2842063c05b000a0044a3480f5062e0bd494a8339068201c4063921e80a7118c02d8011000a046c0f68053141227f4506811505f7088c5084053823e016c008834509ee014c13782fb05fa28ca08dc463023507b60f68a0513fa0b3e17e89fe8237016c0088005062e046c50489ff141616bc19e85008237016c0028011062e047c0f68325059e146c029c05b0022046c02d83250022014c1b98375062a43841db437580b612d402d8133070a22fc06f90b102220ae426b437394760bf453b4053800a00445208a4d1452014c1c482b8864b00140088372859f004417a83ad0bb215a45218a3105fa29b20f6c11f080a43c497a9193018a0b3c0f6851b064907b687281ed0e3e0f042e98593243e40943858373949229cc17e8a36868b291427d8a46868310640028011062e176443490a90a0217dc3af4339800a0044526852514910cde8728175140102260a98088866b519c86392ce86270854a5740898b1e022202dc46300b501762db805c853f1c541fc425b800a096a05cc2150a55006e00d80b884df007c1374245853e091209bc275026d0c26109872e85eb182c00e427b83fe2f3a00fc4c3003d00460cc8010848f172412340b9804602e20f3c0a10b1e116425841db81be0cda02dce5500b507662de856b03b1049609282b51c7504967188fc481070dd40f3405b80b6020c092856b0aea2e841c58b9a824b016c872808316fe42745d292cf116e21141728ab10b7a4b5c5ce85af0bba176427f82f50259020e02d92d721ca020c0a281f1019a049417a833881074b5c0a281f1019a020c092c38b0a4d020e87282e525ae016c041909d03b6530c0a281f1024a177443590b105722be4189807f0262023413483b5169d076ea618af1183231e42de8334815b4cc431c870281074b5c0ed8083015a016c17290e504f60bd628d80a1028a07c42c782f503c205e42d583be84f7049409683392989020e056805b25ae0b94872827b025a020c1c58c748107028487292d700b630640418c41028a07c42c7817903c109ee60c801718e502b6056838b015a4b5c0a281f1019a149a056c05b05ca439413d80a10a36427457c8c21190605140f8858f05ea07841c9817918920efc18680ad294d09ee17292d700b609ec2d78125025a0ce427f85d910d242a484e8af924e2320a13dd09d18f1017627f805c824b16dc2de8af480bb15a4975405b8612017496b90e5213a0d1402d85af21ca3ab410a85bd024a208c42285df0bba13fc2b3834107fd049613d805ba1ca3ab420682150b7a2e2c1b990ad028a07c42f18153024a2e1c02d856b16fa08dc03f839302620234134434597061ebc5db43418142051417a81e107260fea184c05d25ae0b9455a85af21ca2ab41848ab9080e427455e83410dea3b7c5598345024e02842c490d7155d101e02e82e506122ae484e8341025a0e2e0a28361024a07c422d80c509890d06172805d21ca2ab455e8017156d0c2602e82e525ae2ad42d790e5155a16dc84e8abd0a4a13ec55b427b881a0854a334125828a160c291909b03e2078c0f083d3018a0234092424182624b5202ec05d25ae076e0a2858306c207c402880c50a4e1314120416f83b6312a02ec2e50b760fa496b90e504f6051484e81f102de1034184838b039605140f8909d187601741d1807f02f2218c098856706810c2617292d704f642740a281f102de439418485b10b5e39ec618416f81764394a63816e871716c4250427ba5ae0b948728215028a42740f894c7017605be0b7827b160e0e2c586427b880e0ae434888ad116a42a442192cd04f5101e56b84038e1615ac1f0416fa98e16ec58a856b11ba2314422816f0bb109ee46e8b0c82df147c585416d84f620720b1c1e902c605b203fc16f00fd083e85b86af041d0e2e348838b057109ee85690a904f50ffe3d78bae87f7054c09442bd861a0e548c641739e0e152c82d416d87321c4415e414189f61492012c5090bca03e42d1817302da04c405c81410049020e2b5839901050fe624f8dca875b21a443590a92162372c1d643f5914654221f9c54d153d0c4e641805b189102761dd831304ba3a74965809d004a03cc9ce43e580a2))) (q (ReplayFast.packedGroup 6 0x18c0158011002e085410b805b000a095c61294bd00d247ac4fd402b800a016c01f8011000a427c02d8017042e085421482cf0059005e00b80050037035412b805d056d005e08a805b016a016c8728011002e0394528401780b6011c015801b0e9200449678017115a084c0e2402b802229041098ac28037045400d801100b6001402380c70466320a00fc293113e228485487fd25b61d7a008c0590af20164008802b00c600c400f805921ca004402783070171013e02c801101aa145408a90e5003e029404a91bb006208e4027806b182230542d8816502ce1a24159837080d7013c0f4811521ca007c0528095237600c420785bb0056108c035816508c208dc156886907260a62035c02b00b2004402380a5003e439461d8c37024206b461488691129013e08a805921ca007c0528095237600c411c8047005616ec5c58b8716fa01ac2304031822a007c02c90e5002200c408a801f00b243940528c210b6216ec00880d50056177443490ad215205fc8dd81650d12011c28a8063183a492c5698523035a013a018c56d0aee30740908c16803f0164008802b00c600c400f83e700b20e8400880d5008e14542dd840f079a207440f90a921624ae438280cf0b6208dc97d85670aee1a2412684e5250e2bfa067c0590022007c1e68823108a011c067803116222c54090889b1605033e02c8579003e01641e68823108a178427b80110b7620843c183a107ce435435786a51342052c36c40a5814a0162018c01f07ce01641d08011005616f420692ff0626207406f944101aa1454086868b00e601a474b83d10061007e08a801e812b05fc02c404f80b20c24a24938b188a054ca13401f803e070c02c401f80560164008806300b2007c2bc801115f2033c1258c83189231fc0a0812110d22254638401f80560164008886721ca066400f84050d4a507c02786ab0df202542bc8c4b0a720afc78f8f6502ea3d9a0a0c02b00b200442dd806315f2009c5a740598036016c08a90e500b229741838a5080b300140158063022a016402d802b002e0f9c207947d05560cd440e8a1103d62a4a00bc115000a016c53b8a73024229c400b8a6c80b3016c161805882370e9414d402b8056016c05ac03f0009019e1198354807f08cc28a8354805700ac01f85bb00b627fc0ff8005022a2b0c20783a1008e314c5658acf0242019c11b403f8056439408a803f15a60c1c872802b007e02e4002403f807e070c01f85bb0056001405a8115000a314c57c40b587ce0e8486a86b918a62c4201fc05b0056006c50885b1022a072c502402b805600fc05a811b03fd02d602d85b1022a072c520403f805600fc0ff8005008e02d409081770a0a207441190ad108a314c6018bf5028222620bbc005022a314c5f540b5800a314c603403f8056016c00d8a4c8057439401f81770b6202d42228005022a071c6198c1b024200ac2bb8c22838f00fc08d8177888a1d2402d90e5022a08b49c78176807f16f48728005022a11146298c7f038e30dc1f38505074208e440e812918c2054c01f80dd85fa2ef201fd0a927161c1400280d50d52100406e939105fe0d8c09e8543007d071e02d8364824303542878120838716c42dd822a82ff427c008417794ae4b3c1b2417580860e0a0b1c8c52581031e0638a7682430eac25f8120828313f45fa87df160504862c0845906b60384258411b845e110a08ad0270009042e16b81de8103020436d40a598a6004202cce7b14ed011e02c80a5008e0394002810b204e439418293dd15a5042e0028059014a011c07290e527ba02e606a80b915bd03960028213042e409c7638ad2814b016414e80a4818f084c10b8af8814b001481380a50642151c00285d301aa006c3b680c6819f39ec9ee8af8818f016c180800f0ac90296002902700b2085c109801b15f2236408f8c4880b30014813805b00b243940528a5100360c4205cc6a511ca21ec29d8e90814b011c02c805b014a281438588791fa213bc53840a580b239ea023c0050a2a011a02cc00500b2409c002805b014a3b1c500821514a10296002817500c703e414a405d81aa145414a806f0225011e00294bd07aa0f4461280d50a8e09b4953820702164d9c02380ea80b300148138005184a006c28a8059047a0a5202cc005184a427c06a854700b607dc0a7813d00ba016408f826d06a6089a02ec5b1042a106c0e340598b62100c502402d93fa0854517401b98a6001602d8011000a006c01690e514b100b605c805b000a0fdc00880c71526073453392a91445006e06380b90036004402d802d014a439408a806300b602e401690e507ee460472780590786097c2634059817200b4872805b0022006c063811505ea131c07b91cf069a1abc02c805c805b031c00d801100b6439408a802d01ca033c0ff40e580b6004400d80c705ea118c072805914d6058c51d411585ea295402c8a88805b118c02d90e5018e006c008802d00c729741218a2a805b02e420e90eb0726118c02d8011018e0bd400d856b01ca004417a80630059039602c8a4c819f12ac52b40c780b6115405cc0c70022016c05c80cf21ca29540028e7b150902e6072805b019e439400280110172045452c40b98036016c002801107ce045454584c910d202e451190a9041e299a08ac5af06be006a072c01b00b6033c0028011077a) (q (ReplayFast.packedGroup 6 0x1b6a0a6c70d056903d61f583f103a903c6072822d287e0afa04ac0950139016602f80f103ee430402f80f501e207dc0a6826f046601641568327022a17240f4820f061a08cc1f384090e1a4ae441388bf11821ff4404836905a60bd406c81e3065a1bbc8de414d80be0ab407a823300b203c40fb820f029a0b9408a414da5c2037c4c7831b021903d602f80f11caa07da078c05f01e20ab4872820f11b209ba078c3190506045407a8233029a03c415b802105ea034c17e81e281eb173c07a81868637117c0bb43198506017c00c811485070c6419a81e900be0ab42098159066e083c1868397087e1ddc87e82f507b6172419c8367100e202c13287c703c6080406987810636037c14181088673172417a82ad02b2104c386836b101620243e388c104020b843b1433780be3a940c5433580be0224108934305590c6602f876d0ece0ab4386829121ca083a145c3df233d087615a88d9051504e609c847f04390bae2899124859b056c0ae8ae6848b1804aba4075855e211a001c35d00060b3403a87050752409c122801900d64e2c45f90b1051b093ca0e817e849f08ac15c82268007506c1d8825d00ea0ea420f84370fba1fdc1ea82ed0fd603cc33086c9051a000c127855324c90b3602f83cb031501d61ae807481cf0abc8e940758eee01d40a980e680eb0bac03a80df01ce0dec17b86cd022201c4263407585d601d4073c4c705d60ecc1d48ae301ee0b3203ac3b101ce233c3e388c5216e1abc03a84c685d7108c87542e7884647ba166c42305990b8e3299228858f0e6c1d082c48197032c37a810c854b1c3415f423f87d208fc21842939d8e084a147d2d3160d087610e847d1c3d087623d81388417053c0af82f505fe0b3c1f585c7059504e609c8483299507be2a4854b1e2105260a4847d05c507060e08ed682930b8c239847f1c1d05068608ec7003903b60769036825f103c09740eb874a03aa095c22b060a0aac46c81ea823b1c2c233405180a2044a07fc51300cf0b9403340eb8b821c2c2b9828e8107040404140e7803201aa068c57305250066175801880730bc47a04019803200e40739294807343dc06280cd01a2039c8e79367022200e4a454031839600c40e340e781ea04aa00cc3f703ea0b1c02a83f725521084066813101a60314075801906320a9430786070e3607ba01cc14907ee047c00b803923324a5201cd1cf0e3e0524173848f0d9a07e42149367247a01e428a801d0a3608742c993650f9238847fc80392101006621080e72516082c00c91ce81cf10841fb85a5023a473a040c141049a039c13d40478a2a0202002c31d072603fc0238005064b027c134431d863a007411b83a31d8e085a18ec3a7074a4394109431787fa3a5a18ac6350c761b7a138c08d013e09c216fc6f5042d001600282de82ab00140aa405f800a017a00ec00500390b9e00282e6862700143434311800a318a184c00513550c1e0028a0e860b001451c4301800a2de217fc00515990bee0028a4a85eb001460442d7800a3282167c00517b90b160028c128587001462c42bf800a314215ac005188d0ab60028c66855700145df429d800a324a14dc00516250a660028c9c85170014640426f800a32a210ec0050439087e002821e84db0014580426b800a2c2212dc00515d509360028adc8497001457b4237800a29d2119c005190908be0028c76845b0014637422b800a2e22113c005185d085e0028a5a842b001461c4213800a307a107c0051879081e0028a9083ff001453441f7800a2a520f6c00514fd07ae0028b9683c700145e141e1800a2aea0efc005177507660028bb483ab00145d141cd800a28920e5c00516c907260028b34838f001459441c5800a2d1a0e1c0051699062e0028b6882ff00145af4179800a2d5a0bbc005194d05d60028c5e82cf00145b14165800a2fea0b1c0051809057e0028c00829f00145f4414b800a2a320a3c005161d05060028c34822b001458b410d800a325a072c005191d033e0028c888197001461340c9800a2fca063c005175902e696a814500fe163406281790442078205bc5071f3102260028c85016e02242bf8c82816f02dc6418089811254b463840b7800a32142e58c868113001464285190112022c57c40898112001411d8c848113320c20d808902c5022e04580b7019a07c205bc14f01170014642808b1dc6320a045c005011632148c385cd093a43942978a77184202dc21288d9189102de2e691a5016e057a045c005190a17340f88e5103e6075461083d1234e312410580af01a2022c53b88d9190502260028c850a321f1c20d85c10b1646dc2f985a318fe031c385808917d602e463c93ad08b21b3c25740c78f8e29dc0ad88cf21ca001461080df14ee321428c858b18fe04442b983a5014613bc1e39014811302844c780df01ee03cc04482008173001420d84c30b82321435c8763118a1f1c22f828b18e2054c0ad858b003a02840c540b58dd60acc15a8e36814b17249d1409d828a46f496a858306c20f9406d81e103e2032c2624095828a148c96a85830a7e149c23681e302f60322035c005154d018e00282df1699016e0028c6f0746309a02cc00528f5013e2e28380808f02740a3403f8b220f72018c005168e06245af402da8121d3a015c3992069005e002940c802331f4002c0050056) (ReplayFast.packedGroup 6 0x8a106c56f0045081e241802283ff120401141fd88fe008a0f7c47d004507b623d802283cf11e401141dd88ee008a0e4c475004506de2398022835b119401141a18a264ada0cec51d03a9019603282e2832b45bc02f41938a1e079a02ac2c700a90606016827a82ab05540e3417984160bea0a4c247269102d615383030169022e045876c827317140a34137849a04e418381370e9239543b6413984b600ac09bc05f022900ae38687490dea0fbc3b68027804e16542cd874f005622b2096c1ef1e16153c83a410d86ae1c7c00c8199032205643b5890a81f3035400e40f1a04e0072014d225249613942af84bd005103960b08194819f067406781a1036e37aa067cec51d4606ac6f240cb88be008a064d2af1ed9031e01682f481530354089408b8e92016202ac1ff072a085a012c4b70272008a010c01921ca015401285e502a6008446a80a911aa008404580f911aa00840cc846302560a541638059081e109c10685b50bca054c06382c3057222b485481c50ec21abc9dc82f903260f548c940c7818e0a6410a82b9061a22b485488050ec20d9c35782a8818f23640c482268153085c11b81ff057a081a045c21d0425021e2598149004501e60fe802280b7170438585730fd901061e5806a807b15ec0114027882a0bba00fc3a50ae61c2c2e0801e8047009c8138023007a2bbc0968027008231b49ee92d714d90106011802704e608b201ec023004e03fc1164027804600f40968019004e31a4635846311aa14740438b9b17c2065c045403d8082008c6358041007a008c01390ef08c62e6c5f08c6900b631b42e580a9032e31c202dc02304461c2c6389421010e2bba01ec023008231a401388d515de118c01e8b9a8083009c28e876b21fa4b4c20e81c8804f033c2318023045a006410c826c8047008c968802700f2008a013c05b00820724063802716aa4f7450e40c78082008c06383eb01922bfc53e88d5074e2fc40278c8c81930fac02081dd0246281a063c11f1605009e02081c900b6009c64a93dd1501009e2e4805b00820fac0c0824921aa04bc40e870b215a009c9d182dd17e1016e01180410a3a016c05c81c880b7161c0114041825a01040bc402380be016c01180cb00b6008c1ce805f085204341f580f080b7118c063805f085206b408683eb03da016c136840d01ca03240028431103e42c415c92d7019d039623182fd018d016e0d68275026e039402d80c883db118c06381ad025a09d417e80c880b7102c02f8429035a04341f5805b268e0b9413641ad847e017c08681ed07d609b40d687b7053906b602f810d07d607b41368239004604b42078429063a10c440e81ad01921114072423f80be05e421490e505ca431414b4219807a031a0eec3eb0e92103c21492c1118e20940bc8431063a431402687e482f304b4065811f0045032e09680cb02f2118c0ee82fd069628c20eec8d50696290a0bcc0cb02f204b446a8463031a2fd417e8bae831b0f9c386839d081e1bd44648a9f0b2a0f840d9922081971c341ce8357025a10a43b682e521ca0f0406586e682f304b4872846311aa2f1c17e8b808083021c02f403d807a077440f88bf03f204b402f810d07e248ec0118041045a0bf497f8005019101061e58178807b07740fc812d0f8251240a988bf0b92106c87281d1031a088c91d80410ebe008c382803d18da0fdc9548b54831b207c3e081f9025a30a4a3e818d0fbe32420eed0b105720774856881d03a204340fc812d03d24394614947d18e206341fb826500464aa45ac41dda1620ae40fc812d0986106c0e8810d0a3a3b8c64a81c926ee02e400e41d1a5a2017a0c6cbf506ba31c2020c40f008208fa0c0c429074e1f94862836f1486111453d404187260ae417e81dd115a008c8568041292a4d2459780df0a3a098ca53813b2189048e2e0870b074e04ba011c023057e01e628e8ee28047072403c8c3f057e04b446a8bd505fa008a03cc019025a0afc3b5851d25a60722011c463171d005603c801503a2008c0b88218822f103c11f40238cfe074425b81d10cfe04e41bd80790302492413b801504a20a7c8e49107031a048c01191cf0782496408b429f86f601e40c0910b004200520c0c1d1002a19fc1bd807904a212dc33281390246060410cc1310225048e0a98393031a04b4091855b0b6a172c13681ed057e44dc3e18809054a0db20e8c01506f601e40e8827d043253ec2e791071c010866291801483931c7c8448000802b19fc00a84b703920dec128815307260a7c10c829c853f0dec38f81c90cfe005425b9089230e04b40004219853e0afa00ac67f06f601e40e8827d27ea0b040c89433002a1fa410c88d5095e017c36c838d2639072633f837b08e204e413e8014830f12ec40b875282c7103c111402d8dea0fbc3a483210392053c0c383a3023e0b3c1698327055a00b40b142d38eda0b3c1e0870d0dcd0a5e3b68f4705ca0ba20e4c01905fe07e40c383f7204e05942d99453059e4aa40e4418785fe172437a83ef0e92053c3b683a3052e0bec1a78211103e1eac86a90b10b661abc3a681650d12061a14bc2ad052e118c18042ad8b664b5c0b24297829e514c167815505070ed4192426f8266059a0f1c14702660bfa015c70d082a0e6418690a9100a00ac408875d06d20bfc14b92de807f1dac01f41878a2a)))) (q (q (ReplayFast.packedGroup 6 0xc3403b815e806f147426390e51caa040c01b80190082096a081c0690eee47b412f83c2806f4394062851d00be13dc0818037018d040e28e81750796059a062c51d0a2a439472a8227003a031416183cb02fd031600c832304d502ce01b8114815707640ef81e1060200de20d803680f700440ba8239028d01a60348103047a07c2034c07b0a36108c17382f305f20bb435e80b30156148c08480cd018a154c034821a8167041c96a926e8157008428e85d1015604241eb80b324aa04c203dc0210a2a146c28e83d507c60a8415184c122d2041c08180cd03e602ac04c82670d9601ec2e888310a6601e203dc55300f504ce81581dd2025043620d840f0495041654f825a806f12ec01b40e9845a031a071c06d0431036e04f81d68193036c6128295213e145406a813503d64bb411482fd165902f61f383ef046502ae8c9815080e301c40f6823e80e3415c0db904680271b2c28d80bd020a04cc0a480c901c6004c0ee8e9a802704340e98071020e004c3e681dd1c9a394c7e7401383a603a40868071020e07747269029015619640d888a51d9607e429c919d210e15643958012821b07747fe40e98a2a0072071c13303a605240388107020a3a3c7218feb209a479c3f090b91dba3eb43e68ee7201d032605e813303a60524083866302d2038c06481dd1c863eb48078edd056210bc98640c9819217ac84540e384fa446205ec105027a198c28d8133029206140ee8e9b1e1e02f40cc80e3013e075c13885eb27ea0954168835701d102f60828e9b020e39340b480c91f9e043405e81a51d960ca4814418580e604148d181071d1e390c78081fb030a05a47d682c9017a0ac476189fd0652069480741858332027c0eb827127ea403c1688357085e03a20a4cf4f03ba3db209ec107020a146c09e81dd1eda393474d92af1ffa02ac734413d9d1e390c7a78f011fd602ac32c81fb1149021601a808481c7041c112809f01c6389c73740e39c9a3f3c16482b1038d03267e78f6d01c6041408380c91d363934164802105620c0416c82dd1ffa42143668e39087e09540ce40e39c4a3db428a801d035e038c765853703ce4132064cfcf1eda04140838e4d05920ac418281e1042203240ea807125020fdc90892a9220d04ce09981ff055904ce82381dd20e104a61529042821b144c00e40e181c240e41038e0a81c3079c0e48e12818309245ce40ad854e17ac1104093a1ca019c0498463015a03045d08c1d07da074404486f50936118c5d082b90e9a087c63a40c18a3a06648e791890ed64dd41fb843d0be610740c883c3098e162c29b808f04c60afc78481a31c3902b6033851d012602b45f3876b26ea0fdc21e8acb083a04345ed40ad8126066403381d108c60d74010801b174230740448af518ea0a7434882b90b663a4c45694530d5e42b48548c450132108c0f983d307aa129c17c83c703b5024e04981450a3a473c61281f1019a16347538083131e1372049c0f114e6019e056806708c61d948728ead08521724060809301be020c245801d042252c2041d0e50a3a163405c92d5028a020c7538101019a0efc2d584dc81271474088810f008a024c2c68145131e14c2049c51d021e0314088807d0b921034872848b0582007497f812f0252435440e870502a61abc85693490126049c09e849301c200f2049c1f307a60f441ea809305f204c40398f3107220cba060c06708c61d948728ead0a3a0a5406a8c25053e4b5c06f81a105d612fc16086cf04f20524132406788c61474060801b00ce2ae417e8aca818343942318765030a1714060818d026622fc85882fd17822ecca0e8b86831b103c2318275041200841728a49065e2f340c68bda84132ae458383b9041103063b281850b8a103c231811f15722c5458382b905fa22b456590a90ec22a94357825f094e44bc1ea80c0830b0614586802117fd09d658a8021180d06162318184815b074428e846311a643942f98fb50b16163413c801d015a084413182751f7d02b658a8b0d15722b6c37a828f0d22008c83680ad20d50b062318211003a28dc00d82fd14910af615e8088834311642c581a0843f1a2406a82eb184903a60fd80e90f92087a15fc1b703fa384215ec691163d09b61368bf6855b072482640e582020392153c2a703de06dc7a6415582aa070a0cdc0eb0336007a09bc03d0e81015602a827b046d009e38686f507de009a015c3f7083e096c7278137060e00ac154d0e5049904de86e8136854f3d240ee8f58854b079c70e429f984a0174034429d854e0fb48dd429789da13bc744425184a208ba13dc055056a0e5c10942778912051a0b9c1730a920e1a13ac31529f908aea29822a816702cc13a40c7818e09ea13ac4d509810196278865300ca0b8445e4273984a45f2136c2fd049109967ab81ef1ec5098e7b081b71ea90946231824983b2092400e83a70a3a103c0e890e51dc62edc5c18bb300b71bd402d424984922e448608b830746076428e8587176617a41a58ab4849302e40ec403985e200e46fc81a91db1063e0c7854b0a9e4092123cdef1e7606ac769423f839240f210cd253043108861108f6303923d32110c1ff03ba3d2a10ec04b09b9075e10e81d700fe088406281f0845b1db434e421d843a43041df421d83ae473a042c47101090866238846a804713e401142158ae2) (q (ReplayFast.packedGroup 6 0x42dc35786db0dba19a43448019046e0c7404490e504261bd48a288b30f061d0401e8677038500660098028800b10a4009801700be103c002876d00321b7436f86af0d1200ac18e802d006622b485490b702721d82016c3eb081e10c486a881f0b2a4f42015c42900be1db400c802d085200aa016c0130dbe044c04380250b1e432200cc4290022004c00c8029805200ae008808d00fe0902014c113019a044402a807f04d208a41da815480330064214831d005219a4207801700560844004829a805710a4002801d1d8e427c14a8c25042e0c1411e82fd005900a6334842900be1db40088005002600ac00c8031006e1abc361865b008e084400e953d01aa309402e83150a6e014401d8028808f10a418e800507d6103c00b8147060e17143b088bf118242c43c1874f0e8216cc01e812104d500de214800500be1db401580190062005c18e866900261b6c344803311661e0c01b83070e8200f433b806a806f0064009842900be1db436d8689006622b48548011042242dc00e814b0d72309404c82fa806710a4002914f006300bc108801d1d8e0b7a017c017005d0066214831d000a0fac02f876d081e004c00b80190862037c40e881f215a42c405282770d5e1b6c344914f005f1bd4154402b885200ac0084019800a0fac0088017003200c40a3830705fe1ae417e827703c20204017806a8063172400c800507d6103c008805f0eda0c7421890d5025e207c357870521621b6c36e86892926453c2d986ef02d600c40b282fd04a100c602f876d008e3b1c32f80e8803300141f5840f0022017c21181cf0032172418e874708624354345881d0d5e0974133947f01860a8c3b683c701f60c5c0c14019802200141f5801700321abc18e82768033005c897806a802301ec01b80050066004400c804f00620c4406480d90586088c0f540318b92036401880df04b20aac0e5826107e60a62018c01301b2529c14a8030809f022c00880db009d022e01b80130022022c0bd81710262043c08980970451022e00880fd012901ee00b806b002e096c0a38037000a00446e488bf216203640f082b904c209aa01bc033006e005c17f801300220bf40f0805581a608940894037802200dc9c0801102aa0eec04f8013002e0de40a1810b294d00de019801100be00dc0aa80c7013e0bf40f581df0efe0aac027c38b013900de88280108067004423192d70115004600b8011049608dc15a8463029a022c14882928023004c00283eb0022005c02f85c5017600cc01b821104b6118c05c82fd02f249ac02780d507e601ea027c10f01e60ada01bc0bb00221714059800507d6005c02f80370172034c10193df041601540274037817600141f58017016a01ec18e8036816b02cc00980d51d8e01541e080b48177007400980d501661e9c00b8c25052a08f41a440b388c6005c02f80b3060a0bf40bc8033003a095c05d40b380221714231800507d6005c02f80b3017202f417e820a817b095c01980bb81aa004c93582b68173005c0f082cb03d502ce00885c508c61a240028017017222b4854831d0166041205cc3eb16b601ee00b82c3047209aa008c011029600141f5801700f500ce0e68005002e01ac0e28033038502ce00280b3042207ac08b82c28167001407a8238815707ac15c82c28117001400b82b5049608bc11881d480570e2c015400580b2017c0448177000a005c08a90c103ee084422282f506de062a002c05900be005c08a8089000a08440fb82830315001602c805f02ee005c08a808b00be083c05e81770026017c0448017022a1db400292ff02da3d82045c44505e90066086801789ea0b9408f80170e3e0064045831d01d9014602580508103066413d83a1023e093203cc3a5073e0b1200fca9b15520fbc37a801e80ef01dc0de869a80ef01f412381a9038101a60928447018100ae01591bc80c707bc810402b817200ac02f817d0b061db4199800307661fdc0f282af04e100ae01583b503ae0ebc2f7805f01ce160c009802480830afc094402b8bde05f42c185610e2e5264860805f235651440998079013e018a009c51d00be145427b8013005605dc16b82f500b2047c059402b8026147428a84630056010408f90e505ca0c2c095404189ee02aa015c51d0056004c28a8041002208bc0cb814e8083004c28e82fd21ca060201bc2b9006e045c15a40379172209445690ad27d64fb412540138a3a00ac231806900b203d401085150a3613dc01b8013045e0b0c11c801d25aa43040838227013a0aec14c40138a3a01a402c8463008205d40f5869105721dbc00940418a3a01a402c85b309ee118c28a802b004200dc872822b09ee118c28a851d005600840348059046200da009c51d00d201642d984f7097613342688449017607c40fa823d07a20f5408482f90d8e004a01bc0f504b6092c13581e1028e16cc34882b90976439445988b5049a1ffc4218395061a134405d82b1065607c2015c51d006e0d5c02c804100ee00840154077808200dc062851d08c6146c27b807703be078418084bb08221ae442480df251a032c15540778082147401b80c506ae016415c88ad215200640f14041818a147401b835700b216cc28a846309ee07e40f4841321ee131c8728e550b9202ec081801d015605641f88691057222b445a90ad1086080426880810976) (ReplayFast.packedGroup 6 0xc027803d00ae2a3c65293dd0085015e02783eb000601940918e7b21ca295a027c037000629c401d8c7f0026439460d86f500ba31ec027811b00422f92027ca7127ba2bca00fc01300ba15cc013400fa1e202040498067004e000c00785170a36043c089809b00c6011c00f8075031e015c0f8401f808e044c04d80870b42139c05a80270a8201ac093819f094a02dc0c7804f1de6056c00f404f834e3bd4716931508c6013c77b4067800602d400e40638006003c1e3404fa63a4cc438d403f89da13cc7414003809e263c01f81930005013e027800c80a3004c054404d81ba300a025c02100962f645fb8b75031213d4033404b804209b42d982fd172604648728b84808b00dc03b4043962239ec05f8c37009a318201ac01304f212fc14f402d806a0d443ea8084805700ac75d81bb1d5500ae0d781b51e71008e0098040801b0034016804b0056117401e80270026016404c84dd033e008c02181ef048a05ca021c245025900ae01e802b041a009a015c0d5005a008c006804b0056004c087826500de029c022827d00860144016802b007a03c401380cb085e29c2028c02d007a022c0118013001a012c132802b021e01bc053804504fa010c0d28c25004e067c0d680cb1e061a047854045802600cc01b8045001a00b4025802b0026043c03780a700f6008c01e808b08c6309487294bd033e0d1c10283c0808b00b4015801300f6008c01e80330d8a02f402280510036009c06582db148d0116016802b007a022c006804b0026043c03780a70e3e011405283b102ae1fda022c03d0026008c019807b0d8a02f4132808b0036014401380cb05b60112028cfed03de3fd2022cbe504222b22021c0632029008e01180130085008e01e8027041a0114016802b001a012c011917d00a20bdc73e80cb148d0116016802b001a012c011917d00a20bdc0248045024e022c0328215019639f456482d517c9019601e802680a3004c08080330d9e01e2024c013006e00ca022c02d04e60032021c6c9006500f6009805c805b004c089800d00a2009406a915a8053004c019402380e615f2006c02d0026025401986cf09c2008c00e803d001a0232011c0130056025a006c013012a13840198037013206643648029001a01a4087828700920d62006c19916a20404022801300e20034053838f00e602ac17b8e7d01de0acc2318b18801b004c038828105120bdc73e806501720034217804317c62f94011903880cb001c7368fc71f1601947e240418066011c0278031087e439426391cf21fa14dc20e83c3011e0102018c0770066011c050804f00fe027400e80c10062032c05d40c180ee009a04ec033013a09e205dc0bb02b62bca018c0a100623d8413181fd03de37fc7b992611e6a01b432c92611e6a45f4a6d926d1efe0b643618e630202492a050c033013a02847b0826303fa07bc6ff8f7304f245f2050c033009e0274050827900390286108803300fe027423190e51e7a009c13c805b015a2c440b18ab680b70e9c1088429081e028402d8ad6817700cc04e846321ca3cf401382790176084458880eb15b102ee5798b9f0112090c63940ad8196009a050cb0b0422022204fc2db07b100b6009802c81071b3c012405583623b12017c055005d00b60168082812f03840f6808d81c202340db8e0c805300a4060408d83fa0382034c2c900d100b601681ed039240ea016c1ff010500ae046809f0142075c01585a1005a00cc23192d7018e025c06286c5015a051410e40ad815a01c402f80ba812f028496b802b0b42025c8ad92e28173030c05c40c782de43c2062c02b00aa009c05092d7005a025c36c91fd041a020a056c033015a020c21780c383da072480440c19e9606dc7ab40bd817a07bc0ff9058817b41cc0f6906081770af45a540b9a02a06dc8054083810640e40f79044810706dc0ee90548007020c00140b58342000a033c067000502ce07f8002815b02b4001403f807e000a055c44b000502961ae8002809b0134001409d9f6a000a04ccea70005025671580028127094c001408b84fe000a043c7230005020611d800280ff234c001400b8016000a03dd07f000501e63dc800280ef4b4c001406b8f1e000a02fd18900050176771800280b3461c00140558b96000a027c58d0005011e2c5800280771d9400140378ed6000a019c5f3000500c62f88002805f17b4001402b805600b608392d480571274001402983da07247a440278126000a00cc57f0005005e12380771bd100460df8ed4800b143c08980d7276d000e001801100b2005c8138005004e00a4017826b003216cc15c874b03c21a240698e75250100a600180590022009c0148005204e1c3487284630522093a014d02708c602aa013d0e5000a000c03c88b3115a42a40088059003207a42e490b7271648ec9388707058a1bd423181eb004e409c16185b3239e05d4093818721260c3c40940278006016437a83ef00220c2438387090ffe473c0ba81270d620cc411a88548033005c12d8027049900160018011204e00740018e550021000e00283a900be001400180c708c6409c1e58019115a42a41374019851a017c0c5400588c60014009805f01121db40ea8019063a08dc014889f115a0ae411780d51d8e084c37a91450d121b7c9e48669026d00a6009805f0eda001400b824b2152))) (q (ReplayFast.packedGroup 5 0x1400880251c0a405479c801b233500960098019005200140128e131eae006c02a4025802600640148005037206fc6f9801b1d55004677880111e05006e0098059001a02440018013005e4672003c02900320014009802b004a00cc01680131c261b3c3648e171c3213cc6ef80071be606cc0d38de502c237aa003c0131c32003433b804900060f1400d8cbd1bba00c4067833f06860cec0038041006900c600980151c0601b4275402d8026384c70281bf1be500ae0068091003200a409d800d0146012400180130a2e0f1c00f90148053006400680030026007402480290146050428b83c71e72035400740298032003402480050026009433b81410037000c0098517078e3812002c0190052006c00980051e0606f476a40058026001403e8025006200ac00680030026016400581908057004c00a835706fe00aca8982852a2239e2015c01300563fb49998ff280570184021800c8053003402380290006004c03e8019004a001400680370cee05041e3400580fa0034001801300560074016804f0cee00640028013203d013e03e804d8026012a016c07d002600b4025c019004900b6001802b00be003433b81410a2d00ae00d8013005a06ec0158ed4805b004c00d8ef1005701f4009811102260584015401b8026006c01681a303523ce2016c019002600cc001801d001a004c03e80250cee006c002c6cf0d9200840168005000d00b6001801d01160024006805f00c2004c0168a1b2032415c8338731085e13cc7e840439f724a4a020c31f2a31006e03e800d0036011c001800d003a004c01280490cee010a00dc013034606ac7ab8019808e003600d8019001900fe0098037008100ee0108297007e406a01ac0131c32386c701809f1bb9006e0568020801306540248013001200ec02480090112006c57885b30006281401a90e515a500d637a90ed0f9e034200dc049001200d420c801b158500d60248009002600d401dc02f15e900d602480090112118c5588223006a2bc2004c00d0026000c207803b14220e9c0058b15001219a409f8aa880770fac207800d0026000c231800b004e00d4872801d024600ec02d822315590116742902106264052021cec7078d00c625880968043000c0258021002601fc0018031008a0fdc21e841d03221c7c08e8027059a3c52018c021002600c201dc6f507de066a010c03700860084032804d21ca15cc38585c108c600d401d8c7318362e7c2d983a500a500ee108840f074e1fb437a8ad9023e00ea026c0030097007401ac03501aa02d4006403b8166118c0254021808600ec01b8003151e31fc1088b110042118c02640438076) (q (ReplayFast.packedGroup 4 0x4ec00783c70a22011c0808573008900060098019009600fc00686770002000c47340018032004c0888113015e001400093610006014400e80150071000600680470026006408880f7000204ec0084001802e000400980190222000c145800700a20072008c013002e000405280190226000c2538517002203e200bc001014a004c00c8113001a000c00b83c704ba006c93a80b0803702940018017078e004c9d2800c802f004c00c811101ee04ea008c007002d000600880a500260064002800d0006008433b83c500a200740058191007213b400040118026006436c800d008e004200cc019001a024405180090006004c09d800f0a2e0f1c080803a8033003404884c6802b000427680208023004c04180328013000400484ef0041002600c800500421bcc0044007802604440728112800b024c00640018026006404c800102a602ac0038029000a00340088e131eae069480a802702e605744448fed0cb2038a008c01f005100060088001002600a400c8f03001a00146f580a3013202ac003857316c100060038019000a003400980150002384c7f680a30cb200f4012905b01c61c445b040018052006c0d9800d000a004c6f980a3004a00042a4803d000e2d82012c03d23e9006e00280130056044408981611bc9004600980190052) (ReplayFast.packedGroup 1 0x1a000c0098001000a007402380330d8a035403d4005807e0034009800b004e0004004800300461b2402680a30122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42279 : (runProg 6 (evenMask 217) (s42279,get4 s42279 0) p42279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s42279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7628,(R u1 Z3 1)⟩,⟨Z750,Z4924,Z750,Z750⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5561 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),Z6798,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3794,Z7828,(R (R Z162 u8 8) u20 20)⟩,⟨Z1025,Z5019,Z1025,Z1025⟩,⟨(R u35 Z1826 35),Z5738,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 Z2688 49),(R Z7106 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4198,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5272,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2051 u56 56),(R Z6168 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u106 Z2991 106),Z7357,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z551,Z4402,Z551,Z551⟩,⟨Z1400,Z5433,Z1400,Z1400⟩,⟨(R u106 Z2270 106),Z6508,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,(R Z7486 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,Z7712,(R u65 Z27 65)⟩,⟨(R (R Z803 u8 8) u14 14),(R (R Z4944 u20 20) u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u93 Z1582 93),Z5606,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6867,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3859,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1082 93),(R Z5198 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨(R u120 Z2772 120),(R Z7169 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5317 u20 20),Z1307,Z1307⟩,⟨(R (R Z2107 u33 33) u42 42),Z6240,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R Z3049 u124 124),(R Z7405 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z569,Z4476,Z569,Z569⟩,⟨Z1425,Z5458,Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6604,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3376,Z7519,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7745,(R u1 Z44 1)⟩,⟨Z908,Z4968,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),Z5654,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6995,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3883,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1139,Z5223,Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z6008,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7251,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4294 u20 20),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1348,(R Z5353 u20 20),Z1348,Z1348⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6320 u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7440 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z585,Z4530,Z585,Z585⟩,⟨(R Z1462 u124 124),Z5497,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6668,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3462,(R Z7545 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3733,Z7804,(R u35 (R u1 Z92 1) 35)⟩,⟨Z969,Z4992,Z969,Z969⟩,⟨(R u35 Z1772 35),(R Z5685 u103 103),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2612 113),(R Z7080 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z4080,Z314,Z314⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨(R Z1971 u110 110),Z6088,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2893,Z7310,Z2893,Z2893⟩⟩,⟨⟨Z528,Z4346,Z528,Z528⟩,⟨Z1374,(R (R Z5391 u20 20) u103 103),Z1374,Z1374⟩,⟨(R Z2239 u99 99),Z6388,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7467 u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4600,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),Z5532,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2460 u64 64),(R Z6749 u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3500,(R Z7566 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7689,(R u1 Z8 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4928,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5579,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6835,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3811,Z7835,(R (R Z166 u8 8) u20 20)⟩,⟨Z1035,Z5027,Z1035,Z1035⟩,⟨Z1830,Z5756,Z1830,Z1830⟩,⟨Z2734,Z7124,Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4212,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5280,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6184,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7376 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨Z2277,Z6524,Z2277,Z2277⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7718,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4952,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6882 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u24 Z1096 24),(R Z5206 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1862,Z5855,Z1862,Z1862⟩,⟨(R u120 Z2776 120),(R Z7191 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z473,(R Z4262 u20 20),Z473,Z473⟩,⟨Z1327,(R Z5322 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6264,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),(R Z7409 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨(R Z1434 u20 20),(R Z5465 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3386,Z7524,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,Z7750,(R u65 Z64 65)⟩,⟨Z930,Z4973,Z930,Z930⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z7016,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z277 72),Z4054,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1144 u88 88),(R Z5227 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨(R u120 Z2871 120),Z7272,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4314,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1353,(R Z5363 u20 20),Z1353,Z1353⟩,⟨(R u35 Z2197 35),(R Z6336 u80 80),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3158,(R Z7445 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z591,Z4546,Z591,Z591⟩,⟨(R u29 Z1473 29),Z5512,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6681,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3469,Z7549,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7810,(R u1 Z102 1)⟩,⟨Z980,Z4997,Z980,Z980⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5708,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨Z2628,Z7085,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),(R Z4090 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1190,Z5252,Z1190,Z1190⟩,⟨(R Z1976 u110 110),Z6108,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2928 113),Z7316,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,Z4364,Z536,Z536⟩,⟨Z1382,(R Z5410 u20 20),Z1382,Z1382⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,⟨Z3306,(R Z7472 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4616,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5537,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,Z6768,Z2469,Z2469⟩,⟨Z3506,Z7591,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7694,(R u65 Z19 65)⟩,⟨Z783,Z4935,Z783,Z783⟩,⟨(R u29 Z1564 29),(R Z5590 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6847 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3820,(R Z7847 u64 64),(R u72 Z174 72)⟩,⟨Z1039,Z5042,Z1039,Z1039⟩,⟨Z1834,(R Z5766 u103 103),Z1834,Z1834⟩,⟨Z2754,Z7145,Z2754,Z2754⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4220,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1278,(R Z5290 u103 103),Z1278,Z1278⟩,⟨(R u120 Z2070 120),Z6208,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3009 60),Z7386,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z561,Z4434,Z561,Z561⟩,⟨Z1412,Z5445,Z1412,Z1412⟩,⟨Z2286,Z6540,Z2286,Z2286⟩,⟨Z3355,Z7497,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7726 u64 64),(R u1 Z36 1)⟩,⟨Z883,Z4956,Z883,Z883⟩,⟨(R Z1629 u64 64),Z5623,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6938 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1107 24),Z5211,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1866 u99 99),Z5968,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u63 Z2801 63),(R Z7200 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4272 u20 20),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1333,(R (R Z5332 u20 20) u103 103),Z1333,Z1333⟩,⟨(R u106 Z2170 106),Z6280,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3062 60),(R Z7419 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z577,Z4506,Z577,Z577⟩,⟨Z1444,(R Z5473 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2332 45),Z6636,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7528,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7761,(R u65 Z68 65)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨(R (R Z1734 u33 33) u42 42),Z5667,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7039,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4062,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1148,Z5235,Z1148,Z1148⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R u120 Z2878 120),(R Z7293 u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4324,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1357,(R Z5373 u20 20),Z1357,Z1357⟩,⟨Z2212,Z6352,Z2212,Z2212⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7449 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4560 u103 103),Z599,Z599⟩,⟨(R u93 Z1484 93),Z5519,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6693,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3473,Z7553,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7818,(R u65 Z116 65)⟩,⟨Z985,(R Z5004 u103 103),Z985,Z985⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R u120 Z2661 120),Z7090,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u72 Z328 72),Z4102,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1194,Z5259,Z1194,Z1194⟩,⟨Z1987,Z6128,Z1987,Z1987⟩,⟨(R u60 Z2947 60),Z7345,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨Z2251,Z6428,Z2251,Z2251⟩,⟨Z3318,(R Z7477 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4644 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1509 29),Z5545,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6783 u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3546,Z7608,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7707,(R u65 Z23 65)⟩,⟨(R (R Z798 u8 8) u14 14),(R Z4940 u20 20),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5599,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),Z6859,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3825,(R Z7852 u64 64),(R u72 Z179 72)⟩,⟨(R u29 Z1044 29),(R Z5194 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R Z5790 u103 103),Z1838,Z1838⟩,⟨(R u120 Z2762 120),Z7154,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4232,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1292 93),(R Z5313 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2074 72),Z6224,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3045,(R Z7400 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨(R u60 Z1417 60),Z5452,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3368,Z7515,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7741,(R u1 Z40 1)⟩,⟨(R Z904 u20 20),Z4961,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u88 88),Z5638,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6951,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3879,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1120,Z5216,Z1120,Z1120⟩,⟨Z1870,Z5988,Z1870,Z1870⟩,⟨(R u63 Z2807 63),Z7209,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4280 u20 20),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1344,(R Z5341 u20 20),Z1344,Z1344⟩,⟨(R u106 Z2178 106),(R Z6296 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3072 60),(R Z7436 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z581,Z4518,Z581,Z581⟩,⟨Z1451,(R Z5482 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2384 45),(R Z6652 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,Z7541,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7799,Z88⟩,⟨(R Z960 u20 20),Z4985,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z1749 106),Z5675,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z7074 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u78 Z290 78),Z4070,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 Z1154 24),(R Z5239 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1960,Z6072,Z1960,Z1960⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7303 u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z518,Z4332,Z518,Z518⟩,⟨Z1363,(R Z5380 u20 20),Z1363,Z1363⟩,⟨Z2225,Z6372,Z2225,Z2225⟩,⟨(R Z3209 u110 110),(R Z7462 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z606,Z4572,Z606,Z606⟩,⟨(R u93 Z1489 93),(R Z5524 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),(R Z6708 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z7823,(R u65 Z128 65)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨(R u35 Z1822 35),Z5723,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2678 u124 124),(R Z7094 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4190 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1198 u88 88),Z5266,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z6148,Z2031,Z2031⟩,⟨(R u106 Z2978 106),Z7349,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z546,(R Z4390 u103 103),Z546,Z546⟩,⟨Z1393,Z5426,Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z6444,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R Z7481 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R u93 Z1530 93),Z5553,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),(R Z6789 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3555,Z7616,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7629 u64 64),(R u1 Z4 1)⟩,⟨Z767,Z4925,Z767,Z767⟩,⟨(R u93 Z1535 93),(R Z5564 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3795,(R Z7829 u64 64),(R Z163 u8 8)⟩,⟨Z1029,(R Z5021 u103 103),Z1029,Z1029⟩,⟨(R u35 Z1827 35),Z5741,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2708 113),Z7120,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4202,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5275,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6172,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2994 u124 124),Z7370,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨(R u106 Z2272 106),Z6512,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3333,(R (R Z7488 u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7714,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4946 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5609 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z6868 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3860,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1083 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,(R Z5823 u103 103),Z1859,Z1859⟩,⟨(R u120 Z2773 120),Z7180,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R Z5318 u20 20),Z1321,Z1321⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6244,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7406 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z570,Z4480,Z570,Z570⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),Z6608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,Z7520,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7747 u64 64),(R u1 Z45 1)⟩,⟨Z920,Z4969,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6996,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3884,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1140,Z5224,Z1140,Z1140⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u120 Z2867 120),Z7252,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4296 u20 20),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1349,(R (R Z5355 u20 20) u103 103),Z1349,Z1349⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6324 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7441 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z587,Z4532,Z587,Z587⟩,⟨(R Z1463 u124 124),Z5501,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),(R Z6672 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,Z7546,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,Z7805,(R u1 Z99 1)⟩,⟨Z970,Z4993,Z970,Z970⟩,⟨(R u35 Z1773 35),Z5693,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2614 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z4082,Z315,Z315⟩,⟨Z1174,Z5248,Z1174,Z1174⟩,⟨(R Z1972 u110 110),Z6092,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2895 49),Z7312,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4350,Z531,Z531⟩,⟨Z1376,(R (R Z5392 u20 20) u103 103),Z1376,Z1376⟩,⟨(R Z2240 u99 99),Z6392,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7468 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4602,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),Z5533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2461 u64 64),Z6753,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7690,(R u1 Z12 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4929 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6840,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3813,(R Z7836 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1036 u88 88),(R Z5030 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1831,Z5759,Z1831,Z1831⟩,⟨Z2742,Z7130,Z2742,Z2742⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4214,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1254,Z5283,Z1254,Z1254⟩,⟨Z2067,Z6192,Z2067,Z2067⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7377,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z558,Z4428,Z558,Z558⟩,⟨Z1409,Z5441,Z1409,Z1409⟩,⟨(R u106 Z2279 106),Z6525,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7722 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4953,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1614 24),(R Z5617 u103 103),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u49 Z2530 49),Z6918,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1098 24),Z5208,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1863,Z5956,Z1863,Z1863⟩,⟨Z2777,(R Z7194 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z480 u14 14),(R Z4266 u20 20),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1328,(R Z5327 u20 20),Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z6268,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),(R (R Z7410 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,Z4493,Z574,Z574⟩,⟨Z1440,Z5467,Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6624,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,Z7525,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z7753 u64 64),(R u65 Z65 65)⟩,⟨Z932,Z4974,Z932,Z932⟩,⟨Z1725,Z5663,Z1725,Z1725⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7017,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4056,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1145 u88 88),Z5229,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z7278,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u106 Z501 106),Z4318,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1354,(R Z5364 u20 20),Z1354,Z1354⟩,⟨(R u35 Z2198 35),(R Z6340 u80 80),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7446 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4548,Z593,Z593⟩,⟨(R u29 Z1475 29),(R Z5513 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6684,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3470,Z7550,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3759,(R Z7811 u64 64),(R u35 (R u1 Z103 1) 35)⟩,⟨Z981,Z5000,Z981,Z981⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5709 u103 103),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u60 Z2642 60),Z7087,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4092 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1191,Z5253,Z1191,Z1191⟩,⟨(R u35 Z1978 35),(R Z6112 u80 80),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u113 Z2934 113),Z7317,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z537,Z4370,Z537,Z537⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z6412,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3310 120),(R (R Z7473 u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4628 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),Z5540,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2478,Z6771,Z2478,Z2478⟩,⟨Z3531,Z7592,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7696 u64 64),(R u65 Z20 65)⟩,⟨Z784,(R Z4937 u20 20),Z784,Z784⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6856,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3821,(R Z7848 u64 64),Z175⟩,⟨(R Z1040 u88 88),Z5045,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1835,Z5774,Z1835,Z1835⟩,⟨(R Z2755 u56 56),Z7146,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4222 u103 103),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),Z5298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z6212,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3015,Z7390,Z3015,Z3015⟩⟩,⟨⟨Z562,Z4436,Z562,Z562⟩,⟨Z1413,(R Z5446 u103 103),Z1413,Z1413⟩,⟨(R Z2293 u124 124),Z6544,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7730,(R u1 Z37 1)⟩,⟨Z900,Z4957,Z900,Z900⟩,⟨Z1639,(R Z5626 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R Z6943 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1108 24),Z5212,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1867 u99 99),(R Z5972 u80 80),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u63 Z2802 63),Z7202,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z4274 u20 20),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1335,(R Z5334 u20 20),Z1335,Z1335⟩,⟨(R u106 Z2171 106),Z6284,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3066 60),(R Z7421 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z578,Z4508,Z578,Z578⟩,⟨Z1445,Z5475,Z1445,Z1445⟩,⟨(R u45 Z2337 45),Z6640,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,Z7529,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7768 u64 64),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4981,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1735 u33 33),Z5670,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2588 49),Z7047,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4064,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u24 Z1149 24),Z5236,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1949,Z6052,Z1949,Z1949⟩,⟨(R u120 Z2880 120),(R Z7296 u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1358,(R (R Z5374 u20 20) u103 103),Z1358,Z1358⟩,⟨Z2219,Z6360,Z2219,Z2219⟩,⟨(R Z3183 u61 61),(R Z7451 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z600,Z4566,Z600,Z600⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,⟨Z3488,Z7554,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7819,(R u65 Z117 65)⟩,⟨Z986,Z5006,Z986,Z986⟩,⟨(R u35 Z1819 35),(R Z5717 u103 103),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2664,Z7091,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z329 72),Z4104,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1195 u88 88),(R Z5260 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u35 Z1996 35),Z6132,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u60 Z2950 60),Z7346,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z543,Z4381,Z543,Z543⟩,⟨Z1390,Z5422,Z1390,Z1390⟩,⟨(R u60 Z2252 60),Z6432,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R (R Z7478 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4676,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6785 u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3547,Z7610,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7708,(R u65 Z24 65)⟩,⟨(R (R Z799 u8 8) u14 14),(R Z4941 u20 20),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5600 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z6860,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z180 72),Z3830,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1070 93),(R Z5195 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1855,(R Z5794 u103 103),Z1855,Z1855⟩,⟨(R u120 Z2763 120),Z7158,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z5314 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6228,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7401 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z566,Z4452,Z566,Z566⟩,⟨Z1419,Z5454,Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z6560,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7742,(R u1 Z41 1)⟩,⟨(R Z905 u20 20),Z4964,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1655 u80 80),Z5641,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),Z6952,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨(R u45 Z1873 45),Z5992,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2810 u56 56),Z7240,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4284 u20 20) u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1345,(R Z5342 u20 20),Z1345,Z1345⟩,⟨(R u106 Z2182 106),(R Z6300 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7437 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z582,Z4520,Z582,Z582⟩,⟨Z1453,(R Z5483 u103 103),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6656,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3434,Z7542,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7801,(R u1 Z89 1)⟩,⟨Z962,Z4986,Z962,Z962⟩,⟨(R u106 Z1753 106),Z5678,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2602 113),(R Z7075 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4072,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 Z1155 24),Z5241,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7305 u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z519,Z4336,Z519,Z519⟩,⟨Z1368,(R (R Z5382 u20 20) u103 103),Z1368,Z1368⟩,⟨(R Z2236 u99 99),Z6376,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7463 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z607,Z4584,Z607,Z607⟩,⟨(R u93 Z1490 93),Z5526,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2457,(R Z6712 u64 64),Z2457,Z2457⟩,⟨Z3495,Z7562,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3773,Z7825,(R Z139 u99 99)⟩,⟨Z1019,(R Z5013 u103 103),Z1019,Z1019⟩,⟨(R u35 Z1823 35),(R Z5726 u103 103),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2681,Z7099,Z2681,Z2681⟩⟩,⟨⟨Z340,(R Z4192 u20 20),Z340,Z340⟩,⟨(R Z1199 u88 88),Z5268,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z6152,Z2032,Z2032⟩,⟨Z2979,Z7351,Z2979,Z2979⟩⟩,⟨⟨Z547,(R Z4392 u103 103),Z547,Z547⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R u60 Z2262 60),(R Z6448 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3325,(R (R Z7482 u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z729,(R Z4921 u20 20),Z729,Z729⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6790 u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3563,(R Z7617 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7630,(R u1 Z5 1)⟩,⟨Z768,Z4926,Z768,Z768⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5572,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3799,Z7833,(R (R Z164 u8 8) u20 20)⟩,⟨Z1030,Z5023,Z1030,Z1030⟩,⟨(R u35 Z1828 35),Z5745,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2713 113),Z7121,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4206,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5277 u103 103),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6176 u80 80),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2999,Z7371,Z2999,Z2999⟩⟩,⟨⟨Z555,Z4414,Z555,Z555⟩,⟨Z1406,(R Z5435 u103 103),Z1406,Z1406⟩,⟨Z2273,Z6516,Z2273,Z2273⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z7716,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5611,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6869,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1091,(R Z5202 u20 20),Z1091,Z1091⟩,⟨Z1860,(R Z5826 u103 103),Z1860,Z1860⟩,⟨(R u120 Z2774 120),Z7182,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4256 u20 20),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1322,(R (R Z5319 u20 20) u103 103),Z1322,Z1322⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6252,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3051 u127 127),(R Z7407 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z571,(R Z4482 u103 103),Z571,Z571⟩,⟨(R u60 Z1429 60),Z5462,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),Z6612,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R Z7521 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,Z7748,(R u65 Z62 65)⟩,⟨Z921,Z4970,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5657,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z7009,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3885,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1142 u88 88),Z5225,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨(R u120 Z2868 120),Z7265,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4306 u20 20),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1350,(R Z5357 u20 20),Z1350,Z1350⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6328 u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7442 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z588,Z4534,Z588,Z588⟩,⟨(R Z1464 u124 124),Z5510,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6676,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3464,Z7547,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7806,(R u1 Z100 1)⟩,⟨Z972,(R Z4994 u103 103),Z972,Z972⟩,⟨(R u35 Z1774 35),Z5696,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2616 113),Z7082,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z4084,Z317,Z317⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨(R Z1974 u110 110),Z6096,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2907 49),Z7313,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z533,Z4352,Z533,Z533⟩,⟨Z1380,(R Z5403 u20 20),Z1380,Z1380⟩,⟨(R Z2241 u99 99),Z6396,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u120 Z3304 120),(R Z7469 u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4604,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5534 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2466,Z6756,Z2466,Z2466⟩,⟨Z3503,Z7589,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z7691,(R u1 Z15 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4931,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),Z5588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z6841,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3816,Z7844,(R u72 Z172 72)⟩,⟨(R Z1037 u88 88),(R Z5031 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1832,(R Z5762 u103 103),Z1832,Z1832⟩,⟨Z2743,Z7131,Z2743,Z2743⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4216,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1255 29),(R Z5286 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),Z6196,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7381,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z559,Z4430,Z559,Z559⟩,⟨Z1410,Z5443,Z1410,Z1410⟩,⟨(R u106 Z2281 106),Z6528,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7724,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1620 24),Z5619,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2531 49),Z6921,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z3873,Z218,Z218⟩,⟨(R u24 Z1099 24),Z5209,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,Z5960,Z1864,Z1864⟩,⟨Z2785,(R Z7195 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4268 u20 20),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1329,(R Z5328 u20 20),Z1329,Z1329⟩,⟨(R u106 Z2164 106),Z6272,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3060 60),(R Z7412 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z575,Z4494,Z575,Z575⟩,⟨Z1441,Z5468,Z1441,Z1441⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6628 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3412,Z7526,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7754,(R u65 Z66 65)⟩,⟨Z933,Z4977,Z933,Z933⟩,⟨Z1731,(R Z5664 u103 103),Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z7022,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4058 u20 20),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨Z1945,Z6036,Z1945,Z1945⟩,⟨(R u120 Z2874 120),Z7280,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4320,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1355,(R Z5368 u20 20),Z1355,Z1355⟩,⟨(R u35 Z2203 35),(R Z6344 u80 80),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7447 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4556,Z594,Z594⟩,⟨(R u29 Z1477 29),Z5515,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R Z6688 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3471,(R Z7551 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3760,(R Z7816 u64 64),(R u35 (R u1 Z104 1) 35)⟩,⟨Z983,Z5002,Z983,Z983⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5711,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7088,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4098,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1192,Z5256,Z1192,Z1192⟩,⟨(R u35 Z1983 35),Z6116,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2942,Z7318,Z2942,Z2942⟩⟩,⟨⟨Z539,Z4374,Z539,Z539⟩,⟨Z1384,Z5419,Z1384,Z1384⟩,⟨Z2249,Z6420,Z2249,Z2249⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7474 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4632 u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1505 29),Z5542,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6775,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3540,Z7605,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7705,(R u65 Z21 65)⟩,⟨Z787,(R Z4938 u20 20),Z787,Z787⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5596,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3823,Z7849,Z176⟩,⟨(R Z1041 u88 88),Z5049,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨(R Z2756 u56 56),Z7147,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z406,(R Z4224 u103 103),Z406,Z406⟩,⟨(R u93 Z1286 93),Z5301,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6216,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u63 Z3018 63),(R Z7397 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z563,(R Z4438 u103 103),Z563,Z563⟩,⟨Z1414,Z5448,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6548,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7512,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7731 u64 64),(R u1 Z38 1)⟩,⟨Z901,(R Z4958 u103 103),Z901,Z901⟩,⟨Z1645,(R Z5627 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2551 113),(R Z6944 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1111 24),Z5213,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1868 u99 99),Z5976,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u63 Z2804 63),Z7207,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4276 u20 20),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1337,(R Z5335 u20 20),Z1337,Z1337⟩,⟨(R u106 Z2176 106),Z6288,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3067 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,Z4514,Z579,Z579⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨Z2382,Z6644,Z2382,Z2382⟩,⟨Z3424,Z7539,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z7797,(R u65 Z70 65)⟩,⟨(R Z958 u20 20),Z4982,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z5672 u103 103),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7054,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4065,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u24 Z1151 24),Z5237,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1954,Z6060,Z1954,Z1954⟩,⟨(R u120 Z2883 120),(R Z7299 u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z513,Z4328,Z513,Z513⟩,⟨Z1359,(R Z5376 u20 20),Z1359,Z1359⟩,⟨Z2221,Z6364,Z2221,Z2221⟩,⟨(R Z3207 u110 110),(R (R Z7452 u64 64) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z601,Z4568,Z601,Z601⟩,⟨(R u93 Z1486 93),Z5522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2446,(R Z6700 u64 64),Z2446,Z2446⟩,⟨Z3489,Z7555,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7821,(R u65 Z125 65)⟩,⟨Z988,Z5007,Z988,Z988⟩,⟨(R u35 Z1820 35),Z5719,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u120 Z2667 120),Z7092,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4114,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1196 u88 88),Z5262,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z6140,Z2001,Z2001⟩,⟨(R u60 Z2959 60),Z7347,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z544,Z4382,Z544,Z544⟩,⟨Z1391,(R Z5423 u103 103),Z1391,Z1391⟩,⟨(R u60 Z2259 60),Z6436,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,(R Z7479 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4686,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1528 93),Z5549,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6786 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3550,Z7612,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7710,(R u65 Z25 65)⟩,⟨(R (R Z801 u8 8) u14 14),(R Z4942 u20 20),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z6862 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,⟨(R u93 Z1076 93),(R Z5196 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5802,Z1856,Z1856⟩,⟨(R u120 Z2764 120),Z7165,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R Z5315 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6232 u64 64),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7403 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4462,Z567,Z567⟩,⟨(R u60 Z1420 60),Z5455,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2310 45),Z6564,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7743,(R u1 Z42 1)⟩,⟨(R Z906 u20 20),Z4966,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5645,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6987,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3881,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z6000,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2817 120),Z7241,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4290 u20 20),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1346,(R Z5347 u20 20),Z1346,Z1346⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6308 u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7438 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z583,(R Z4522 u103 103),Z583,Z583⟩,⟨Z1456,(R Z5486 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2386 45),Z6660,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3437,Z7543,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R Z7802 u64 64),(R u1 Z90 1)⟩,⟨Z967,Z4989,Z967,Z967⟩,⟨Z1761,(R Z5681 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R Z7076 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4074,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 Z1158 24),Z5242,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7307,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z522,(R Z4338 u103 103),Z522,Z522⟩,⟨Z1369,(R Z5384 u20 20),Z1369,Z1369⟩,⟨(R Z2237 u99 99),Z6380,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7464 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,(R Z4589 u103 103),Z611,Z611⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2458 u64 64),Z6723,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3496,Z7564,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7826 u64 64),Z141⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u35 Z1824 35),(R Z5727 u103 103),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2682 49),Z7100,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨(R u24 Z1203 24),(R Z5269 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2035,Z6156,Z2035,Z2035⟩,⟨(R u106 Z2989 106),(R Z7352 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z548,Z4398,Z548,Z548⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨(R Z2264 u42 42),Z6496,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3327,(R Z7484 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z747,Z4922,Z747,Z747⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5557,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z6791 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7618,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7631 u64 64),(R u1 Z6 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4927,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6832,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3800,Z7834,(R Z165 u20 20)⟩,⟨Z1031,Z5024,Z1031,Z1031⟩,⟨Z1829,Z5755,Z1829,Z1829⟩,⟨(R u113 Z2719 113),Z7122,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4210,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5279,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6180,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7375,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z556,Z4422,Z556,Z556⟩,⟨Z1407,Z5437,Z1407,Z1407⟩,⟨Z2275,Z6520,Z2275,Z2275⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7717 u64 64),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4950 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5612,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6876,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨Z1095,(R Z5203 u20 20),Z1095,Z1095⟩,⟨Z1861,(R Z5830 u103 103),Z1861,Z1861⟩,⟨(R u120 Z2775 120),(R Z7188 u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z459,(R Z4258 u20 20),Z459,Z459⟩,⟨Z1323,(R Z5321 u20 20),Z1323,Z1323⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6256,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3054 60),(R Z7408 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z572,Z4490,Z572,Z572⟩,⟨(R u60 Z1432 60),Z5464,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,Z7749,(R u65 Z63 65)⟩,⟨Z923,(R Z4971 u103 103),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z7011,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3886,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1143 u88 88),Z5226,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R u120 Z2869 120),Z7266,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z499,(R Z4308 u20 20),Z499,Z499⟩,⟨Z1351,(R Z5358 u20 20),Z1351,Z1351⟩,⟨Z2189,(R Z6332 u80 80),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7443 u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z589,Z4536,Z589,Z589⟩,⟨(R Z1465 u124 124),Z5511,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2397 45),Z6680,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3465,Z7548,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3756,Z7808,(R u35 (R u1 Z101 1) 35)⟩,⟨Z979,Z4996,Z979,Z979⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5700,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R Z2626 u99 99),Z7084,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z320,Z4088,Z320,Z320⟩,⟨Z1187,(R Z5250 u103 103),Z1187,Z1187⟩,⟨(R Z1975 u110 110),(R Z6100 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z534,Z4362,Z534,Z534⟩,⟨Z1381,(R Z5406 u20 20),Z1381,Z1381⟩,⟨Z2242,(R Z6400 u64 64),Z2242,Z2242⟩,⟨(R u120 Z3305 120),(R Z7470 u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4614,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),Z5536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z6757,Z2467,Z2467⟩,⟨Z3505,Z7590,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3586,Z7692,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z776 u77 77),Z4932,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5589,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3818,Z7846,(R u72 Z173 72)⟩,⟨(R Z1038 u88 88),(R Z5034 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1833,(R Z5763 u103 103),Z1833,Z1833⟩,⟨Z2752,Z7132,Z2752,Z2752⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4218,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u29 Z1260 29),(R Z5287 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u72 Z2069 72),Z6204,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3007 60),Z7383,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z560,Z4432,Z560,Z560⟩,⟨Z1411,Z5444,Z1411,Z1411⟩,⟨(R u106 Z2283 106),(R Z6532 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3353,Z7496,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7725,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1623 24),Z5620,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2532 49),(R Z6932 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1106 24),Z5210,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1865 u99 99),Z5964,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2787,(R Z7196 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R Z4270 u20 20),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1330,(R Z5330 u20 20),Z1330,Z1330⟩,⟨(R u106 Z2166 106),Z6276,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3061 60),(R Z7415 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z576,Z4496,Z576,Z576⟩,⟨Z1442,Z5471,Z1442,Z1442⟩,⟨(R u45 Z2331 45),Z6632,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7527,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R Z7758 u64 64),(R u65 Z67 65)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨(R (R Z1733 u33 33) u42 42),Z5666,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2586 49),Z7029,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4060 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1147 u88 88),Z5233,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1946,(R Z6044 u80 80),Z1946,Z1946⟩,⟨(R u120 Z2877 120),Z7285,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4322,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1356,(R Z5371 u20 20),Z1356,Z1356⟩,⟨(R u35 Z2209 35),(R (R Z6348 u64 64) u80 80),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7448 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z595,(R Z4558 u103 103),Z595,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),Z5516,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),Z6692,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3472,Z7552,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7817 u64 64),(R u65 Z115 65)⟩,⟨Z984,Z5003,Z984,Z984⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5712,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u120 Z2660 120),Z7089,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4100,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨(R u35 Z1984 35),Z6120,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2946,Z7330,Z2946,Z2946⟩⟩,⟨⟨Z541,Z4377,Z541,Z541⟩,⟨Z1385,Z5420,Z1385,Z1385⟩,⟨(R u60 Z2250 60),Z6424,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,(R Z7476 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4642 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5543 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6782 u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3545,Z7607,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7706,(R u65 Z22 65)⟩,⟨Z796,(R Z4939 u20 20),Z796,Z796⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6858,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3824,(R Z7850 u64 64),(R u72 Z178 72)⟩,⟨Z1042,(R Z5193 u20 20),Z1042,Z1042⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R Z2757 u56 56),Z7152,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4230,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5305,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2073 120),Z6220,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3041,(R Z7398 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨Z1416,Z5449,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6552,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3363,Z7514,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7732 u64 64),(R u1 Z39 1)⟩,⟨Z903,Z4960,Z903,Z903⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z5214 u103 103),Z1114,Z1114⟩,⟨(R Z1869 u99 99),Z5980,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u63 Z2805 63),Z7208,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z488,(R Z4278 u20 20),Z488,Z488⟩,⟨Z1342,(R Z5338 u20 20),Z1342,Z1342⟩,⟨(R u106 Z2177 106),(R Z6292 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3068 60),(R Z7434 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z580,Z4516,Z580,Z580⟩,⟨Z1450,Z5479,Z1450,Z1450⟩,⟨(R u45 Z2383 45),Z6648,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3425,Z7540,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,Z7798,(R u65 Z71 65)⟩,⟨(R Z959 u20 20),(R Z4983 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5674,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u49 Z2590 49),(R Z7068 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4066,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u24 Z1153 24),Z5238,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7300 u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z517,Z4330,Z517,Z517⟩,⟨Z1360,(R Z5377 u20 20),Z1360,Z1360⟩,⟨Z2222,Z6369,Z2222,Z2222⟩,⟨(R Z3208 u110 110),(R Z7461 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z605,Z4570,Z605,Z605⟩,⟨(R u93 Z1488 93),Z5523,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2453,Z6704,Z2453,Z2453⟩,⟨Z3491,(R Z7556 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7822 u64 64),(R u65 Z126 65)⟩,⟨Z1017,Z5010,Z1017,Z1017⟩,⟨(R u35 Z1821 35),Z5720,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u120 Z2673 120),Z7093,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4116,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1197 u88 88),Z5263,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6144,Z2030,Z2030⟩,⟨(R u60 Z2961 60),Z7348,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z545,Z4384,Z545,Z545⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨Z2260,Z6440,Z2260,Z2260⟩,⟨Z3321,(R Z7480 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4702,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5551 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2491 49),(R Z6787 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3551,Z7614,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7711 u64 64),(R u65 Z26 65)⟩,⟨(R Z802 u8 8),(R Z4943 u20 20),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3858,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u93 Z1077 93),(R Z5197 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z5805,Z1857,Z1857⟩,⟨(R u120 Z2771 120),Z7168,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R Z5316 u20 20),Z1304,Z1304⟩,⟨Z2083,(R Z6236 u80 80),Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7404 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4470,Z568,Z568⟩,⟨(R u60 Z1423 60),(R Z5456 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6568 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7744,(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4967,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5653,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6994,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3882,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1138,Z5222,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6004,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z7242,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4292 u20 20),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1347,(R Z5352 u20 20),Z1347,Z1347⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6312 u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7439 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z584,(R Z4524 u103 103),Z584,Z584⟩,⟨(R Z1461 u124 124),Z5494,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2393 45),Z6664,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,Z7544,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7803,(R u1 Z91 1)⟩,⟨Z968,Z4991,Z968,Z968⟩,⟨(R u35 Z1770 35),(R Z5682 u103 103),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2605 113),(R Z7078 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨Z1161,Z5245,Z1161,Z1161⟩,⟨Z1969,Z6084,Z1969,Z1969⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7309,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z525,(R Z4340 u103 103),Z525,Z525⟩,⟨Z1370,(R Z5385 u20 20),Z1370,Z1370⟩,⟨Z2238,Z6384,Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7466 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4592 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5530,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2459 u64 64),Z6740,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3498,(R Z7565 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3793,Z7827,Z156⟩,⟨Z1024,Z5016,Z1024,Z1024⟩,⟨(R u35 Z1825 35),(R Z5730 u103 103),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2687 49),Z7103,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4196,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5271,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2041,Z6164,Z2041,Z2041⟩,⟨Z2990,Z7356,Z2990,Z2990⟩⟩,⟨⟨Z550,Z4401,Z550,Z550⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨(R u106 Z2269 106),Z6504,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3328,(R (R Z7485 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z748,Z4923,Z748,Z748⟩,⟨(R u93 Z1533 93),(R Z5560 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7625,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42279 ok42279)
