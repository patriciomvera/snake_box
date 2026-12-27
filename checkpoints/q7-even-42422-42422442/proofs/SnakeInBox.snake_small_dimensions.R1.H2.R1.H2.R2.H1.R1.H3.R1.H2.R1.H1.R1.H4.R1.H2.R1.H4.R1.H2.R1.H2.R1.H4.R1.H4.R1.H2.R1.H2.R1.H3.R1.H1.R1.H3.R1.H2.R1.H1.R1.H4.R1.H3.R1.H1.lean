import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 936857586492899398) (lf 57349)) (node (lf 1062952877763674252) (lf 94569274638376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 8855401035659521736776) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 8560172030501967134728) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111941) (lf 3408201) (lf 8781713142954398154832) (lf 110512261111941)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 138001058463756) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792429645) (lf 8560027917512914272268) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838659603) (lf 3473789) (lf 5838659603) (lf 5838659603)) (node (lf 2056363) (lf 819747496393097256) (lf 2056363) (lf 2056363)) (node (lf 729175) (lf 138004280049768) (lf 729175) (lf 729175)) (node (lf 132507192074449) (lf 7305793436785970806798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127005875314855) (lf 878307491728326696) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114603743) (lf 828739306377019400) (lf 17114603743) (lf 17114603743)) (node (lf 140204310192311) (lf 972878684648833046) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3358995) (lf 15839199340) (lf 1597587)) (node (lf 1071961176664260774) (lf 100067101294636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 136353133035596) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852417045) (lf 1130512367651176462) (lf 7852417045) (lf 7852417045)) (node (lf 132507057627309) (lf 1107986672799105036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 153937533648904) (lf 11678277678) (lf 153937533648904) (lf 153937533648904)) (node (lf 1135012671898681516) (lf 918826688195428392) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136904298930391) (lf 13153894427) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 57727112241161) (lf 819749701120606252) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 9150666020136072118318) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 78074452492296) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554777) (lf 118757322850326) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 8560262135479863541828) (lf 11074117765)) (node (lf 925737) (lf 11677581358) (lf 925737) (lf 925737)) (node (lf 61028331806791) (lf 137998641618964) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388489) (lf 6124958620587021942796) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3490145) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 1130531059751780372) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856700463) (lf 8781587004781436207116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 2089151) (lf 9372026945722454507560) (lf 2089151) (lf 2089151)) (node (lf 680011) (lf 1130533262801600592) (lf 680011) (lf 680011)) (node (lf 1135043461982863588) (lf 1044936278552674324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1044928033423917192) (lf 878307492667850806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 9371810780636921724982) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 828744803935240200) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 9002902910864219226148) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 9076770970644182138950) (lf 10134560903)) (node (lf 11363464594523139899412) (lf 138550545711156) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5436465229) (lf 1130517864806744072) (lf 5436465229) (lf 5436465229)) (node (lf 109412288176133265261412394) (lf 8559955859918876213260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 9150359772062875484200) (lf 499739) (lf 499739)) (node (lf 135804250415255) (lf 1130538756467507222) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788341934) (lf 7305586271203111387150) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 125906229502117) (lf 16643981379) (lf 125906229502117) (lf 125906229502117)) (node (lf 6778626117) (lf 9298023798844391161900) (lf 6778626117) (lf 6778626117)) (node (lf 8389402717) (lf 1130534363923857512) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 8560262109091584475156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7315234859) (lf 1144024269602144328) (lf 7315234859) (lf 7315234859)) (node (lf 128106595131529) (lf 918839882334961728) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 7969741112153366380552) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054572732) (lf 7674737338654227218470) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 13289062470) (lf 1138821)) (node (lf 3154468903) (lf 105564391079976) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162629) (lf 8855446071655795523656) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 7674737322161552801800) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 3440973) (lf 135253889826896) (lf 900812293645844612)) (node (lf 9002839869819446395028) (lf 112163608428616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 1130522263121756172) (lf 131956429430984) (lf 131956429430984)) (node (lf 110016382146554406048989228) (lf 7305658327697637818380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 9371765736944066543656) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 138005219573878) (lf 5973401673) (lf 5973401673)) (node (lf 1085498367919587536) (lf 7674737325460087685134) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 127005338427527) (lf 918841537642201128) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789314) (lf 7379562416274619760686) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2089183) (lf 76974940848136) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968232630) (lf 12349259798) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 7969885260326791331908) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 11543363628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 9372062994310682837068) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487820840) (lf 9076770936559321677832) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835723) (lf 3490135) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 15033172046) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973254165) (lf 1130533258372415502) (lf 5973254165) (lf 5973254165)) (node (lf 139104127393965) (lf 7969876222341210996748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237135) (lf 12080144436) (lf 1237135) (lf 1237135)) (node (lf 4228309039) (lf 9150503887250951602216) (lf 4228309039) (lf 4228309039)) (node (lf 136354476007638) (lf 1130517868967493702) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389599349) (lf 82473304375316) (lf 8389599349) (lf 8389599349))) (node (node (lf 7046766601) (lf 94568939372588) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852101) (lf 9150449850652492824628) (lf 48933703852101) (lf 48933703852101)) (node (lf 843877) (lf 828743704423596040) (lf 843877) (lf 843877)) (node (lf 136905775325369) (lf 828753601907441700) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 127556503011396) (lf 13221798021)) (node (lf 3691421747) (lf 136351119769646) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 2056219) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108474212521) (lf 7674485122781442850828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122893) (lf 3195235) (lf 122893) (lf 122893)) (node (lf 136902151184567) (lf 139654083887216) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 1130538756333289492) (lf 65426780905495) (lf 65426780905495)) (node (lf 110621361578709332567834670) (lf 8707836057283482812428) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1351717) (lf 14362632278) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 7895990184446622285868) (lf 12953559225) (lf 12953559225)) (node (lf 1810635) (lf 13959299099) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980596) (lf 7674728321559367811092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400875) (lf 963877535526600768) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7896125297933001785398) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 7969669054559328321544) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 8707836070477622345764) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 127556637229126) (lf 11208351879)) (node (lf 11363716799950764670996) (lf 112162400469046) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7583965263) (lf 1130533257969762312) (lf 7583965263) (lf 7583965263)) (node (lf 16040943819) (lf 9076464693983683182604) (lf 16040943819) (lf 16040943819))) (node (node (lf 945853788350218387) (lf 3162487) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 417835) (lf 7379481348182792060968) (lf 417835) (lf 417835)) (node (lf 135804653068487) (lf 138001058676774) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856946257) (lf 6125057700878335901710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 8855401020266358947884) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305037) (lf 1130534364192292972) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 118757188632596) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1135012667535769664) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 882806691161735176) (lf 16443613413) (lf 16443613413)) (node (lf 69826975227999) (lf 8707800042780114944038) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1071971072872398928) (lf 1138823)) (node (lf 61026049777679) (lf 117659019165736) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 9372062992111659581512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 8781541966586139164680) (lf 15638257863) (lf 15638257863))) (node (node (lf 80396297311661228071944203) (lf 3359055) (lf 134154915053656) (lf 80396297311661228071944203)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 1130537656284774412) (lf 7718232147) (lf 7718232147)) (node (lf 139104127639757) (lf 8707610877302113878028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14429905047) (lf 3539327) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 8265006128515753967656) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1130517868833275972) (lf 8120901705) (lf 8120901705)) (node (lf 7986913395) (lf 108861181181966) (lf 7986913395) (lf 7986913395))) (node (node (lf 8486322021408760414342) (lf 1080971124227833896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 900815588220796974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348696) (lf 828740405888663560) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2039929) (lf 107762206408726) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 108864805060676) (lf 2483200005)) (node (lf 385065) (lf 136350985551916) (lf 385065) (lf 385065)) (node (lf 130306960629901) (lf 1135043453861691470) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205353373736) (lf 129751499767816) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 17046683726) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262711205956) (lf 16845488142) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9298240007368015970476) (lf 7674737324360576057356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1826959) (lf 13087719478) (lf 1826959) (lf 1826959)) (node (lf 12953575599) (lf 1116985074618318888) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 1130533262130511942) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389300) (lf 7674593213570546450452) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 128105521160359) (lf 1135001675037114412) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 1080962874132250676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 7969660047360073564168) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 1044936279626416164) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 7969930297422576746566) (lf 2617319431)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 1130485978969063432) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136904835670185) (lf 5534689831825006821388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 663567) (lf 3211625) (lf 663567) (lf 663567)) (node (lf 136901614280873) (lf 6420241649148895789096) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511405016791359471638) (lf 138001058545686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192058031) (lf 127552744914956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 2056415) (lf 1130533263338471512) (lf 2056415) (lf 2056415)) (node (lf 66528440377431) (lf 7674737328758622568468) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11611234443) (lf 109964249645128) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 1080963973643878454) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852597349) (lf 7305649318299359805448) (lf 7852597349) (lf 7852597349)) (node (lf 68727329366077) (lf 130852890460196) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 8560262142076933308496) (lf 13356032135)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965261) (lf 9127026696) (lf 7583965261) (lf 7583965261)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 434197) (lf 3424633) (lf 434197) (lf 434197)) (node (lf 1548467) (lf 9150368779262130241576) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 1130533259983028262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7584211025) (lf 91268994875406) (lf 7584211025) (lf 7584211025))) (node (node (lf 88859811120685952419553314) (lf 774711505823563816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 9150666019036560490540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 134150351650836) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 130303739125901) (lf 138551552344142) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 9298239982621621616704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1044936277747367944) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 118758396592166) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204363) (lf 3522827) (lf 1098997068683182168) (lf 1204363)) (node (lf 131404458746023) (lf 138549740404776) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1144026463994495052) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3178833) (lf 135255768875116) (lf 11476787339)) (node (lf 11437512780695877238806) (lf 13690847308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16309182611) (lf 1130485979371716622) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 936849886958714892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877321) (lf 13087604776) (lf 5972877321) (lf 5972877321)) (node (lf 16980123837) (lf 8855337967672552390696) (lf 16980123837) (lf 16980123837)) (node (lf 6510288969) (lf 1130533261996294212) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 9076770939857856561166) (lf 16577880275) (lf 16577880275))) (node (node (lf 22542605918217) (lf 1144021519011135528) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8855355985369596788782) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025179345) (lf 7969633025762309292040) (lf 123710025179345) (lf 123710025179345)) (node (lf 1693419988264583256) (lf 7969930271034297679894) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 8781587035567761784900) (lf 10000343173)) (node (lf 532525) (lf 100067235512366) (lf 532525) (lf 532525)) (node (lf 8707854109071898132620) (lf 9298276029010826690656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 135249057988616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711091220) (lf 1130511268542185492) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 69826572574827) (lf 9076689873965052117004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1835200) (lf 13423108168) (lf 1835200) (lf 1835200)) (node (lf 1564855) (lf 9371909852132142661672) (lf 1564855) (lf 1564855)) (node (lf 761883) (lf 13288128539) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 882806691967041556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 128104447385737) (lf 878307492130979886) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 9372080995515052818484) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 9187586568371679461560) (lf 8560172045895129923620) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 9002947965552190685254) (lf 2617434119)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 882780298318929928) (lf 1712209) (lf 1712209)) (node (lf 9150634525732254580904) (lf 7231790286609372577804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1225023080049508360) (lf 3195245) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1116994424628740264) (lf 774711500119310376) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 122610110881991) (lf 1130531059885998102) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144046262788374758) (lf 135249326424076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 125905692598437) (lf 16107462768) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 864785691690139692) (lf 1663171) (lf 1663171)) (node (lf 1126021967398977738) (lf 14496235547) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440148023) (lf 7969930269934786052116) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15771984011) (lf 1117002669690388552) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 9371954895824997842998) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 828753600028393480) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 7674728331454972461094) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 335881) (lf 3211591) (lf 8707908152260916215888) (lf 335881)) (node (lf 134702859493557) (lf 109964048269376) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461298487368) (lf 666609718919331852) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 59930564993069) (lf 6125057699778824273932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 98966046916740) (lf 3375485) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 9150395800859894513704) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 16845684774) (lf 1777753) (lf 1777753)) (node (lf 7584161873) (lf 972878684111962126) (lf 7584161873) (lf 7584161873))) (node (node (lf 100617059377319) (lf 878300894658461736) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 6715425586424339398702) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 16846340214) (lf 6376054863) (lf 6376054863)) (node (lf 140204310421687) (lf 91269531746326) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 130304812884109) (lf 1117024662070427760) (lf 130304812884109) (lf 130304812884109)) (node (lf 7181279307) (lf 918844280381472840) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 12349145096) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443547838) (lf 936856486981271620) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 972886383511928902) (lf 286725)) (node (lf 8707709974640019669132) (lf 95668786282536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 9150548940839411433544) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 8707745983091911983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 92368171745412) (lf 3457353) (lf 129756331606096) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 136352327729216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1130511268005314572) (lf 123159329734856) (lf 123159329734856)) (node (lf 59930162339885) (lf 8707601870102859120652) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3691175943) (lf 3506557) (lf 3691175943) (lf 3691175943)) (node (lf 1126004373065187498) (lf 7896026211044618059816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 66526963769431) (lf 138004548485228) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856721) (lf 7674728318260832927758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127004935774343) (lf 900812295390167080) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 8264961095818015064110) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843423) (lf 7231754255613330292744) (lf 1843423) (lf 1843423)) (node (lf 135805189939383) (lf 1044936278686892054) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3391763) (lf 16376070260) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 105564659515436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 3539285) (lf 5167489035) (lf 5167489035)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241853509) (lf 1130517865209397262) (lf 6241853509) (lf 6241853509)) (node (lf 139104127590605) (lf 12349177868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 153937533632520) (lf 11677491246) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362592311) (lf 7896125290236420390952) (lf 4362592311) (lf 4362592311)) (node (lf 136903762043081) (lf 13154345028) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131123) (lf 7674521155976508391444) (lf 8121131123) (lf 8121131123))) (node (node (lf 2751766537) (lf 864785697394393132) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745223) (lf 9298276001523035996206) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101305041) (lf 5534689829625983565832) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554745) (lf 127553416003606) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 118760409858116) (lf 13221601413)) (node (lf 925761) (lf 117659421818926) (lf 925761) (lf 925761)) (node (lf 44535523106831) (lf 137999849668635) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388457) (lf 828740406157099020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 101717107974313) (lf 139653010145376) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426781003847) (lf 1130533258775068692) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826438324303) (lf 9076734909961325903884) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1368227) (lf 1335374) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 1130534362313244752) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513076) (lf 1098979474081218580) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8560118005452542083208) (lf 900827140072210486) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 7231799291609604079624) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 108862657576996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 118760544075846) (lf 11208302727)) (node (lf 11363716799950764785700) (lf 139650057355316) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5436465225) (lf 972852292208517128) (lf 5436465225) (lf 5436465225)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 9371720700947792756776) (lf 516147) (lf 516147)) (node (lf 135804116164807) (lf 16845553686) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144045712696983726) (lf 7969669057857863204878) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 125905692565637) (lf 16644595832) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167947781) (lf 7527172396562072010796) (lf 5167947781) (lf 5167947781)) (node (lf 761933) (lf 1130537662458789992) (lf 761933) (lf 761933)) (node (lf 113038991888536552793096246) (lf 8707836061681529323540) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3020201997) (lf 112163272900684) (lf 3020201997) (lf 3020201997)) (node (lf 128107668971721) (lf 7896125303430559924288) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645)) (node (lf 1139548160517701820) (lf 7969885243834116915238) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 972891881070067792) (lf 1204357)) (node (lf 3154436111) (lf 109962437656616) (lf 3154436111) (lf 3154436111)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 7969885227341442498568) (lf 6912794663) (lf 6912794663))) (node (node (lf 109962438189190) (lf 3457357) (lf 127557845188696) (lf 109962438189190)) (node (lf 9002857884217955877012) (lf 13422411848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 1130531059214909452) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091627) (lf 7674593209172499939340) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 7379562412976084877352) (lf 8389140541) (lf 8389140541)) (node (lf 8120901719) (lf 2056376) (lf 8120901719) (lf 8120901719)) (node (lf 132507124990160) (lf 7969885230639977381902) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6715398561535624495238) (lf 963877533915988008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 8855301942174068244526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 5460875831733246869512) (lf 1843297) (lf 1843297)) (node (lf 9150697582724241866934) (lf 7305793441184017317910) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 8560181070686570725444) (lf 1409392645)) (node (lf 4362461229) (lf 117659287601196) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 1080981565829988430) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 118756383326216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669463) (lf 16107044942) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852466197) (lf 1130534357884059662) (lf 7852466197) (lf 7852466197)) (node (lf 9298240007368016167116) (lf 8560172032700990390284) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1564823) (lf 13087703092) (lf 1564823) (lf 1564823)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 136354006221000) (lf 972886377069330459) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867061) (lf 7969732111551181389844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101716168335525) (lf 1080958479508570156) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 9298023803242437673012) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 7231790284410349322248) (lf 942187) (lf 942187)) (node (lf 136905641238745) (lf 7305658340891777351716) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 129755526299716) (lf 7231862348606289805445)) (node (lf 3691405331) (lf 138550143057966) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 1130480481410842632) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803273) (lf 7969633027961332547596) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435940877) (lf 3309923) (lf 5435940877) (lf 5435940877)) (node (lf 136901614297257) (lf 138555109113976) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215151174) (lf 9932333076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735787) (lf 9076770938758344933388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29140078338053) (lf 14362001475) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056413) (lf 13959651408) (lf 2056413) (lf 2056413)) (node (lf 1135043461982748852) (lf 7969876226739257507860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154485291) (lf 1080969474624847936) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 8855355989767643299894) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 82472499068936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 9002983975657512042532) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 130855172161606) (lf 13355835527)) (node (lf 101716973740197) (lf 12214452278) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1130534357481406472) (lf 5436448841) (lf 5436448841)) (node (lf 16040943787) (lf 81373255860236) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 417819) (lf 7895990182247599030312) (lf 417819) (lf 417819)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (node (lf 7584211053) (lf 90169483231246) (lf 7584211053) (lf 7584211053))) (node (node (lf 8412526037914533249156) (lf 17046986878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 9150548925446248644652) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 127553281785876) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 90673421238057828838834188) (lf 117660831105102) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 9150548936441364922432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 891813890416492552) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529118) (lf 9002947947960004640806) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204359) (lf 3358987) (lf 1107999869891428432) (lf 1204359)) (node (lf 96218744414351) (lf 123156577386536) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3408207) (lf 135254426697816) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151123) (lf 1130538755796418572) (lf 5839151123) (lf 5839151123)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870385950048390) (lf 131954482479139) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658900736126696718380) (lf 8855301938875533361192) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 729161) (lf 972885277557686299) (lf 729161) (lf 729161)) (node (lf 16577896691) (lf 7969930266636251168782) (lf 16577896691) (lf 16577896691))) (node (node (lf 8486322024707295297670) (lf 1116985077504344104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 7231763262812585050120) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 7674737329858134196246) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 7969930296323065118788) (lf 4630683653)) (node (lf 532527) (lf 138550008840236) (lf 532527) (lf 532527)) (node (lf 8707854109071898132676) (lf 8855446079352376918102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 9003083039456151584776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112161729912970) (lf 3490139) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200349672228290580) (lf 1130485979774369812) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 9298226494919463764140) (lf 7969885229540465754124) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12819030159) (lf 12886237248) (lf 12819030159) (lf 12819030159)) (node (lf 1581247) (lf 1144006672785195048) (lf 1581247) (lf 1581247)) (node (lf 761939) (lf 1130534361642156102) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 7969741118750436147220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 128104447402121) (lf 1135014320024813612) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 1116991671688085556) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 8559955857719852957704) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 1062950678135930916) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 1130493675550572552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 6051198665889813790732) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 106505) (lf 3260777) (lf 106505) (lf 106505)) (node (lf 136902151184553) (lf 7084324435803647606824) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038939215052822) (lf 1130511268676403222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735727) (lf 129751768203276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9371765739143089799212) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 1130534362850115672) (lf 1728715) (lf 1728715)) (node (lf 66528440377399) (lf 7969885233938512265236) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15772000427) (lf 963880282359513160) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 8265105215404137693238) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258181) (lf 7969732104954111623176) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 134151425392676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 8781623070961850581072) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 136351656640566) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 16845438984) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930667) (lf 7969669056758351577100) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 98966046916740) (lf 3449251) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 9371729708147047514152) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 1130534359494672422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129722695761) (lf 882806691564388366) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811084653856798556166) (lf 878296496611885096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 9298239971626505338924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338135) (lf 16846274670) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 90170020102166) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 103915460010125) (lf 139651063988302) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 9298276011418640646208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1062950676256882696) (lf 15369543845) (lf 15369543845)) (node (lf 115457101795695841518534718) (lf 127554489745446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335435) (lf 3440913) (lf 1108004267937939544) (lf 1335435)) (node (lf 131403384938639) (lf 139649252048936) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 8707800026287440527368) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3211601) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544503480342) (lf 117661435084876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1089988771729391762) (lf 1130494775464869902) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507057823917) (lf 972878683977744396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972860937) (lf 11544059948) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 9150485872852442087464) (lf 12685058221) (lf 12685058221)) (node (lf 8120967257) (lf 1130534361507938372) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 118756785979406) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112241189) (lf 783720904101576748) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1080959575597367342) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321433) (lf 8559928836122088685576) (lf 15101321433) (lf 15101321433)) (node (lf 1693419988264484952) (lf 8560226081394077073430) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9002947964452679057476) (lf 11074084997)) (node (lf 7583834157) (lf 105564793733166) (lf 7583834157) (lf 7583834157)) (node (lf 8707854107422429315212) (lf 9372063005305799114848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 5460875833932270125068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723147) (lf 3408225) (lf 5301723147) (lf 5301723147)) (node (lf 9076626847213796245654) (lf 139652339056726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 69826572574823) (lf 108861046964236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9150593959243499175976) (lf 17114325175) (lf 17114325175)) (node (lf 778323) (lf 16845946950) (lf 778323) (lf 778323)) (node (lf 139104933028021) (lf 891813891221798932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 128105521160329) (lf 900815593925050414) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 7527136373262611120182) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 9076464691784659927048) (lf 1990887) (lf 1990887)) (node (lf 1121531562716496056) (lf 107763145932836) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 9076734941847163109446) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 1130511267736879112) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150666052579047833768) (lf 7305577262904345001996) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1116998273120780456) (lf 7895981175048344272936) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 122610110881943) (lf 1130533258909286422) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372026984762366017710) (lf 5534689832924518449166) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99517145063557) (lf 16107044931) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 14496522328) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 8560226080294565445652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8633859947400709554314) (lf 1117002671837872200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 9372026953419035902006) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527037) (lf 7969876236634862157862) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 598025) (lf 3293511) (lf 9003056057440805912656) (lf 598025)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1130484879725854732) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727060930637) (lf 828752500785184780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12080816260) (lf 3391869) (lf 12080816260) (lf 12080816260)) (node (lf 2056383) (lf 9297969753449839362088) (lf 2056383) (lf 2056383)) (node (lf 6510288983) (lf 138001864130628) (lf 6510288983) (lf 6510288983)) (node (lf 13577312605488510992464) (lf 1044936278150021134) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96218610196615) (lf 819747502097350696) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821735768226848834) (lf 9150395804158429397038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8523604055) (lf 5239505895649074839560) (lf 8523604055) (lf 8523604055)) (node (lf 135805995245751) (lf 882806692101259286) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 846771849111306380) (lf 1135039060579942512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 7305793433487435923464) (lf 7986815079) (lf 7986815079)) (node (lf 1148555359906676926) (lf 1044942878038360132) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 1098987173078532166) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 98967321215016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 9298122893429356281928) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 9002893888271801679880) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 3375437) (lf 130855843250256) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 1130512367516958732) (lf 131955422757064) (lf 131955422757064)) (node (lf 68726792233005) (lf 90169349013516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 138004682702958) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367919587536) (lf 8560172033800502018062) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100617059360903) (lf 900827139132686376) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 9150404811357684154414) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 7674476113383164837896) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363734) (lf 1098979474215436310) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1089541) (lf 3375385) (lf 16510287990) (lf 1089541)) (node (lf 1071961176664260750) (lf 109962706092076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 9298239989218691383372) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642313) (lf 8707836055084459556872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167489029) (lf 3359063) (lf 5167489029) (lf 5167489029)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241853461) (lf 1130522263255973902) (lf 6241853461) (lf 6241853461)) (node (lf 139104127590573) (lf 7305793435686459179020) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221203) (lf 13087653934) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 8265060171711282511912) (lf 4362592303) (lf 4362592303)) (node (lf 136904298930377) (lf 16845930564) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566579) (lf 7969669061156398088212) (lf 8389566579) (lf 8389566579))) (node (node (lf 7046766629) (lf 900827139401121836) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964745) (lf 7527091336166825705524) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272273) (lf 6051198663690790535176) (lf 15101272273) (lf 15101272273)) (node (lf 136905775456473) (lf 130851950936086) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 9003056050843736145988) (lf 11074183301)) (node (lf 11216124835161132335144) (lf 123156980039726) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 61028331806735) (lf 138004682096667) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835899593) (lf 7231763265011608305676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95667109314694) (lf 3539297) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297269) (lf 136355548954736) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426781003799) (lf 1130534358286712852) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826438291535) (lf 114358605185036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400995) (lf 639043) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 9372062974519473537064) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827037) (lf 1130537660848177232) (lf 1827037) (lf 1827037)) (node (lf 1135043461982863540) (lf 12349243412) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1044936279962468488) (lf 918841539252813888) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 9298059833138968330294) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 7305586267904576503816) (lf 1925283) (lf 1925283)) (node (lf 1007723) (lf 114360215797796) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 9003056051943247773766) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 105565330604086) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62128917192783) (lf 1130522262853320712) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 8781316788803793485836) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 6715398561528040243240) (lf 516139) (lf 516139)) (node (lf 118211661586583) (lf 1130533259848810532) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 9076473702282449567758) (lf 1974385) (lf 1974385))) (node (node (lf 6641602578041397330052) (lf 16912769148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1024093) (lf 1130538761970434152) (lf 1024093) (lf 1024093)) (node (lf 140204444672243) (lf 9002983966861419020308) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7315234853) (lf 1080976073842098252) (lf 7315234853) (lf 7315234853)) (node (lf 119311039013001) (lf 1080969471202017344) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 9002758780282980319240) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 108862791794726) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1044949475108126800) (lf 1335429)) (node (lf 7449468967) (lf 112161460944936) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 8560181037701221892104) (lf 16040927463) (lf 16040927463))) (node (node (lf 109962438189188) (lf 3490125) (lf 129756868477016) (lf 109962438189188)) (node (lf 9002857885867424645268) (lf 117661166649416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1130533258238197772) (lf 1728595) (lf 1728595)) (node (lf 132507057873101) (lf 7969741114352389636108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 7527136365566029725736) (lf 4094074925) (lf 4094074925)) (node (lf 8120967257) (lf 891820483057057819) (lf 8120967257) (lf 8120967257)) (node (lf 132507124957392) (lf 8560181040999756775438) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8486322024707362447522) (lf 1008898686447255592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 9150449847353957941294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12986944728738600517712) (lf 6051171642093026263048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957162926262) (lf 7674728322658879438870) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 9002902928456405270596) (lf 2483134469)) (node (lf 385069) (lf 123156845821996) (lf 385069) (lf 385069)) (node (lf 121509793800333) (lf 1117015860944044110) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 127552476479496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94567463469188) (lf 3359067) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617327796375) (lf 16643981390) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852499013) (lf 1130537656418992142) (lf 7852499013) (lf 7852499013)) (node (lf 9298240007368016167084) (lf 8707745985290935238668) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1826967) (lf 12215148598) (lf 1826967) (lf 1826967)) (node (lf 8523341871) (lf 9371864816135868874792) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454570696) (lf 1130522267014070342) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 90169885884436) (lf 8121131061) (lf 8121131061))) (node (node (lf 92919941079177) (lf 1080971124496269356) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 7896107282434980642868) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 7305577260705321746440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238713) (lf 7969741127546529169444) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1105927) (lf 3473717) (lf 130855037943876) (lf 1105927)) (node (lf 7717969971) (lf 139649654702126) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929465414) (lf 1130481580922486792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803241) (lf 8707502790911056789516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 122889) (lf 3342691) (lf 122889) (lf 122889)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (node (lf 103366625961301253300994070) (lf 9933119508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 118756651761676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88253503491431971867082756) (lf 14362894422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 1827027) (lf 16846028880) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 90068884478223274941366282) (lf 918844280247222339) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 9150503894947532996662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 118758262374436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 134153707094086) (lf 11208417415)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 1130537656016338952) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 6051207673089068548108) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556941843) (lf 3342711) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124558540946620442) (lf 8264925063722461151272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 828753600431046670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8412526040113556504708) (lf 17046683715) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649893058) (lf 9371909854331165917228) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353229) (lf 16846258284) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 129752305074196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95119232770189) (lf 131954482479182) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 9371909865326282195008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 936849886690279432) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529086) (lf 114360350015526) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335431) (lf 3391755) (lf 13960151120) (lf 1335431)) (node (lf 131403384971431) (lf 131952670539816) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 963882476215320652) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 108860778528776) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3440975) (lf 134155988795496) (lf 11476770955)) (node (lf 11437512784544503578662) (lf 138551887888456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16309215443) (lf 9395462156) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 882806691430170636) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675913) (lf 11274616867) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 7527172394363048755240) (lf 12953559221) (lf 12953559221)) (node (lf 991321) (lf 1130522266879852612) (lf 991321) (lf 991321)) (node (lf 16443662547) (lf 8560226076996030562318) (lf 16443662547) (lf 16443662547))) (node (node (lf 1384489) (lf 1134999476013858856) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 9371846805035894243374) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 7305550239107557474312) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440295513) (lf 8560181045397803286550) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 925743) (lf 139649520484396) (lf 925743) (lf 925743)) (node (lf 8117504253868195217548) (lf 9150593984532266614870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 130851011411976) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3539291) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711205908) (lf 1130494775867523092) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9298240007367613317292) (lf 8560181039900245147660) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122058542596238) (lf 12885450816) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114341567) (lf 8855401018067335692328) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 1130537660177088582) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 8560036929110215540756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101716168319113) (lf 1144008874291871788) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333810761) (lf 9150593965840568942644) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933496) (lf 12349374500) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 8707800060372300988486) (lf 2617368583)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 1130494775062216712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 6124985642184786214924) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 663565) (lf 3309929) (lf 663565) (lf 663565)) (node (lf 864792845495992488) (lf 7379472340983537303592) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 1130512368188047382) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 130851279847436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99517413531813) (lf 15033983072) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 2056403) (lf 1130537661385048152) (lf 2056403) (lf 2056403)) (node (lf 69827109511255) (lf 8560181044298291658772) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745452171) (lf 1080973869248479267) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 9150548930943806783542) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 1044936279760633894) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1122313) (lf 3293509) (lf 9076770976141740277840) (lf 1122313)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965257) (lf 1130481581190922252) (lf 7583965257) (lf 7583965257)) (node (lf 68726792478797) (lf 9076473701182937939980) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10000416900) (lf 3187075) (lf 10000416900) (lf 10000416900)) (node (lf 2056381) (lf 7379508369780556333096) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061472918) (lf 1130537658029604902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7584194665) (lf 891813890819145742) (lf 7584194665) (lf 7584194665))) (node (node (lf 88859811120682653817520134) (lf 878297596123529256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 9372026947921477763116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338127) (lf 1130538762775740532) (lf 6510338127) (lf 6510338127)) (node (lf 136905775308983) (lf 7305658333195195957270) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130304812884133) (lf 1080981571400237142) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 9372062987713613070400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 1098979473275912200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555360443678942) (lf 135251071254566) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597579) (lf 3457297) (lf 14497022040) (lf 1597579)) (node (lf 131404458745999) (lf 95669054717996) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 8855401037858544992332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 8781587002582412951560) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 123158993305676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973368901) (lf 138001058480142) (lf 5973368901) (lf 5973368901)) (node (lf 139104396091597) (lf 1044936278015803404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056275651919880) (lf 11543273516) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091061) (lf 9298059825442386935848) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 1130537660042870852) (lf 8120901705) (lf 8120901705)) (node (lf 16309182643) (lf 127552879132686) (lf 16309182643) (lf 16309182643))) (node (node (lf 2751782921) (lf 878297596391964716) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 9150593962542034059310) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321425) (lf 8707502788712033533960) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988130267224) (lf 9076734915458884042774) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 9076734940747651481668) (lf 13221568645)) (node (lf 925741) (lf 109962840309806) (lf 925741) (lf 925741)) (node (lf 8707854109071898083468) (lf 9298276037806919712880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608430249) (lf 5534662810227242549260) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301723143) (lf 3440993) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1130517865612050452) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826572574799) (lf 8560226075896518934540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 9150666016837537234984) (lf 1564847) (lf 1564847)) (node (lf 778315) (lf 1130522267685158992) (lf 778315) (lf 778315)) (node (lf 136905641205941) (lf 936849887495585812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 828755251310133384) (lf 900827139535339566) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135164195684672269221896) (lf 7896071254737473241142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (node (lf 1121530463204868280) (lf 8560181053094384680996) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 114362497499206) (lf 4765048839)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 891787497707888648) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052578913616040) (lf 7674512144379207122956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 8264916056523206393896) (lf 516157) (lf 516157)) (node (lf 135804250415303) (lf 1130534358420930582) (lf 135804250415303) (lf 135804250415303)) (node (lf 1080995317913796782) (lf 828743704826249230) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125906229469349) (lf 16107724912) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 8855301941074556616748) (lf 1613893) (lf 1613893)) (node (lf 794717) (lf 16846094424) (lf 794717) (lf 794717)) (node (lf 69826975260727) (lf 8781587009179482718228) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9298276005921082507318) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703836) (lf 8560172046994641551398) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4899282953) (lf 3342663) (lf 9076843033735778336848) (lf 4899282953)) (node (lf 134702591025317) (lf 12885540928) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1130485979237498892) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930605) (lf 7305649320498383061004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7084369471799921393704) (lf 1466539) (lf 1466539)) (node (lf 5973401673) (lf 138002669437008) (lf 5973401673) (lf 5973401673)) (node (lf 132507192107241) (lf 1107986672933322766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127005338443943) (lf 878301994170105896) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 7084369475098456277038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523604047) (lf 5460866824533992112136) (lf 8523604047) (lf 8523604047)) (node (lf 140204310323415) (lf 891813891356016662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1062952877763674276) (lf 1144046259834699888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1080973869248528456) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 7674728314962298044424) (lf 7047274567) (lf 7047274567)) (node (lf 9408965512754617893054) (lf 1098986073566904388) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 1106053) (lf 3326211) (lf 1107994372333289542) (lf 1106053)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 9371909869724328706120) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 107761266884616) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812293645844612) (lf 3391821) (lf 134154378182736) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 1130517865075179532) (lf 131956429430988) (lf 131956429430988)) (node (lf 110016824881924623630630988) (lf 7231871351402665394188) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 9150404808059149271080) (lf 4362575925) (lf 4362575925)) (node (lf 66526426882121) (lf 138005085356148) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124990184) (lf 107761669537806) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 127005875364007) (lf 918826688060915747) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 9371765740242601426990) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827031) (lf 7969624018563054534664) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363702) (lf 1107986673470193686) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 1071961176664227982) (lf 112161729380396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301325) (lf 9298276018015710412876) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205487820872) (lf 8781623031379431981064) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167751181) (lf 3424599) (lf 5167751181) (lf 5167751181)) (node (lf 101717107859607) (lf 14362001486) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852466245) (lf 1130531059349127182) (lf 7852466245) (lf 7852466245)) (node (lf 130307497500845) (lf 7674728317161321299980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 221195) (lf 12080930868) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 8855355982071061905448) (lf 8523358271) (lf 8523358271)) (node (lf 123159866687688) (lf 936857579513495579) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852679221) (lf 8559964871516177481748) (lf 7852679221) (lf 7852679221))) (node (node (lf 57727112224777) (lf 918841537910636588) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 819754093462863924) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 6124985639985762959368) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905775456441) (lf 134150485868566) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 9076843027138708570180) (lf 13221666949)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 138005084799003) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 7305550241306580729868) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739465) (lf 3162467) (lf 1006739465) (lf 1006739465)) (node (lf 106115288719529) (lf 138554572243056) (lf 106115288719529) (lf 106115288719529)) (node (lf 65427317907527) (lf 1130537656821645332) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826438094895) (lf 8560262104693537964044) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1466531) (lf 1597518) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 7084333445201925619756) (lf 12953575609) (lf 12953575609)) (node (lf 1810643) (lf 1130538760359821392) (lf 1810643) (lf 1810643)) (node (lf 1117027414004498612) (lf 7305793440084505690132) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1044936279962452104) (lf 107215269249088) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 9371846809433940754486) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 7674521149379438624776) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 8560262117887677497380) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 9076843028238220197958) (lf 10134610055)) (node (lf 11363716796102272647188) (lf 109963377180726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510223439) (lf 1130531058946473992) (lf 6510223439) (lf 6510223439)) (node (lf 15906726059) (lf 9002677717688710758412) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 3195253) (lf 14161436819) (lf 14161436819)) (node (lf 516123) (lf 7084333443002902364200) (lf 516123) (lf 516123)) (node (lf 135804116164759) (lf 16845668388) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946281) (lf 82472901722126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8412526040113757855906) (lf 16912449603) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 1144008871808450604) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 16846225512) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 9076770943156391444500) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7315234829) (lf 1135019269370642508) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 1116998268757852224) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 91268592222216) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 8560226090190170095654) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1062963873617641552) (lf 1597573)) (node (lf 61026049810471) (lf 11274928168) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 9372026963314640552008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 8707754990291166740488) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3539277) (lf 130856380121176) (lf 1006739467)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 712787) (lf 1130534357749841932) (lf 712787) (lf 712787)) (node (lf 132507057873069) (lf 8560036924712169029644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429642887) (lf 3506559) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 864783492666884136) (lf 8389107765) (lf 8389107765)) (node (lf 794713) (lf 1130512371275055172) (lf 794713) (lf 794713)) (node (lf 132506990739664) (lf 9076689875064563744782) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 8486285992611741450374) (lf 1080956277062172707) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 7527172397661583638574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 6124958618387998687240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372058511608756486326) (lf 8560172038198548529174) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 9076689904751377694788) (lf 4630618117)) (node (lf 7583686701) (lf 131952938975276) (lf 7583686701) (lf 7583686701)) (node (lf 130305886822541) (lf 1144046255204073550) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 9003074032256896827400) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112159649513604) (lf 3391835) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968418983) (lf 16912449614) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852302357) (lf 1130538755930636302) (lf 7852302357) (lf 7852302357)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1564815) (lf 12214362166) (lf 1564815) (lf 1564815)) (node (lf 12953575607) (lf 1080956277062484008) (lf 12953575607) (lf 12953575607)) (node (lf 136354476007624) (lf 1130531063107223622) (lf 136354476007624) (lf 136354476007624)) (node (lf 8389566517) (lf 7305658332095684329492) (lf 8389566517) (lf 8389566517))) (node (node (lf 101716168335497) (lf 1116987276527599660) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745221) (lf 8855355988668131672116) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581)) (node (lf 136905641107641) (lf 91270471270436) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 134153572876356) (lf 1543577607)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 1130484879457419272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789159081) (lf 78074720927756) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435940873) (lf 3178857) (lf 5435940873) (lf 5435940873)) (node (lf 136902151184565) (lf 139654889193596) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151126) (lf 16845537300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735783) (lf 9003056020057410568204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88255274414894044227608610) (lf 15033172003) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 1130531064315183192) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 107762072190996) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 9371864823832450269238) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 7231862342004387381256) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 135253218738246) (lf 13355901063)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 1130538755527983112) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 828744804203675660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3556941829) (lf 3375481) (lf 3556941829) (lf 3556941829)) (node (lf 1564861) (lf 8855220874082240544808) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584211049) (lf 8560036925811680657422) (lf 7584211049) (lf 7584211049))) (node (node (lf 1368103) (lf 17047249022) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9150593961442522431532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138553499295948) (lf 1130537662861443182) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204444672183) (lf 130851816718356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 130303739125925) (lf 136352529055822) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9150666030031676768320) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 972878683709308936) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 8560262118987189125158) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597575) (lf 3490059) (lf 1044953873154637912) (lf 1597575)) (node (lf 131403384971407) (lf 136350717116456) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 1080976068271784012) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 7969930263337716285448) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3457359) (lf 135255500439656) (lf 13624254603)) (node (lf 11437512784544503578646) (lf 139651399532616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 16845471756) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 891813890684928012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5972877333) (lf 11275624488) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 7896107275837910876200) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769417) (lf 1130531062973005892) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 2751782949) (lf 1144006675268616232) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 7896125293534955274286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 7674485120582419595272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077785) (lf 108861718052886) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8707800059272789360708) (lf 9463472261)) (node (lf 368681) (lf 98967723868206) (lf 368681) (lf 368681)) (node (lf 8707800064226900869260) (lf 9371954913417183887446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 134149546344456) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112161729912964) (lf 3318163) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308436063285182484) (lf 138001058529300) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 1843393) (lf 13087801408) (lf 1843393) (lf 1843393)) (node (lf 12819292335) (lf 9150548923247225389096) (lf 12819292335) (lf 12819292335)) (node (lf 1007709) (lf 1130538759688732742) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 91269397528596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 128105521160357) (lf 864786796906020910) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852041) (lf 9298167918430513791028) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876131) (lf 8781316786604770230280) (lf 1876131) (lf 1876131)) (node (lf 1121531563521802424) (lf 7305793448880598712356) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 8781587036667273412678) (lf 4764852231)) (node (lf 16308953267) (lf 12080234548) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 138001058430984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 828743704692031500) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 663561) (lf 3506539) (lf 663561) (lf 663561)) (node (lf 1116998273120780468) (lf 7527046293573482151976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441748119) (lf 1130522263792844822) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 134149814779916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95119098552453) (lf 16107044899) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 2056395) (lf 1130538760896692312) (lf 2056395) (lf 2056395)) (node (lf 69827109511223) (lf 108861583835156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 9150593966940080570422) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 90169080578056) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 12349390886) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 73733) (lf 3162439) (lf 118761215164496) (lf 73733)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 7584096337) (lf 666609712476880908) (lf 7584096337) (lf 7584096337)) (node (lf 68726792478765) (lf 82472767504396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12080816274) (lf 3219847) (lf 12080816274) (lf 12080816274)) (node (lf 1564851) (lf 8264952085320225423400) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7584194641) (lf 936849887092932622) (lf 7584194641) (lf 7584194641))) (node (node (lf 88859811120685952352403462) (lf 810740302842593320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 8523620447) (lf 16846323828) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 8560036930209727168534) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 130303739076749) (lf 1117024657037197347) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1107986672530669576) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678910) (lf 891820490707484740) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335443) (lf 3522833) (lf 15570763880) (lf 1335443)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871693) (lf 9150548943038434689100) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 9002947931467330224136) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820592747806859) (lf 3391829) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852417093) (lf 1130511268139532302) (lf 7852417093) (lf 7852417093)) (node (lf 139104396091565) (lf 1062950676525318156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 153937533648916) (lf 13087637548) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509769) (lf 1130538759554515012) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 129751902421006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7046766631) (lf 810742501865848876) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 9371954891426951331886) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961617) (lf 9002650693891923230728) (lf 123709890961617) (lf 123709890961617)) (node (lf 136905775554793) (lf 114359276273686) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 114362363281476) (lf 10000375941)) (node (lf 532521) (lf 112161863598126) (lf 532521) (lf 532521)) (node (lf 44535523139655) (lf 9372081032898448162936) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 6051171644292049518604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3473761) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130522263658627092) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826572574767) (lf 8707800028486463782924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 352291) (lf 13690830915) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 9298239969427482083368) (lf 17114325167) (lf 17114325167)) (node (lf 778267) (lf 1130531063778312272) (lf 778267) (lf 778267)) (node (lf 139104664461493) (lf 972878684514615316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1044936279962468516) (lf 1080959579020197934) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485877768) (lf 9150449851752004452406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 6124994647185017716744) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8560262136579375169606) (lf 9597689991)) (node (lf 64324987297813) (lf 136351522422836) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1130512367248523272) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449976939) (lf 7969660049559096819724) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 8855211866882985787432) (lf 499763) (lf 499763)) (node (lf 119311441649815) (lf 1130537656955863062) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788374702) (lf 828744804337893390) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99517413499013) (lf 16644333688) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167980613) (lf 9150449846254446313516) (lf 5167980613) (lf 5167980613)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 114359142055956) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3020251173) (lf 1144024267454660680) (lf 3020251173) (lf 3020251173)) (node (lf 119310502109321) (lf 9372080996614564446262) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 7674593206973476683784) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703804) (lf 107763280150566) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 110512261111943) (lf 3375433) (lf 127557308317776) (lf 110512261111943)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 1130493675819008012) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722466349) (lf 7969732107153134878732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691175955) (lf 3441021) (lf 3691175955) (lf 3691175955)) (node (lf 2056371) (lf 7527091329569755938856) (lf 2056371) (lf 2056371)) (node (lf 8120901719) (lf 138003206307928) (lf 8120901719) (lf 8120901719)) (node (lf 132507192107217) (lf 12349194254) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100616656707719) (lf 864783498371137576) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 819750794927980590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321431) (lf 5534653800828964536328) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 936849887629803542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1062944631225090188) (lf 1144052856904466556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 8265105225299742343240) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 7969876220142187741192) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 13154844740) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p34656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd54021921ea44b09dc1368302a447197c34451cf8c220d5c1e891cea4430d3c14891d723fe47c68f8887aa43f10bc1b8442d885a10742ac43c78bca0f1a271c4e30ab148762708112a437081c06252198eca172a90bc05323f523b643188ec919323dc46485ac91eb050c0c848e991ea23a290ac5e50cb1484e04980c4a423198c35743c7878e194a907c2a90321483633186dca4171bf430686dca41312ec903c28f0225481637e9116a3fb0d548fe51e3a3c61aaa901c1d70605480609e8609052205d28fec04723f947fe09e860b02e944f6309913c902b205404851fd87ba0dca8fdc34f0c0e12f41bf50a9800e005c85451f9827a02fc0b951f7800e47d600980f4a3e721cc43c51f1916e20ea8f5c87b23d6189a8f7c54f0865136e2e086e289af136c26b8558a3db479c31651eb916e23528f4c37d23cf45d446751e5841a05ca8f1c5c10e8145f63c386d50b9513d61ab83c922f913ce279854d09e9444e0389112a3c31c4c2f785caa3bf17bc8bf51dd86aa42a28edc03f2341476614891cca3af181c264837e857b018404442bb85760bdc15e51d58bc61eac32c51d38bc61eb432c51cd827a47328e8c7f90dc5473e26f838ea39b17fc02c8174a3971c4c3d1878a87130d5c1c451c983760fa4045428d80d60e32144c28d05e20a2287bc07121ed1d2e26e83888e8b037407946b58e9616cc3a246b18d6a16c435851c78bfa18b28e2c5f302d9470e15982ab037d470604980aca37f17bc3a142a5854a0a8418151bd814e3afa8ddc337056946e60538a9ca36f17f42ff8fe082a304ec01681e902a146d633186b28f1b1c4c3a347898f1216ec3c641938c3a064a8d9c331221146c606281d10126080a8d7c3550ad20dd28d6c67b210546ae2c384eca3530a5c8d3c90b10af23cc42b51a583fa08140e880aea3471e1c3c282b309dd468604980ae91cf23dc473519f828a0744011519d840e1b728cdc0150b954666305837d869e0df28cbc34f00ba0dfa8cac05100ba384a8c9c24f060546460a186190b95463e07284d7093546360d7861900c6063a8c5c62b231305cc482c6e1119d211647a8844913345d444c489d920a241c44e4c5f87720e7c62f5187839e087a8c2c46717f9460e258918191fe228647988a0a2ff0d541ef917d807a0dca8bdc5cb0f961c642ac48fb8c1a1952404c8fb101222ec2c848f191fe1e64405c80b11e10d961a68364a2f300b401a8e58a2ef20bc8bac8f510ed45ce09d8150a2e30184042516b8f9645aa8b7c34d0ba60eac1b2516d8dba073c181516b8e2a15628b4c5d3075e18b28b3c0dd01e945961fb855f082102de2c483410ff502ce0598009016d458e3e485850f021fe28b0c64b08fa1c3a8afc3350f921d943fc515d8f861d543f5515b86221a143eb51599182230c43547e38f920cd42c087f90c2a0c642b587e30cc603ea8abc58122ab1f2419a87faa2a715b43f1515188ca453e35e908481f71f1c3f087e30e2617a42e540f781ee002c07d408d828200ec2f8827d036a05aa045c08d000e022a8a6c04706dd200e24b8021002613c4277861b0719200600288031001452e3348402872301bc1c851498f921d943fc854d0e3d451e2c987f1228b428c45c5143917a20a6479882887230d5c275861b0721450619f87fca27f17941b6513d82860a9c0d88190a2771bbc2fc862ea27317540a851378c26064289ac257060544ce12782b6a2630c7418f816ca25f23d4467512d9542029c51847fd8f921ff21c5c357071544ae2f5842b06e9237e47a88dea25320c446851278be601241b84875916e21d2418c8f710610e2e26f83cb071544961e691238c224472890c0a7145d447e1ab838aa23b0d5c1c6511b8c2e187c110511386ae444a88cc1570045429e2f686ae8fa71f043e94897a14e225a88bc6630db144563e481930c3218743fe51138c3e0e32888c61d0321443e0a181929123224448388b8a21b1c6c3c5510b8b821d0a884c1cf0449441e1ab8390a20b43cc2c9510386ae187c1c851018286187c0c950ff8ad211ec21a48eb920e224246dc8eb11b543f6389874090a315a421a480f901e214287dc56b063a43e63e387e290e723dc43950f78c3e064287ac8b9114b241c452480d901a225a879d0a5117522a646188a8914f202c45350f190ea22dc41a50ef862e433a3fbc7c90fed43b643988f711a143ae395830f0fa943a633186aca1cf212c47988fea1cb073c11050e38c1e194a870c1cf0d4e05640fe465d8b5e1e1a32dc65b0b5e197286fc5bb0b821b6286ec5af0b621b6286dc6150f0d238e40688e2a1b3428c47c50d78f8615f435e87eaa1ab0afc869c2fd045143460a281470605433e0e78200a19b0ffc2ac50cb85e60882864c7c7063e1aa43f248119022214c14b50c7864642aa856d0ad068943160aa831b03f5430e433884991fa2122860c35906b6156285fc24904c942f620c8558a17713fc24784b4a173123c26750b78156057c10150b584d642ba859c24f215d42c61858a94a15f073c18d8302a15b429443350ab84920a5a854c5ef06e5231e41786e191ea20da36fc6df0b721b82436c80f10d91ffe3ff88c70b59429e472890ca14b23f447d50a3920e2412850c31b03f9427e2d688cf11ea231a84ec905120e219284dc4650aea164a2cbc3fd086516562cb85310b29) (ReplayFast.packedGroup 6 0x212904c0352412054a947c5ff251d21562ff81a102e510f642a8296886f10dc2a4843ca40f1b8490d91ff0032481a965c60b00ba0834220913aa437182c02e86e1243605ca964c6a10e1113a62e984e922b94b1e10d92c58c32443a89cc21b22713ee67dc915ca5870ce415c52c189321c6c074516f8bfa2344467887322ea45bc230837ca48f016c92352bf8e66172a95dd2bb1dd54af624792b6a57703447e2409583e2199c04a52b9865e0d2a95bc591103222ea95ac24f05054ace0eb85caa56317a43de52af81d2008a956c8d10c4d47ae8f5837ca55716e43554095812a076a8abc61522ad4aa686e88faa54f18342f086fd0ca94a960328082a54710248b752a18bc6183c3cf8654a53f160c2d3529d86760c0a94dd0df0f1d4a662b587dca52f173c37991eaa52b17ac35552938b9e1bcc31352918c2e441a90fc5d3243d4a3e2e986f90c56233c37091d6a51b10c42ac515d805e4572945c10506fd4a261058172a50f0bbc15f5285807a17941b84fbd8bfe182c7de52838c1e1e9c32c5281807a01940424fb18366018c04346319f62067c7d4462fa3e60dfa2d4c6310b5218ba93fc8cf0c4d49f6032911ea4f70194875527584b203a2936c5890269493e1ff809ea1ab0cdc86a524985fa0afa911c0051075488620583649f7343b48d14fb79f723ef41d58fb6a3c317f41be51d780aa082c2ff8172a347174c315518b8c2e0e3a8bec7930c5145968f891fea2bb102c8b7515b8f7a1c4c3dd4fb9873e0e547dc513ba27646628abd0df0f0944ee43e883d02e544e630c818ea22b187c1c750eb8c220e3a483d0c1249d23f630a917c91e718748d148e5807e49b2470c5ff2315235e2ff913a919b050c88a48cb86aa49d2461c3a3249123063759222916f0d548f048b580ba4882459c34f23ad22c609d9138915f1f048ad47e38fc6455a456c57b22b9223622e91648fb31f043ec414f8276053a0a6c13b0299054e09d815282ef04f40bb437f869e0dfa0b9c13d02e505c609e81708fdb1f0c3f647f38f861fca3f7c7c30fdd1fae3e187ea90df1f0487547d58f821f521c0c34f07011f5e3e087d68fe31f0c3f8481790de205a416c86f1059207e437881e9043230c410480591862012445c8c31181218e461888c9057230c41541cd90c60732403c863100d001645b800490f722dc43d488791ca222a441c8e511052076472881c909723cc425481991fa2062409c8fd1025205647e881490c323f44434823920e208a06dc90701b50246483809090a7241c429431391c20c4a330c8d70cc116b646685ac90bf232c2d64543916a150a41fc8b10a85208e4568542904322cc2a14819915e150a189c86106250bb642f82ec839b20fc0e640db9042036a409c82301b502464098090902f20640484805902e0242002c8050009201e4038004a4f3185c1c4523780ae48da93bc061245547fe02e91fea42f0e9490b428d86ae0a328e2c141238905462ec8150a31f0d6c8c7519980ba46628bcc03122f1452e1ac914aa2a71f1c8a9514d86aa45321c5c06f071544c60a09130a2570d54895513f86aa44fa38fc7cb0e3d076e0a281da8feb1f243fa47f98f921fe23fdc7c90ff5063e0a1818e831b050c0c6440386b2100a0b6c14102d905ae0a0816a82cf05040b34169828205a20c5c14303150dbe1aa836e86eb0d541ba466f8f9a19ba3f0c7c70fc11f7e3e387de8fbb1f1c3ee438f86ae0e3a12dc14704b5126e1ad849a82cb05040b247e58f8e1f921b8c35506e10db61aa836c856701b415951478c36451a89ec06d2279458e19d9162816f1f2405b510180e24402893c355224d43262b690c8a4eb108c1b851ed85fa0be415b437b8bfa0d3c8f6837aa4e706bc87b51118e261e3a102c2ab239505d62ff813d222205d20ffc1ff05e60812938c065223949be0fc8302a4db03cc00c80aca317067c8c5526b80ca49a630b911ca43f17ec88891d8a31b198c355512f807a0faa41bc5fd106e44bc8e350b38bd6487a10cc0610105085619b90b2832306bc0318143231a186410a82190321482612e80f890ef018c0d7920e907b218c41e4837827a0d3c41b887702ea48241bf5267807245c20c8c19123130a7c181513b833e04f489d820d2311499602f8084a4c7020c930c0090189462e09e820d0dde462a92fc9050c55497601e83df0579496e089800b0105496630a86630b954446482862c8567050c1599110a4af479c315525582860aa430e818ca4a70264062520f8286483a3a5c61b0e95494645d889f91fa227a923c34f248d493e8b5855901ca126a926c7af0a55492e09e8174832701b40a182b3032549262e88797238d43de0a190f6a48f12fc1bf51e5827a479287bc2a721ed49160359106a487174c2fc86ef0c55483e30e920ea20701c488144e9a1da471a271c4e909c5490641e85ad10c623328e7c06f239d451e1ab806f09d60e3a47bc577228d236647b88d8a447079c2eb840d244548fe01c8088a3fb17948fe523d807a021242ec90710ba0bb21e3c611078d48ee3898784a473065404552378c06112c1be5235807202121c6c3570c220f541c65233828643da476c76311da20f289bc143226d48c60dd808a86e70d541b9522f8072020a916c5b10db948ae01b8082908b211441b522985e6087a913c037010948561f09214a43f)) (q (ReplayFast.packedGroup 6 0x1b3c90c526d868249b2a3cc04103ee05b2215c41b08561562a3bc5e9285951d62fe85d328ea14548e35475919e45d414dc501285d0a6614d82e305311b2632f86c8a5a7037c99c485580a22152904c83124113bbe1f092d29b37366c0d4819d1ddd366e6c7819f1b3551ce6c781971b192ffe28e851b0a162ffaa38c4dd0f1151be331946d8c2e1b628f1c5e923c551ae2fd87930c59097e12f8152a8d3148c3dd525780ba495aa33c87328ad5196003911ca8c742a488e525fa4be05caa30c7970c5944ee02e913aa33b182c02e86e1233a05caa2fc0350bbe45caa2ec6a1015d466e00b919aa277182c89d545b8d5602ac356528b8dc245d494591fea8b31014a2bc5d306c951561e19450a20b44143eb5453a1e61f5aa28c421224d5136020944ca89f1e0415f544d8bda07dc0b452158c1e4852a25c6150db95126381930aa88f00e407a544581fe2002a1bc5ef286d510e4639172a88300dc057543f8b9e0684315530780e24c1a3b6c76d09d943c601a85df21e24bf2a1ec5b70045508e2f5803d07b6508a878d0f106c950ee1e984f0a7f303c49fc520b8cc6482aa1cc7330fc150de1eb836ca217442c3565435918e05ca140c045050148462f59210a8671704359543180ba2382998c1a5266148462109210a85f014c1bf542d8cc64642a15c35506ae0fc2a14c5fb0f2a18b2a13c15f03f550962f583d7284710841b854218b721acaa0fc3dd0f621962a0ec7010909237646e887506c9506e0f1891e82cf09f40b354198d1a1a642e5541786b60d5c27754158b0e1dd408884f0a827215c43454118f9a19a42ac540f8212043c011540d8a5e13ca140c28127e5502e1aa8359086550262af93bca80f1a5c34585caa13f1cdc39f85ca8d0715dc9b291450b2119e63418679213d50162dd85af0e8d500e34e843aa6cb0cac9b25401903e23129ffc5530a9e13c29fed0351c320e6c82952118dfe48429fdc17904454fe62b2872f0fb246049fa509fa13e18aa9fbc66508054fd6247850109694fce2f8816ca7e31db4113c5850ff1088e11382f9044522be2af9387115d4fbe0bc82baa7db1b4c9f5449d893a208a9f5c33f0ff54fa64298846a7cf15ac87c53e58c3a06329f1c56110dd4f8624b80e8a7bf0c6487c53dd8a8e13c29edc06903154ee69dc88fea7b316148aa53d78bda05a29eac5670fad4f4e0bd818505b14f4607093cf8e32126a9e6c1df04c14d2e38d934aa6db1e649b687eea79717b40b353c98ede1fe29e3c17904414f162ae850d0b194d962bb9364a787143425a53c18ace22ba9dfc64d038d4ef61fb8412a7771cec3f053b9914212d29dbc0fd099d4ed634d868f0b954ece19393958af64e529d8c3270fdd4e5e2be9396a75f0c3c39787d4a75b4d74267489d891e13fc3aa84b5113a1fba9cec31f27394eae0aa8282a7531afc3f853a7849e0a1a9d2c54f08714d7e2b2879926be1f529d1c31f274315ac3f051a7852e469c3f7539f82de0a52873c30f21ce1f529cec56b27114e6e30c818ca733428c3f853978d7a1fc29cac7550fdd4e4e0fd93918bda05aa9c7c15505094e361fb8452a71701a401153898d3e43e29c3c903111616329c2c27f0d694a6e30a929aa70718543c253818c360e229bfc57d07ee4dea9bec6c70fe1439e8738264a6f71fc444b8452a6f30bf40fe537785f207f29bac5650e521f529b9c57d26cd4dc63428ac6a6df449c756536d9016242a410c821121d4dae3b087eea6d3041414b536786564d963ab87eea6c7092442e5361a1ba183432b535f901623fa9aec8a9121d4d6e30d9270a6b3218c48153578be2059a9aac4030ab14d4e0fd81d30d55059602281649b8b05e410f4dbf80de447a027c04f1b8a017402d8dbe9b8b013c6ee80591b89013e027805100a63dd297ec5df25f94d462f3934f807605a293dc3d524f54d363058172a697037c12d53498f2216a2963c069258d4d1e1a087f8a68b16043fc534380d649a29a0c7010cad4cfe229880d107d4cf62f983d7119544e60349138a3e709740a95199a3e6466226cc5f309b14c6e022931aa413177c904533b86064ce638b825aa66f01b415388f4a66b01142f8828102d54cce1e28372a663175497e532f8be601241ba532d8cd6076a995c5c10b621d1a974c5d50bf21bbc97492fca653037413d80f8a1ef06ac87b44d980920dca26ac4d909aa1562993c4150ab142f621390bca64b0f0c46552578bf21bb42209256a647169429353218bca0f64465531f808e4772465c04311954c762098887107d47962ee92fc8c0b18148f2531b836e179c98cc27b02d54c5e0379122a62b177c1b253098c224c22910c5df24414c4e1fe866ea623093c15c530f80ce486a986c5a509114c2e3d883e30cb54c261e6828ca60f187c0c75261a4c20212982c6f9073e18aa981c055118e4a22980c4bb0b4a14b292bd25706f94bfe1b290ed0c554bf601681e322e54bee0318084a5f317c40b552f7806a0e640a99129238d4bd62a284f0a5e716bc88e52f180760222977c5af02d14bb618d90cea5d7179c0b452e99062234431552e780ba182c8f252e580c20f8404252e380760862970c03b01094b7e01d81fea5bb17cc0b552db85f2080296cc3e501154b5e2f98168871b01941c652d580760592969c06522454b464188152a59f00ec04152cd879e) (ReplayFast.packedGroup 6 0x56b4116823115b956b65768237169556ae2c490c0aaab48ac01b9554ab5318d438455a788c24dfaad2c57d26f5568e02f8063043d09c617e827103f954ce3e39347016e162430a9532ab430b34aab5377a6ee0d2aac0c7c7298509ae18d826b2b01567e1ba932f008607eaacec5bd0b861b62ab3c31b02be559aacdc335069547d601c91f4ab33161c0878134ab270c6c39f86a50fbd55ee34f8706aab715943e95559835206747ea418982720ccc0c45427892a1d9c39a9504a7d716149f54189831204e285ac3e701150626abd90b52ab60b3416081cf2ab206243099427142601e46398e2d215e06941358dd6aab3073c99b94ed11ea53d409a80172b2655642a895978cc6530a5e9cbd70eaa2f4aaacd559232156561cc8e08ab27001c008831b02c207f40fd86a7015d42d618d90b52b170b341a550b5aaf6073c10f80c32ab6509c50980792b1631cc85a559180f2563e6f3819f1c59509e18d9426ab1b093c15a557baaf604e2a64c0612991561608a8cceaaf755ec1669584ab17379c0cb8dd6ab13045c6de55878e020fb2ac2ca1304622912ac1c0d3192d56060f78302aaff034c0668e4eaafb0334658545da8ba07eaabdd55b027155e68c087d2aaef18dc2e5557585fa07eaab9c0792a8b55146f355718c3a01a40c7556f8c1e1e1aab6c32d272955ae2aa8302a4c7017c931556980c2044aab3c03703f5509ea138082aacb0cc41a5537982c24de2ab1c06100be04d292dc06124b555860058112aabf089410f86192abb018c47a5427a456509aaadc31b069555663e594fcaaaf0ccc1a55555802202baaa9c3930c594b1603192c4aaa30d0c09c554f867a42baa3ac69b28e9553619e86d32a6253d285cc5012171552e07e8134aa931dd408882b8aa8f01ec28981228ebf1d743af927f8ffe49fa9f2d3e52202062c03684f2aa8b375c0cd8e2caa8701e46fc5537849e547410a87cb2a6d55061918344919b16241a088ccaa7f0bf4145553d86161f52a9dc7810ff954e634f9478841f083c3f65537849e085419b87cd294d54d60aa81fea8f702dc365947a983711c460d53b78e9a4edaa99d0c101f554c619f86d70442543630e94be919b2334a8694beaa5f1a748a9552d8d4207f29bec57d26f950d602c9434aa5719443de4911a9662442a94d11309e5549e2a38553087554963268706aa47051ca7f53a58a8a4e92a90c6a12341547e3e681d30605547618d81610e7a0a12a8dc05f010d0ba63a69346841f0ba4107829484a3094485755078186541a9afc7290a2a4d7a9acd3c126b252e2a8cd2770269545e03480c4a59311f496451b1a34a001c8d8551580da063aa89c56f0ab15446062926ca973159c34294b8aa1f198c0fe48cd83262334034926ca45b16bc916550da58e23340368134aa17041408f52b385fa0bcc959550985fa0bcc14255078182008aa82c2530e3d540e1428287008a05a2a80c567153953fe1288022a9fb0c6c85790d104a6172aa7dc6410e1d52ee3bf94baa9f3532c003803d220e0fcaa7bc23f04722b72a7ac22129da0892a79c04307e94ace86892b3060553c602092eaa9df01a490754ed80d223d2a75c2db29d305540e054e78c961c32a72c2530605538e1aa835707d553862d985af0f155296a52828aa9bf0c0c86881d30b95537604183eea9570c8c1a294ab10cd536e1f983eb007a0862a6bd1b129ae01ac1f954d9843249b2a6bc05f236153560218374a9a7006408954d1918e054aa67c7190b9553362148486a9970fd41f58065220d532602f926ca98f073c18d90b503f5531604c81daa9870c6c0fe94c184d60c0aa5fc5890fe952f636b85caa9771de42e554b9814e52de23093bca96b074c98954b390da0d128a0c589228152c63b79346a95f0ce418154ab861652aaa56c31b02aa521414554aba14a4dd29eac67b27a952a61b385f4a94f172ca4f8187056d529617e8202a9471c9446454a180f20482a4fc7690ee6172a961c24f2585521e0aa81c6a8eb0c6c0b0946b839e07f2a1fc6cd0da2172a8b7c39522dd23de3e188f6a1970cc4865541f873251d292bc39f24ad50262ff943ea78715749e152f78bbe4bda274c39f09d14c162fe93049f730eac7dc528f87564a3a9d4c32d2751500e2e8946a84bf177412f53f9861e4fe29c7c45d28114ba62b69402a5131794a0f522186364e3a40bc1a525d100b601692208f8b015494440db824a036a330c7c50cc1204e0928812900b049c4024091824e024240ac127102d07360938814827f04fc0e6536b86564daaa3cc31d290d4c5601a9314a69b01749a641678be2059a9d7c565275d4cce0239332a3af067c8eb474b86ae1d2a459c05b11654b4e2f6947884e709cc96952d780924b5a9f3c31927cd4d460dc9350a50b0f84942511580e244528e2c0492389496619a915524b21fe2a4ec17f00be0702a4dc17923754dae2bd936aa933160419d87f8a92f15a423f85a68cf319fc33c54958aee1642a49d4910b961f2c12990aea92305f436890e4a91f1b4c05b548d99121562865d0cb0695522e2c89489a28a1fba6e2c3371b894d1e2c49346a90f1cec3ef548585fa0bc40aa81fca7170884112809327154de618d93790509520e18593749dc712f477154818d52454aa3fc33f0da61fdaa3ec4c3103148663b59218a8f70d042c480b70ff2))) (q (q (ReplayFast.packedGroup 6 0x284c0e78335062e1f24b1a90d106064e7c0e79531016e4d1c36a871b0b96096c87081590032002c05781faac935924107884d14264d1c18b9481066a0624b219637119a2914b3f869f2cf21f7c0e887130e8e0564b3e567f846a2af2b3ec64303fe51040e055338d2654cab24ca132c92062452d8a6f158259ee1249662a6c70ca49b156798b12455436593470d9e0c5c19a87c921a20c0cb3c939f0d3659eaa85c50b2a1559ee2c493470e364962b3cd0d1060607f49cf871b02b2172ab3bc0ab03f559d619a9642ace71c7424b825a841f083c56156718d3e583c3ef420f841e284ab37c257056d098e1248262acdb05e419b90e4ac0b0c9cb02566b89321c7a8d4c32b2bf61d8408291a8a2231eec88887bcacd3598406a80d71b11599e78b9665819a3882b30cec501a63882b2ec2d7037d083e1078138ac9b38847af81151f3d57be3e5825906054e7e2e3802104b54dee00c800b015d4dce00c80ae841f213418b820f0662073c0c48a5b2cba2afcb1a8a6f2bde0cac124937315821f1c1819661157a593454e8471155215f4b0b86bd07ee242c9bd885701724e7a9b9c32b061e4dcab31c72f0aca03c48735661862e0cc4b21869f28d61f7c0ac965f8e2e1d1ab2ec3172c89596e1839646abf715ecafd56598c9e1c1ab2bc30f27a959560a08143037d594e10081d30dc5083e1078138aca30ccc16c834a97070b241a5420f9426213418b8333041e590cb248b83148a2b0caf78aa9017e1b1c2be87f3121a2034b2794811539593e1fb846108a5593618b9480ac97055c05581feac932134b1ac3172c6d083e0c4820f14b514c60829634841f21341998317069658dc1698b83158229145618a6f157e57bc3e0830f0e560924b0d87ef0a6214fc3ea820f11f1591e19383448fbb1a743ee563390ca428c9ca484d909a28b2911c34f24454ba61aa83592c164ba2351c56d0d4558c62438ec4ac5b11f4ae0c64f0e1d4fe60df9631038921364268138a73f4e7c10f51b98d7a1faa426d5c106624fe418c81891426296cb229637061a2afc53782492c5a523ca978ac32bde46e40598a9d155215f423083f72c8e19c442696138e5a58ca426c32b0f86211c42690a310a6221c3f9829508261adc0b785392c260882b23d5ef14b60c643ef940501ee03c473487130f0d5916198964385a60d2ab20c3190fc11a8e351963f8e721f72a9dc33b2a754afe2b691530fc21a4435192beac7b18442e5563b800e0312adbc3392b6d56ce18c834a973f1cb41324b83ab662e0c1958b9eac730c64b1bc333058e0d2a911c05d24464d32adfd5bf1b8958be35b86710e0d56fe17e949aa7f34fe409c532d842e4cb29fcd3f915814f3642593cca7f34fe4509962f2b7e5702b18c03b27e556fe1999630a3db05e48f695bf27dd58c61a582f105e6588ea4d95bf825237129fcca13145a56fc9fc8a2c852705bc14953f9a7f2588ab0ec07501b14fe6b0e83332c62523c9f88ab3157a19f49fc5631ac3a58bc5379631158558d6195876123524daab18d62d04920c44326872f2c621d343b087bb156613e42918a8f01e201ec1328123109f20ac4275631955215f412483112c62211cb19c0f104c958c6195885321460a543f9816f0d6e432ab17d62f2b81442e2f4910aac5f0b4c1638a2d2c3b5874a47962d847a2af2b0ec18914b60c44af78ac314de587455f42ad855a087ab15c1cf219e58a60fe9627808258962f3816aac47062452d56218bce07fab0fc61329d9587619593738e56586c9b98aa8ac370924484890b1092215c4058265052e045c3cc56198e56408ab0bc32b272d585602492dcac27072442e56118016004c041560f840207f45ecc04125f12f4eb078bd317b1583eb078c3b0eb230dab07c7570ec230d2b06c327272d52f636a94bcaac35834ab080b08313062409c55dda2ce5772142c287008a0a12b06c011000e02c2812c7892049582e00e800f0159582628985151815581e29984ce96b70e0c1f94b1196222d6aad6c5c10b721e2a0c4d5ad059a062411b8a12962308dc588560592221fc2b01c14502860882aeec2832bba05a2b00c5ed0d5957fe0be8222abfb1adc3f555fb8ec21fca901c7cd240557e610991baabef04340838022abeb57b4036821eab5b56b409c55f3866256ea9fdc12927f556b618a95652b590a760b7829c8313062451655f18c921222a72c7cb29c957be55f8a6f0eae2b0aaf6c225043e186447a55c5863a4eea909d5c5242546e68dc8a2ca65b026499655eba45600dc00880acabd315b48a986912a65552e05c954a84970494125885cab7b532404255adab7a062409c82cd2b59579e389865d0e814da63ac9368a6bb4d7426555e5892e1562af1c72101d64fd2aa4c3392a9157862bd876126d6140424781052759577e47c87d6a7930cec9e455dd850617c414355db825a241aa57c24f295d540e14285ed2a0557661889374abaf06fc0e38063221d57564318412aba701e4091420f8652428c429820f10b9574602f8082ab9f010c8e055cd8b0e04d2ae5c57911d62294ae4c4530a82133aae3c64b0f7956f6ade8138ab8b001c8e055c3862a566aae0ca2d2b7f08b4522531588124c52adec3332b770c541a555b990520472adbc587022204d2adac61b0f0d56ce194832d17b156c630e8786ab5f17a42f18704ab5b) (ReplayFast.packedGroup 6 0x44e4a0f936f038d2c2e76980cd074e289411c975f035604dc585575f847207941168e3f258e086c89c82c717115d761d285a51d8d5d6e0d48ed0aeb30b3cab2446d88da19ec88257578c1a18640e057558bfe18b292fc5ff24bd0ab617e82acae870c9c2b09742ae9f1afc47b551b8d421c2a9ddc3110cfa4412972c31d0ad64eea857c3350ff13f5e0d6922a97b309f45ec4fb5863642bca8f86dc908b21147da8e149f633ec482e90310752418a7dad0310762418a422c8451c560e6c8214845872e0e94703424580ba0834302884504893ec67d89043072a41da7d8c377073a5d52777c7a70f4a4074ba78fb107263ed49728fd71bf23bbc804839d202a4c84751951b01923bfa7ebc3931fad4b9680e8007007a37e41db83a5202a44948044fb59f620e4cba787a70f4a40747da8047007a3d146fc83a52012451c08a8f889f6b0e4c7da8df91faf0e9480491472ead3ed60ca83931dde06e40d990091f6a3f5c1ce860b202a508c99090211d46054441786e10f8a499477f4fb18f4e5d3cbac8df91dde40243d2901d07c200f47d88fd700ba182c9728f89248e21f441e808b010a065402f817304163bfa972d74f0f4e5d646fc803d25c95d66ba787a701a63a8c99080d720295d5e08c8f88a32f046c7a248dd8c16465a460c40d005e2374460574f8f3e1e9cba75755a07e0e5c82e575380c648faba8c79f0f4e1794ba7c7a52e9e4072488c91127615d3e7ff84a7204515362a685a6ae9b11cc2378bfaa91315dca445377862e4ddaba5c08b1c555d26289807b1c5547be2b491ef0b4d5d1e18c87de9d7f3b242d28ebea94b0c6c0aa94a4ae8b0924298574386165254a59d4b311894f16478953c85c3143439485670f82123c2b993c5117222ec44f90a509621f543e982e1080e208aba0c51b0b295cfe18c952eae7b0d0cb6a573b8c220e228acd1592c8d5ce618383448a0715cc2818590a7734ebc39793b8ae6f0cb4a4551ed858e47b2947c19f251d5ab618f96acaa031584a80537d865a4df212fc03104bd59ae12c966aae6b009c7e2483780ba20da903c067240d4e2eb01938a913b15ec44e51058ac244129bcc5e326f14e662bb93990b215c9e26f9726ae6737fc1d58e22ae630c443ea572f8ac225a2a1ed42b287a0fd2b87c5e52e1d5cb64b4872912c55cae2f78374ae53033406480d11b0935ee06b80d51af55c9e037838eae4b004400380acae47187c2e5571dae3a36640698e4aa9ab10bca6a5721856613b20ecc1d90cdd5b766f483991bd55b4eb6e836e9e275b4c789570bae1237fcb858e22ae3f16bc1c7571d819203346c35489a912164a9ccd39911715c6e07080f4ae1b0504b865719864e23da04cc09906055c5e03d8120ae2b0ecc819571398ae06a46805711930208cc4ba4517968a145c58f570f80860dcab84d70920820e6c82f570d828a07f2b85c3991c155c261d383b320515c1e2f686b2ae0b468c8769456ae075c0c511823314395c0e11c822d14755c060f281e31d7d5bfe893836d229a17bc14456fd9bde06a480b4c899912034c63256fb8ba650c2b7cc5e506e52fae3ab876117d55bde87987d4adbb0124b6e56f58eae29b2b79cd8101aa37b2138c31b04e125fe4b8823912fd522e2bb948aade32cb4594868315fd5566aac96f1033e3762b78d5591be150ce2d99432addf1a5c34e8374adcf0504b73499b847208cc4cd56ed8b6e1714359534f8bda4d3aa10c5af28415bae2b0855f15455ba628d85050a32300aa6fc31b29bd50f6a1e8374adcf050c0de56e5a0a241c41d38e16adc717ac1b654d58bd65352b70c33b0ef259ba5b1c40d16c50c26184830b1465530603292f084eb09d4a60529d8f92093c94e4fa9a03e3ea40cd81a71bb13ea66e681a11f515b7e28d851916355b7618d8043008e5292b6dc2fd05e60a2ab6cc8171f895b5e2f385e3234a07fc0fe803f2a7d5b562c58138ada3019c034958c95a32b44b6854ffa1a253fc18156d3819a034470b56d1ada208c41168ad2ada32d1c11b8ae6ad9f16ec2d78740a15b520c18590acad9b067c9a656cb91161652568c239046608fc56856c98a361e6ab63c5730995534e00894d2ad8b171c2de878aad87171c2da8746ad6b5ad409a56c18e421f82b5fc303053e087a874c5e121d15af62f88742976f1ca43968bb6ad770b1c166825aad7317c43a456b78bda05b2b5ac2b106055ace1a094b127e2044ab58c6d52d4d5aa615582d685630ac4b5440cb81963bfab57c037234158ee004963aa99f4304a6785588f1b1e343fc56ad8d4a5aae39c87deabd31f2486895e8ad53038cb53c71b04b55a3e2be80bf2d1d2af62f4874881973a8c0659014841f2af4120820eabf70cacafd56a586322e0e1978b82ad470c1c13256a184aa5a22b4fc30b0fad5a563b39694ad3b04a4279569b892a1562b4cc767092a13b2b4bc7670ee24ed2b4ac771283145ee30d917aad2703c49fa569180ea0482b47c6c72c9d1f6618787d8ad1b16bc2f695d6ad1716ec26d56898596526ab43d0a527a95a1685293aead0745ac3a45481863e5202b40d54128260a62b3bc1572ced50e618f9438acff1adcb36567d863e0c0ab3cc15903fd55de3219576ac9307ec33195338bda1aaa9cfc09b080521361a087c921a254cc87c46d58032004c062420f8272083c42681892c92)) (q (ReplayFast.packedGroup 6 0x346a126c209238908ae6a18d292686328a104c04906020bd4bbb41cd8b9e17446b58d4528aa34d207fc7cb0f8e09f43d796bc81b71814bb440919a1631f40ca80512eea08ac30291d710aa081c65580db012235bc6568ebf1a6a04a4bb58cde81b701440ca97750456034c467860523ae21541038d1b193e320c04980db23b2334c0338ebf2436343a06dcd1b0f9a1f247488d1e812301440ca9775045632ac46a80d311a221cc4698e4710aa08248eb85ff24960ca409e87bf069a00a4a2b84af093e129c6218233045a0244464824d0e221c9439380db07f6200407f88130879036e402831305d902460ca8d0b2eea08ac655802901ae234443984a700a2391c24f84ad095e515c1a6872301a6239c42a82090c0a475c2ff924b027a16ac1fc8661100a19d442d8731049207348ec811f104a024406d8800839b5dd442a81951a1608242ff805124960ca401482490466035c1a680d311a218148eb813d0f8e0a5c07f976b1002073444984510fda0b4c5f447ed8f8e30c2391c0511956034c4688873119e391c42a8209032a18148eb85ff24960a3c194813d0f8e1f243c887930f2e2fdc1a6802928ae12bc39687290e4608cc3ff83f9100a243c3f68bb8900b20ac4029445023d19861fc95d50cc132ae72381950bfe18ac11a885497ef1f2c3e48d1f21b6346a5dccbf7059a2ee263ec7cb0f8e09f4b5c4c758be61f2c3e38c1184fa1d22115c051032a1814608822b01ae350a115cc112eea3a1c0ca8d0b0f961f1c30a80d319aa08aca04940316ee31f49698c8718ea324263ec7cb0f8e35046b58c758df24d24b5e4b778be61f343e3827d02aa35ac648842f0d6508aebba81951a1617fc028924b23ae30447438615195621541038cd523b2034c3e488cf22ea23743ac87610dbe31d41688155059a2ddc1158bf498eb342c0db8c7d0252338463a4c7d98fa3386969870e99ab035c6a34cab9d0e185c06b8d28991309f4b5e4c11832a0144302977523ae3a1c2ff94e9119e034c65586170c2a30446508d3723b204a466a4c119d0e0654bba85ff23ae014430294e9119e034c655861522ea492c42a82071a163ab418082f50f92237436f86ff19c232241eb933d192608043ac8761238a0b446084c89a3ae355c6448ca523b2024c9878cd699c317fc92392172eb63382655d1750be632ac647933d264a024c6a98d332436491c0338cdca9d3065402886051d0e17cc02483552eea342c0db8ead0f9a155c3e585510a961f1c0a094092ef618548bd8d691a6650942108d530d66230ca748d6f0f465af2bbdd40900a21814743977d0c2e5deabbece870c4251546b454098dea5022bbdce8710aa081c3e486210dbe1b9437f94091ad95de63e6830105f61f2430b9343043e1b8abbbd33d284a0802bbacd0b036e359abb9c7cb0f921e143c384bb051e4592bb8c7551af1270e4ed8757138545968b288dcac7b1f343e583572c79310e0928127188604f4002576f8f9a155c2a8854b1a3e343c1ab917aaedb1f24ace576b8bfe014494588ceaed334b468a8d530c2e3a1abb3c4dd0f1d5d962e786e70c515d8e35e8d72aec334ecbafcd25073631ca668ccd1023233fabaed75d16e22e841158beeaebb1bbc6b94ebf8f9a1f2475f575b825232ba9b7c52309d93afe30b86e29d6b04a410f4ead836a342a748c6150dc53a1e3e687cb02820d542f985ca9d071f343e48ce919f617fc92191a31a0a1b94a364e4d9ad2490c68c4e4b841a44ea723c5d30ba2347271ec4d908f64cba3e2c60b032e1f14463945e8b3f11fc38080b30b3e3b42585c1b50115167e2cf847f01662c2c6c44b55833e017492f4b0b88fe02cc37f84810dca49ac5858e3d00be48f45aa8e4b1d6e3a4475685fd033e174c7234e4b81662d542e78ebb1d2617f40cf8e478c56233c0cf805f243600240424b5580be48f45aa4e4583ca45ca71ecb0b090249ac23f80b30dfe391c71e4b5596aa0e641d18e4496ab3a941d78b549c8f49ac75d839907463904722c5a51d51390601e836e9c7b11fc05984810dca38f42ea8e471c8239147264e479d2239160f28a249c7b11fc24086e51c7a3a447268e831c82449c2e98eac9c7b1b942e78e3d1d12391c720c0551c8938f62e784810dca17f47438e411c7e067c01d862b119e45d42d291711c96491c71e4e878b9e1b9402b8e931c8b067c105925e96171204935847f01661bfc5858e451d0a02cc51281e51da5391672283a31d7539162d28ecc9713079473f4b558b4a3aca585c063007606b4043459f961611fc05987010dfe120422c86e50b3e2d545c485a5016639140d480531d7e3a342e7925f045a2892722c1a900a6507c512822d1c8a3a4474381e5224e39e2722d25f0b9e3b4a5c4c47f0e0202cc7684b55874e5d722cfc47f01661c042408b551712185c93483890022001c8a58e451916167c76383b106de3aaa2cfc59f09a939161d983bb1c8a167c1b78c8309a939161b78ea897133ad42d283bb1d652d56585847f01661c0437f84810dca03345aa8eb7268639325aac0cd16aa4d0c7274b559d123ad40cf80510b9e497c1168233026e2d52585c47f016612048898ebb090211fc37f870101665d6c76883a700ea11640668b0b26de289411c81e5045a2e242d2971d1c7e507c8938e449713120410d813717114dbe03a8e4d1d7e) (q (ReplayFast.packedGroup 6 0x237c459923710561ffc3888cdf195a019c489875b181e1b245a083e5040e31b40c781a119e9244e600942f07ca31b2415c6070c4e2344439800313ee2754a2b8525080a121a398c6070e9a0acc1bb834f02ee02442a885551a9e345427685d30e6217b42f88d511aaa1b9c32f87110f26189c46888cf119245d409e89f7116633b43dc933719ad1cc62e9817701221f342ab87cb0aa2152c3e387c90aaa05042e587311aa25134355948d080a00bc377836513fa27d4439875525591cc6373865f122627f44fa87550eb649fa159c73107c620ac2f382b317022dfc5dc8d151aaa12bc65f931b19fd2ee64158bb9094e046c67d931b19712ee641582b30e620f8c5c085e716fe3474683931b0952331a5c0c5e701221f343e581410c9618e42e5800f2c4a15441bb85550e9a13b45c084bd0992335c5dc8be9059e33fa5dcc19d19da44f467f4b8193ea09044c542b38e620f8c41585e701221f343e581411702192c31c85cb2336003cb1282f505f62ee43d3834b19a20acc5f4819d19d12fa64c8824313012ee65dc88f5058a34225dcc30105f633dc0ce89912eda08d4110897497031cc41f1882b02ee2e041bb87cb0aa21f242aa8d1f0c1e23cc5c38cea97031cc41f185550bce2dfc415837702ee02443e683010f960bd42a882fb0f9205046bc860f0f0e1e1447985cb0caa505c38082ab04420d2c5c084a719ea2e1e0ce9772970333b40ce971096ff1f2c3e3874096ef35bc99a8cc491cf330c99a8d6a91a734946ae84a71aed1cc641588d30122179c39881770f9a0c043e582fb028201e44c285cb0c26088441d8cf891b3067467c48d38122179c3988d7290770834574482b812242d463947318c1a4d020bbc73102ee0e4c26c976090271ec429748058122155c2a58435289a10ca3f6cc5f18c20e9c694473187261c9e048808a8d1304f4911415d8f221e4c67d815d1a3908a632f86e70d1105de0bb839309b234920bbc3570f9a0c042ab87cb0aa20bec2a587c905fe05041a686870ba60ecc393843d22f6172c2fb86170e620134037806b00ca0e1c62882bf0452313462a8c6f18d60a44108813d17022dfc5c381770d861d6c92047318d0e0ecc1c98c7301224bc2393c687075e0ecc1c986618be217b42d785d3069a0bec17f828d25e60134037807100ca314462a8c6518d231b462685ff2ef231ac32f82110e4e31bc06d82b50cc11c9e09e8711052216b441e81768e47024404446879ace19d60a085e72c7919863e587c90c365d9a256c129195910f63e687cb06ae5c8a1fdc8d929461a1a1fcc7cd0f8e580435581f7080a312c0179456812302440d58d0a87871f2c3e4861d0f0902460488cf8862701149944297862633b407f829719e9036e3e587c90f52036a189c7cb0f8e12a465a827b094e5ae467a4297895e32d4104c27b01ed07363e587c92b6905763e587c719110246756809118e5036e30d84dd0f0902466858c7d2eea024437088cf01b60e9c0ca815d2812034c2ff87cd0f8e391c31586e5039a500c64882091ad50736bba80910dc2233c0ca80db074e17fc31586e5238e1e440288d0b02ba2384a04883b01a621ec46e84bb0f92073412687890c2a0b0c72692d3191d09363e687c72132324c104c1f72c0107363e687c90db25dcc6b8415d9a165dd4048883b0dc2233c06d83a718ea21ec46e84bb032a034ca04815d118632445bb820882bb5dd40ca85570aa2152c2aa815d049a07346a892d3291909363c88e8706ee5dd468581b7032a1f24161815516ee1e242e887930c424c1484c92111a8d073612681cd260a17446488209a5a635aa0e6cd4125a6321a0aed7751a1606548e385a90ba21be46aa8b77049a351206dc0910dc2233cbba85ff1a1606543e587c701b6082414b85f318223a1c2f983550f9a155c2a8854b028205742e881cd1a6a35541dc86f922f616a43ca8d748413082414bcc7d1c8e17fc3e4829705da0ecc8d19243281214543728d531a5a51bc6a842ed9a3a1e5c68a42978bfe5d5431483bb07661bbcbb4420988b2082463a81cc841331d42ff820928aa514469a8d2d07265182104c4d907260f0ca048d3081b7024437088cf2eea17fc68581b7032a050407f80db06aa01242f98e87052e057412683d70412509416882cd05da1bd431483132ef2185469a87931a6d0c4e37a830105f608843838313041a291a176c7cd0602155c2a882fb0a9635ac698977922f608846b4870721321bbc106879317410a5e2e785d11a6a35ac06983c5216632420aec15d077208ae37c862a82bb1f342ab85510a9634a46a2917b0c2e351c6a187930dde18a206dcd0b01fe024437088cf107221ccbba81951c8e036c0ae83b9076634420aec5ff0c56057437c8d1082bb17fc31586e500a21f24014945708e234a447094091a8651bc6a040db9a1603fc04886e1119e20e443997750bfe1f343e380db07260f2c68780d3281200a4a2b8c851a6210142f681f70d65036e72381951a4a0ecc31687910b4a14ba048c0512eea342c0db819501220e4c1dc83bb07660e9c06d80ff05da056c0ae82d102aa0b341158d0f0c0a0a5a115c05107f2475c302822a87f30d540288855040e0504a12933d0c0a0c4cbbc80d319090c4e3e685570aa2152c6b78d330e0e45ecbae87931ae10bb68eb8605045609346878297aef2) (ReplayFast.packedGroup 6 0xbb42578c9086fb34942208091289a03fc40289870ba60ddc0bb8bf907de244c1b2887306f9261e06a8c8a922717b4048944d006600bc63d804519010df6220860302ee024443c837d009a4b3a44ec0ff100a3494382867388821f343e581410bce19cc2e589e30812102c4fa46738bce11043e687c70c2619cc355874f0de30c0417d82210de11d3e20486e9182d1bc667886f1041a2e6a339c6130bce05dc3e683010f960bec0a086e50c6a19cc204840b122633c4110820d172119ce60b8bf913c618d42e544e980be4b3a189cd2501fe20141a7817701221f343e587c70f920504189803309d2175c44e85e70d92102458a8b2b1312261c59683650b9621c42fb86390c1a183c31a8b29164e1ba43398d710e9e1ffa44ec4e9062600cc07f817713ee17c44fc889d095e351244ed2a321da22724fcc4af1ac527de27485d7062600cc07f8805069e05dc04887cd0f961f1c3e4814113ee27e469f8409165626244c38b2d06ca2c9c33985cb10e21ba42fb86e11ac21ffc8c8861519de35943ae91fe93f327dc27480ff100a024436484090de62c9a4fbc4e90ce203fc38744e981fe353418980ff100a05dc048814113ee27e42f889d50f2213a425487cd0f961f1c6a88d4f0d5618cc32589850b9513a604885570aa2152c2aa84a909d227f66a8944d291927e618980ff100a27e24fbc31301fe20144fb89f993f202442058a0c93f312bc39849f78f961f1c2f887410f221eac6b384e913eb35b4489c09111bd22762fe86f323451cc60488d6b289a3242189c3130d9303fc6a643138122333c99a86c90812102c1898731113a237ea268c96913b179c0bb80910f9a1f2c0a08d6b113a172c309860d19e24b2c6b4489d930a0fa42538d508e630244398944d01ae31a2398c0d718950c4e205840906263204048944d1a050c4e048933501fe0ddc0bb87c7008a09ec2f68d6b0626131a364cccf01fe20141bb817701222c54364931b06270c4c1f746c9999e1b2407f880501221f1c5958177162a1cc43948b290a4a2c942338b208e63333c04893351a0d1b2604880ff100a1f1c59585650f922cb44c48177162a0ddc3e687cb0aa20bec17f855502820fac2f3931b0b96184c31c860f056e2ca42768aff0e522c8c195889c85db0244204840b0567330ca268c7a8537192ca7140ff82ee024407f82b30d9217f414d933513aa1e44176941f22d212a44678c4f22ea00ec2fe89f485db0a6c07f8091266a32e4176811719a50bb614d80ff01224cd465c92e30236316a14dc6c90bfa0acc07f84f902ee391c39882ed0c5a233c8ba924719a6244c14d8c5a8e6303fc36482b3283e237c39849f5a48e086465948df894e12a463688df198d1cc607f84a71a0d0ace15987311acd27562f88b7e8e631cc40d48c72932306a463447318e620234685473181fe0acc3988d0111be3304489811719b1237e04883128e63237c4c7809106261cc24c7c19f19d1244e01d80910431237e03187e9807602440414209888e208a07fcd0b041203fc6bc465f8f961f2430e82a90f0d18be02d862e81ff357432f8d5d01fe1cc2392cd17095e330232fc7a9056605dc048804504f616bc16c82a925b2197c6338b8719dd197e6398cf903425dca263cb1d0e5e2bd2189c03b04f6584407c420985660ddc32f86e51a161fa41048d4f11be0fc2104c7e91a16197c3728607056605dc07f83e51a4a08246338c6d0ba61e4c31388cf22ea12bc4598c4f06263142104cd0b0412197c68587e91a4a12041598d670052014c07f860708b205dc04887bf0ba61c9446888cf10e645d41b288b3285e47842b183f7098e130c0d48913095e31044118825023d244e3df8c47198e208c07888b90b1e062457b47e99a16197c6ae8d2501fe181c15981770122244c3f486c90ba60c4c4c88c6d0e4a233c8ba898e8e4b1b940bb87250c4d263e303898e9323174c37286070f2612bc31388cf22ea313c4c7d42f09764c8a489c5510e9a15541bb84f72645237e01d8d150ba6181c0bb808d1aaa1e4c31388cf22ea12bc4598cbf2652335a02bcca91a32015c2e991ea8fd300ec1f282bc8cbf197c15981770f9a1f246b38d731a4a174c3f48d6d0dea1b7c36c82070c322d5467c47258e4a20aa3f4c5d302ee02443e687c70f9251342f686ab192e1014017836510e21b840648cb122721b7c67c82072d99197e32f85af1aba1c940488d0b008a1cc66bb8d25095e333a022c04526311b261598d668cbf1cc432f86c90e4b03fc68546c9812205043e587cd0b96003c0b5919b0566359c36481770dde275c1f28c728d930acc41580910d921bbc4c889f903420b1447a8cf88d93024415980752e261bbc4c8465f856617b432f8d6d0dce359a32fc2b30be220ac2f685cd0c0e05dc32f8d5f0c4e233c8ba88b3246e336c0948ca88cbf0acc39885f110561734303834f02ee024432f86c91a2e3474313871111a2233c4649175027a27544c788b319d60f9466993372e251b2632f82b30e6217c441585cd0c0e1d3422c8377069e05dc04885510aaa1b2427b80fd0e9a1f1c3e487250a4614843da8c0f181a2c6460493370fd215942c68cf91ace35dc45e81a1095e56e2392c7c713ee30f46b38d770e4a49fa415cd670f2635da364c5f10b9a1cc415981770122359c32f8607069e1f2431388cf22ea))))) (q (q (q (ReplayFast.packedGroup 6 0x32d213dcd351ad635d467a81778d421be425e819f1669059e0b2815d000602440b383e11abe51344c341678e4e059606b815d012231a4a2680d51895057606b8c730122000c96b867106020bd4100855105f619cca8c407180061c9c1e4809100921114038405787c2022a001c00301ae0572001c057000619d469d400380060c4a038d5d11941000e0ae8459100a02440a0800302ca01c46348c5b289a17b41be8297189610f437285f904f63152038c16702ee01c414b8d5102821f2c3e683571ad2185c2e585f1094e35aa14bc35702ba116440280910f9a1f2c0a0944d0bda0df421e85cb0dca17dc30b8c8f19e609ee0cf8fb882ef0d5c3e687cb0282346468d85ed0c2e172a0b3c15d0122059c68c944d01aa320a0b3c5f902ba1bb40bb80910ba601c40b3862711a221cc8ae827b0952129c3989335056509ee04885570aa2152c2aa89fc82cf0d5c0ae8459100a1f2c0a0879113aa059c3cb87951ad635d41be82ed0c364ed20b3c3570f9a155c2a8854b028235446aa85ed0f2645ec6ab407180ca00ec048807082cb000c1ab815d08b220140bb80910f9a0c043e582fb0282357c68b8c67289a17b4645843d0b96102c67786171ac208841068b8f07a60e0c6a78501172d000e048800300764a92038c3d30111000e0b2867106ae057422c880502ee02443e687cb0282319c6358c5b0b9e1bcc30b834d0812172c2f88c6d02ce09ec94988d1119e21cc47492a3094e000c0008c6507f616ac0388c55033e497c1038ebe80e3185c9198071051e441c25d84dd0ec631ba13dcc670bfe17ec62a8c6f00e2483cb89870f164d059e3c9879718de319406d8c5682cb05740b28c5b0812319c2e786e90d6e19c41ab8459100a05dc048830105f61f1c17f855509d223043848b9918962c9c612822100825c4c87b938b18fa03a4636827b0e5e2eba0b2c0650fd1057618986871a4a35340ae80571a7612b4639415d862605946a6815d0b9e131c6b987cd0f92185c37186d9040e1b940b381a902ee0a5c028925e898f05946a684c707960fe468244c782ca131a330c7971a0d131e1ab87cd0f9605042638d530c2e172c2f888d2898f129c0488cfb19fe341c2549335196d05966a6831302ca12b601d8065079e1c8a0b2cd4d062617e40ae86e70b9e05dc0b28c5b035218ac46786e1095a33ac0b38cfa895b083442a4167812215442aa861f246601c487b82a9223a441c1e584f082cb3534189815d0b9e05dc04888c11a1605946258bd918da02442578c4f008a129c63283cb0cc105960bb85cf11820d5c338809105fe15540a080290352490c468887328ae10140b2804117b203340b38cad00d6024c8ed84ad255d059e0bb802928ae101425384af02ce32fc2d283cb0905059e0bb80910f8e09ec26383cb23b632920b2c09106020bd41008167192212bc63d827b02c913a6103820d260e3152189c0571a75057602b8d3b012219d40ae8d5f289a322c069831318cd05761ab87cd0f9605040ae86170b9617b46b643f9a2265de20aec14102ba0fe421e85ed22260f3c4c843f98122067c0d48c5506270f3ca60415d82ba0c4c04883f91ad251349a78c8f01a631aa1fcc1772486234443983f902ee024427483cb14150fe60bb809127ae0bb4012945882bb015c0bb809106020bec0a08d191a3617b421e976f19d608840ae820d11ae2ba402883cf18b50c4e1ab81770f9a155c2a8854b02820c4c72692430bda10f48bd8e831ae231f4a018d6e8627233c370835701221f342ab85510a9605041898d690bda10f48bd8cf31ae2476466e838b1aa612a42538b768627234443985d302ee0244377831316320f2c1e784e90bda0df41fc840500520d92274c0911aa212a425388e686270d5c0bb80910f9a155c3e585510a961f1c0a083130c3645ec9da85f102c235ac2538d510796131a189c8cf0dc20c4c1ab809106021f2c17a855105f615540a093070c3e48cc038843d276a058c889910704024e2c1e5810b09e10c4e18082fb044205dc0488cf9041a215457483cf18e50bb63e687c72e0d03fe031808280af1b2418980ff100a02443e687cb02820bb402b85e70c1a466c2e5800f25d613a418082f504020344658913911b248ac63944e98f9a1f1c37e86aa80af349404884e90812102c02b8d5f289a322a02bcd2509d2102c04888df05da349427489130bfa102437b86e5062605dc4c8889d033e110c6818cf100ae21dc04690990f2635aa37bc0ff100a0df44fa8d5e89d30bb407f880506ee05dc048872506fa27dc6af89890dee2fec27483ee93ef1c9417689f5922626263e6830105f61f2436c86df0c32087a44ec5fd02ee0244654889d0c3206a46268c9d10ee023499b8caf195a32643c992971165244e18980912272244c0d484e918a9244e0cf83128e4b03fc392870e8e9f1864371472581fe20142f682ed062602443a78cf9033a33e4189819f18ce0c4c048819f1a02023402287251ac52276653819f19351d3e3e59139285a278c378c44319610bb61768d728ce7017c3f442ed81fe349440284410ce60bb43a7837d1abe1bb460b80ff100a34941bb867308820bb40bb874f06fa357c3768bfd07de102c64686f100c63f5a1bec7cd0f8e54ca176c0ff100a3494339889d1a4a0244a2685ed130e0c4c1be840b035232046258045011a) (ReplayFast.packedGroup 6 0x5b142708687127a15bc32783129733170c00e948f03b62e5eb618b3e9723119c4a34b8f859e0d2a252c46f09492e1e16095c29703157c4a04b7f868e0c0a5bbc64b05b12d063e495aa967f0c7c34f87de967b0c7c9c44b2f8c9650aa596c52f0d0d2cae091882910d321a41a24b2986160d14b428866964f1d349884b2588be4ef2591c69f27bd2c8634f946a9633008400780f293fb0c9c4fe4b158f561ebc6f84b0585824ae257fc021002e0aac90e4af78ada5712143c73b063a0a1a4ffd6dd074e0ecc7fb49fd860e58ccb2349f9a07e103476249f1928225a42e185b5001e0d5400e80b50d66247c9e086851206412c769888b08161652398c30b2a81189e12782c1065e0ad2250c45d115d10fe325870e860b27e421f89692e5a0c14397852513e204e2182c30505de13e42ad89692e5a24f4397837d13e2149c4aa893727e225bc223d159292910fe4fc8355088e25a4b96843f0e5e24f449584a105a23ffa250c017001e0d54044891900fa381a21fc3550b4215bc6908021001e03d47a78d2309f2156c4b4972d12aa1cbc2508523125625342b98591117222ec41190a5087e25740bb891f0c4e109c21283e5294a381c03c89188c4f0d544fa903e887f0d541ab903108fa40fc21f8946888f008400780f509f2156c1ab83550bb625a4b9687c10e5212bc24f8f57199616842b789fd12aa0e4c291894d0ae6164445c88bb117a208c8528829088e1b9423e864b1ebe0fbc7b5843f00ea17f431387310239111e1ab8f570b8616f44ae8177123e251c4fa84471ebe3dbc2138425219e1b724fec3571eae005c007893d073602146de49f9a1820d546928021001e12bc07a8cce93ef0c9ca4549f58e4e25724f8c315125527b6b4288ba93d711bc2c949e381fa045409a8989817203623b6d1450b1913a64c384e90ed915c62b587c70ae11db63b689890eda27562b5929e932316042d3476d932225743b685810b4e15a42e185b50d5625a44a3894108d246b23b6c7c90ed926464ae86871322170c2de86d912de251c234914e9323170c2de86d90b6a2644355847b13ae27444f086bd1ae61db24c8c76d0b8616f436c899108f6275c4e8976313c126464ea89e313da26444f849d58b8616f436c895d2ec627fc4f489918cf635b24c7c93712ba08ec48f49898f8e1db24c3c6871279244e3a487bc91d323a44f28685135923a633d867d134d239e0d281971fdd238e2bf84ee91bf0cc48c345d98bb2391246cc56b0afe169a46bc1e528bd234e0f287c48f73132473946878d0e1ee244ec1e31d912116b658902904320e43024805ae120e941dd83b120551fa62c285588fa70e5c1d18e008f730d541ab88448f2f0ebc706476d86b20d6c3914763865e0d2cb52831512d24ebc495473180b647a2393c465128d1c962b4940a86fb0df41ab835906b61c942d5859b0b420e5469d85588e4b1c941be83571aba0e5c69d472586ae0d641aa835b1f621c8e2d186fb8b3a15621bec35706aa0df422c8fb106aa166c2d08d2521811bde1cd8e208de70eccaca46e986360554a9f90c48d93093c18d93aa8d0f0e4c3394675862e59d2339c017001e0212330c3152eb117ce47186fa8b5716942cd85a11a9a43022b8c583218113a61ab8017001e0d5424083ed07d6193c04144c78ae20d5c1ad85730aea15dc4f589f30a461db21bec4c70b460df2263c355207d12b60f389a6894b119c4f143fb8aea143c2c8437d86aa34942ce90c0862711f4a7142ed8f5a1d0a159c03729e50a8e1519188852f16bc2dc86ae84f71754315424d8cb2561c47d4177862219f42b087d682cb00f48ee415d881643c2048c39523324c52038c5d5034a4c12022c56b2c81000e038816519fa057403881651a7a024400196150be609f40228d45095632f20b3c77109d90596048800325ae4cbc211842106020bd4100415d800605741eb84d882bb3534038c1670c460594048800325ae3a1c2f983550f9a1f2c2a8855509ea1364997917f02ee464430e86f9259213b40ae8b2f166a01c4126415d800617cc0b2917f02ee02443e683550f9646440ae8d531a0a02340228d6f095633120aec16502ba01c62208070849b34cc6b884bd1aa505760b380030be6059427a917f265e3a1c0bb861d0f9a0d543e591910aa2155427686f901224b5c26c8623259230ac3e48c2f02ba09ec0c38bd10ec20354126427b84622e6a0bbc003265e17cc0b2917f09b213d40b386231d0e024496b830105f605dc37c82210c424b2414b874d0f8e1f245a08b2f15de09ec36387711aa643f459e87971add0a5e048800302ce17cc0b2917f033e263c676808d008a33d42558cb484f71efc3e387c916822cfc5978aef166a15942be86c7065a123c6998c450fe610fc410417780064cbc2f9816522fe13d40b3815d1d0e0244b0a92d70aa21f242aa861509da05dc6a88ced1aae1a8437c819f166a2d043aa876119fe2cf41628b0482ef154400185f302ca13d48bf85551d0e1854276932f02ce188c0ae809125ae0bec3e482ff04f605dc99a80450cc20adc3dc86f9131e2cf459b8b07168a1a843b0909884f7154400185f302ca13d48bf855509da4cbc0b3815d01224b5c17d82ff094a12ac13d808d056e0a5c3508d02852f1f1c3e486f9131e2cd45828b41167e4dac86c87d282ef32ec6618cc902ee)) (q (ReplayFast.packedGroup 6 0x2744ab280c51d8a38840638f1693d3170c2da86af11d2420a4f3c9c7001e12942da864f02d23f14007801d016a506c76248c18bae2302252c137094a25524e3c1910e19271619686c7017e56924e0c8090fad25360f489a68d570e7c1dc8dfa86fb159424780f127710d6e1be8954832306444aa835b0ad21aac23f87250d420d541ac960b08690d6e1ad89408ec7068c0cb81a51bc50d6e1ad819112aa13a4007801d0b42166c057876312d2170c2da86b3123e1a140538c8d21811d8e860857185ea0c04256c00303f50d6e0c8857112a906460c8876306b6157c5cc89c486b71d8c0c886b713d22e442bb971911ee164c4e289c111722534adb88eb0172593c4e3419196822e441ab835b20ba0d5481f8d4d13d215dc3b186ab0dca1adc007801d040e2e0405788f70b260b7445d90a517a2279c18c9565095a420c37e8c2520fe24f42e98b5507de06447f644ad9d8a0d544fc84ac93cf0d5481f801d001e02bc5c085c30b6a1acc4f89083094e27e43ea89e697a30cc42da8021001e171c18b81cf2aca07ec181827517a12ff610b922497a35aec0b54b99972227a435b855d2e312e463b184a4963311bc23989ce960b0b4caab46f7a07e1bdc82e49878ce6261a4f9d00d1ff20e6480049e98d5605b43b189e9160a11744f94b05960a1aac0b6876313d2157c1ad86b70b2622e445d88eb10c227cc1fb845316321c3c33880c9271d2c6635b86ab02da1d8c4f489f307ee2c142af8593117223ac229835b06aa1bf484189f92cca0074a204b058d5605b44e4c57513e50d6e355816d06b625ba4e0c327065627024a6c7c30d6e22e445d90a311d61fc43f582e7064e27144e489c707ee51f4226435b8aee1f0c1ad87631702116435b971911ee164c4e282e7065622e445d89c1214623ac3f589c707ee114c22688190172130cadb89c886b70d6c3b186ab170211640b686b7080e25bc47b832b1261101e18a8b0486b71aac0b6896f080e258c35b876308b22e0447b85770b2622e485187eb115a1d34195835706b624c44a68587022213da4eeced3126f079474244c79f9e067c7d744078d5611643b1816d0d6e101c5c0971912dd101e28784071255127e19588f6880f1d8c49b86ab0dfe1c042da8021001e171c3a480f917a20d5c1aa80f119963d3c7ab8f6b1eda33347b883990e5e127c4ee89e7098e101a49bc6ab0dfe2c6449589370a1e03c4ba38f690f5e3d125a0c6ab02da170c2de86e293a30b4c16696c29367162c241497586ae0d544d947638d5625d4355816d12de15dc5c886b712d2158447b859305ba0c9c19588bb126e24c485287d52e5a0b243b149b380f6381c5fe8e14853713e4286829b12c51aae4e889552b3a2e64355498fa3961fe2355c9b30d56263a4e8d59d168227425fec3991c5927ee2e185b517fa1aba4d9c6ab2b3a27442e185b5136627ec9f38c090d5d27ee4fd959d12aa1c9c4e886ab13660c6419a85c30b6a57a4357852f2e8e5b0c2438c0f059a403a4fdd59d13a21aac4d986710632454cb05835513f6269c24389f893f7257433f8940936713e45a089550e4e15742ca8963117642944b487292e62247a474c8e913f626cc33f89e6981327442d28c08985f467441788d6981f16f42da8357002e003c1aa8c0e8d5756744e885c30b7a003c00e86dd185e520405786ab0b5604e2617c9470b8616f436e89d1185e25a4ace833f12ba274427c87270ac215d44b1858d11764294437892b048624dc18d895d0482562c48c46ab839e0cfc3e485c30b6a008400785c7062e08040fd83030d5656ccb5d94c702d53106a61834a985f16ac4aa4b418b422d02615d755120a05c2612c35706aa304681f905d073241fa607c65529b9303616e93d493a313a44aa89d12b3a1c9c5a0896309d225542da85c70ada1d04b96850d21212746274848713a1276e001830105ea07f24e8c4e912aa16f42da835706aa567439389d107da0fac32a81bb13ea40524e8c4e912aa5674393868713ae276c4e884650a1a41da604c5c30b6a0d641aa960b086a10dc5fec56d0d591c9e0b683411682156cb6a94b10b1245549f88021002e5acc857874d026a02e435b895d129a24c439385730a0a04142c788b92b96251a5fdc3072a812fde16593ee97b30c545c74b9982da27d2596c48720ed101e20392b695ff11dcba6498786ae0d544c393fd073226e61d38dfc933b1e949a3498786ae0d5481386f320a526061c98b2c92eb52049744973863e43e2189c45d0b2505b6b9e816c849b0d049f8416d82da09344c0948f046226e2126c5890b7a16d41ab8021002e003c1aa801d22aa523c9a380c5031e49b410c96b306260c5cacd8aff0d0e09341f88985137a274405f8d9a86270c4c4b9823113390c4e11b822d12e905b6b6a85b5002e003c00e8313062e0c540b68b9917b203145fb94b1130d2fde3279347238649b24c3c9870b162e648b1852c97d30e6c7844bd9858e1b4c0bc90ca97330c4c18a800f0b6a0c5c0b682f3066a16f45cc82d30c9a575c9f686d3026208925ccc0170b7a2ee4369910f06260c542da8317001e05b41a48017001e06fc0de864f01090c4e19a87c90042171cb3a959b2c6e5aec1818bb90da60b342c58b99002e0074062831297a315842af89e697730cd48aa87f70b0a5b125d7c0bf2c9d0c4e5a0934724da) (q (ReplayFast.packedGroup 6 0x338a409cd250e8a3574685891918e60eb46a685a5102524663088d250e8a35746858065037648fc8ea8ccf095e35da3a2c0db1af2154417d82ff0aaa13e43a28d251232338c27884c1222a33e415f829117860ebc1d88d6724f631ca48cc74501b635e448c93171acd24660018ce71a4a342c3e587c70bf61e541d784a7095245a46bb8ccf11a209fc06e9209007e2af4101474581b624ac30f86111ace24643a283bb18e624f601e91708e8b036c495861f0c221d1448ccd791ace1e5467c84f90aa20bec17f855519c613c415f84c105222f5408b89190f6524ae27c80db1af2000c67385510aaa24ac6b385d5127a50a446786e11282338c27891d9222a33e24a0c0db125624f43a2c94118e6000c6738d791ace1754a1488d11062009c0a9825d0236333c0238744928301bc91e493d81b635e44958d670f2a17ec27c8d0b0aa215541dd83b518e63534032926928460a341c78d731ada32c4278976524e6233c67c86e1042201540b9492b8f9a1f2c2f2919b2239036e30d80db24e231ca06dd14719c6342c06d81191ab924968898cf892334c7c66747f78f961f24ab74727801e050c3e687cb07460e5c6b38d250c2617942e547258006339c1ce83a3072e35346b38d252642508c64b81511ad9195e30a87cb0f92436c3c784bb06fe0e8c7778d66887706540018ce70346065c639975319f1080e6928d6d0006339c180855705ea152c64b8203087607a45b145ab801e08040fe8093223113a617e82f30505012602492d725da4b72265c65b0c1e5d4432b435b9f6e3f121acc0f114090d5600796e1297908263aa93b0803b228444440178af61f0c247855d0b1a22e485188a50fde1fac26582e70411003e00b895509d216ac00b895506b61164007835906aa00744a3846908c2250487f8725015a1a844ae435b927a005c1ad46af90da1cc200bc58b002e04e22e3c77517ed0d5e2c087f483231b9c882408786761fea00bc191002e00862c49154802f008400b813713ea2552010c96f0042021c35785c72902258c49583568d5f005c4ae80210d5e1c9c35f89248e4f005c09b8191090e4212357c017026e25540c8848722a224ac4f74357826e255423b972f12de16f44924021802e1abc010894712ba04dc4aa8357002e27d44b79741228a46e2357c191016d1a1e19787f6804300840c8874d297e04dc4aa85c708ee5d0445c90a3124a25bc339c5772751171e00b895c80431d343c88017032252fc01085c712b9008604381cf032246cc1988317026e2554b36872700421f1c18145c7848224622dec32d2e9d0086010800f0b8e096c86294850d5246822dac3352b650c1619890e482db14343414017810e0c5c1828b05010e0c5caab8017001e020c2de8087062e0c145c1892b221e04dc4aa816d0b6a0b3c0b586730d0e1ec4ab946878d0e2cbc11889bc8ce7005c0078083133225f44bc9745131625343578673130925362918b2e9257021c18b8b83032216f419881cf2c8a53d2182c13712aa05b40438191002e003c182894d12c61c9c4b7851b0aee164445c88bb214642944a3937d124a59b40418969010e0644b36886f123224ac03c82c118ae08524a6c1372e5e2552498c57713d5247e3b693648e4f258cb97896f0a361a0c4984305810e003c34f973f2e8e2e5c18b91a504fa555a043c13712aa021c18c830502da5cfc5c0891f12de1c9c4b1851b0d0624c411b963712311c9e48f808706322c1411b8918860b247c11e895c816b143c2ca4087810e116409b8955016a25a448f895d02ee4eec4818577111625bcba0872712c502d609b895502da582c043845906b20d544b78577123e25a42b083110b2622ec85280b527821f5433889410e4211f421d893d0a8a0c1434347f785824c42357c975130919ce3d886868cab0b4c9df46318c6206940cb8fd48b87192c3dd44a58632590a14dc3350fed02c62b0938702ed021e0588087026e25541ac83552c1610d421b84a50ab615b4338816d06ae0a6c2c888bb016b429405a8968894b0d641aa843513f610da1abc577139102d63eb8311123d02c649e813712aa11cc339835706aa1bda043c13712aa02d458c80b506ae005c0078355094a170c82a90370caa021c058465586aa12942e1903706ae415432a80b5032216f42e386af03760b4c1638e1b17721e1c1cd89e113864262357c4a50b86403a058ce1b073602c22e1c1370b8616d43578655129a193405a89811279253605a86550b8616d4359893d0d0e0c642de865911d31ec4aab46558b8616d432a89c70d5d195625280b506ae0d5482a903720f20e64058c9cf134a003c00e80b12379129605a81910ce2195438289870949195633881910e1602d42de85b511d2195c3298319160912964d289cf0cfe275a05ac5c30b6a0d5c0078355003a0e4c25289e70d5e19541f780b51f8a05a40d680b1134e25344d6903511823af24a6c1911d82079c4a649ad8b9e003c00e80b106ae1b9c4f289ad014e3ac4a188e8a934f06441ab835520aa420481b90792df63fa205ac5c30b6a279c35784a5016925360c883552072003c00e89a7081a02c47604655894a279c32a835506ae0fb49a88fc50b8616d435780b5801e0d5400e9083016a27e44a68ec48cab170c2da89e70d5e12942de8017001e00741f480b113d20c64ba387ab0caa) (ReplayFast.packedGroup 6 0x392c4dd8b950d7a55dc5c9408980a6359c0638d3b1a16022406d8d730c06053c43e883d02ba4b9c67c415d8aa2155489e84f709de1ea432f414f91ba0dfc67c805b227a338a06dc00f0112014c6b380c71a76342c0018ce70f9a1f2c2a887c70aaa183406d8983163a474c2e58d770b9a179469280dd10f2237467c913d09ee5d4432f40dd806a20c4397815281b718343e687c9036206ec67c8c730c16017446e887d107a05cc10380d70db61c046a6408980a6359c0638d3b1a162c5c0d881bb19f231cc305805d11ba21f441e81730c0a35cc06b82351a9a1c046004053818e34ec1a78d0b0006339c09d85510f9215542ea80531aba0e8c0448d7301ba35e427684bd0f2a301c60180db162e0dec16586bd0d861d7c5e140dd9a16000c67380dd0336069c67c887718e503760448d73018e34ec0298d5d1a16037432f8cf9018e34ec0448d7300a635741d1800319ce1754a1840dd874617f40018ce70baa1e443d1862d1aee2344467883122ea097c9239237199e338c65880dd0556019c41b811319f212ec43b942f18e502260638d3b00a635741d185fd1a16000c67387cb0aa21f242aa808919f218640a788f3055221dc3d1878f18e635dc25d81a7285e479c461414f801e1f2c3e680c71a76014c6ae808919f246441d186231a1615443e385551af213b425e8795180a300c3d9873d0e4217bc5d68d25094612a48738ccf049210ec5e182cb162d02261d1800319ce17540cd805d011235e4a1491e723f5022602e800319ce066c1d185fd0baa1854bb987912eaa05d4467828f22ea195a029c0c71a7617f40018ce70baa188c68587cb0f92036c02987a90cbe33e40448c7302ba0e641cf8d251a9a477ca118d771ada1bd40f2820321b60a3c8ff88390dc220c4467814f0e5a18a2101c00319ce35b40f2830105ea07f467c82fb1ae60884383820d1699057668580530f52197c67c80db0006339c2ea80c71a765dcc30a94311ae5022668580530f52197c67c80db018e34ec2fe800319ce175401383a72ee616bc30a8d7324ae35340449301285d02260018ce70f9a1f1c43c887b10622354458827b03ba1b9437386ad1ad9014e06d80c71a7617f40018ce71af202246398027074e014c67188b310f221ec41888d5116208f413d4053818e34ec0448c73074e000c67380271af2036c2fe85d50c460d3c09d87c70f92057467c8053238e1e444158297051e080c8ff91651ada20e441e87550ea220c42d68c130cee22c2029c3a700a617f446786e122ea2154a1791e1097602fc9038cb0852f031c69d83a70006339c01385fd0baa1f2414b83f90eb20e2ca17917722e50fe68b28755178d0e2e0ee862310561e441d3800319ce009c2fe85d5069e04ec3e387590ea650bc43c887b1062232446a81530cee09ec12e8d6d0dca442a14bc7c70f92304c3ab8bc484071f2c3e385e90e8105760638d3b1a160a9c00783a70bfa000c67385d50c461f2c0ae91c704f620ac37786f51ae651dc6b6415d874e000c67380d3192e009c2fe88d1119e20c48ba88b1285e07740f284bb01ae35b4a69956108523532044cd7901b6342c044815d035e022a0aec0c71a7633e402e80611a16036c0018ce70baa1f3418082f5071623846b983f91a4a05746a69227192e07ec10190f125fa1bfc202882f052e46721fcc0610006339c2ea862323be35dc4159403106e234406e8831102e333a1c5c0c71a760e6449e8d24811335e40638d3b0006339c18082f50aa20bec17f855519c613dc264808919f20afc45a829107320e7c6928d4d284607f46b681e516a102260638d3b1a1606bc0318b1701120e6401e8d2481b7000c0d28ce6818f000c67380c701b6359c0cd892481b7031c21d8ccf032a342c30891d31aee036c2578d2481b7333c6bb928909563572063cd0b0e8a357440980c71ace18448e791fd2512338c66781bb022a31ca063c8130e8a357406d8d791a16000c67386230baa17ec063838b199e205c41888d107f235341dc8c7323be20ac37c862887f3342c3a28d5d1026000c67385d50716333c40b883111a220cc46d80db1af20fe46b98557084610f464b45578bf6000c67385d50c461f343e39437105618a4bb286e5252a35b221ec00319ce175420284211ada07a4114438b90261d146ae93330b5e0e2c64b828d019232c21c5c813229a031c2118d4d077231cc0329226818f000c67385d510261d146ae80db1af2342c2ab854b018e0e2c671843d102e333c99985eb229a10e48fb922718e603dc01391f2887b20bc41886e111a24764a018cf91aee050c2f7843c902f000c67380310f961f1c0a9825f04ba35dc3d791be87171d146ae881301b635e4685800319ce5c9c26f85af249a4ccc6bb8ccf280644a412f40c7902e31cc1c58ce32b0a204c3a28d5d266616bc8a6828d084632c40638c9687171d141c58d5c90271d146ae80db1af23494409891918e624ac4a08d6711ca0e2c67148e58bf6000c67385df006a169408a8ccf0a5e1e4431688d110e620c41b2945f02a6029c0ee825d11ca325a4a0d3092af924ae48c8c7301ae353248cc8131232205c6b3415d8006339c0ae9227192d205e032800319ce49ac9138d73102e325a409cd2501b635e40018ce71026359c1d98c7300ca489c64b92710c3e33e497e882f01921b8465891d90252)))) (q (q (ReplayFast.packedGroup 6 0x3ecc0f18e9e93bf43444f0891713be050c0a083490379278611b891a93bf003400a808313be0d24b2a49df93be05044f080d51f8a078c48d49e18376003400d80ad0b8a16dc00a80850c9e1ab474f49df801a00541a4965507ce02124ecc145028e0c5c18149d78d520c7cb8642bd857a24148ec49d385a654aa4e8c317001a05140a0801b28ba5c324d5c239048626aa4e7c48129cd27263b090aa938302140e0438f871e16dc006801f0b921d2407c89c1139e2594493800d002a1cbc7a182cb0106272448b49cf871e2594493967b1259272603c8db8938f0c9c59449c181e2249a1c7c9c1001a007c07c89270a4a14842db800d06e600542df838f010a169407889391387270c4e38f51075a3d1a4e3c39b07423d224e1cdad1b560e546d749c1803e0034079892701e23da42b58583026e24cc2d38513127212044dec24312b126ee23d85a6935b0c7c0fd49a789da13bc3a680fd234d070e0a181411f52070c48b49a58bfe30aa4ccc9af133e1cac4d8454f8d1626643fd85450a9e43e4179866e93330bbc17c90f90a9219ba46ac77d11a9262e22f938c8ffb1b4c3fe49878c2249124c2c1792265260eb948d7b1b2e034c7244981814e28d24becf7f1e7a04546f64979844a195c10f497592aa57b24b7d233060925a63e98dfa92c70dec43c860d07d5257611296030e8925560088007015d25362bc846306f211524a3c5050b21250607d87f8925715cc41e4925892e042427849198efa1ddc1bd48fdaad2002c8b848f38aee157440493ae91cb494425a48dd86061c5c3f048d58b0a1fd2467c31d0fc1232e2c0856b0ff203ec3fd4199804e06640289443249507be0f781f5060523263f085450ff2434432f48c3833a181244cc39f08f222648f048b3863e50e4b5690f90d260dea07dc61521f2198c07d476f8ede526243ec0310c56234407892d090f701ac88f48798cc6185c1bd48558a4a192c3d9483d8aba164241dc64d0e1920de18594aa90570bfc3e382f500060a0c3a448178f164a743c248138bde1f92332c665012e100a007c00f29bd1fde00795228fdb003ca7f47e3801e57da3cac00f2d291d7e00796968ea7003c95f4751801e52f23a2c00f2a0d1c9e00794fc8e4b003c95946f5801e51ea373c00f2a6d1b6e00794ba8cef003ca49465f801e486232bc00f285918b600794768c07003c9da45cb801e529a2abc00f287d145e007949e8a0f003c92c44ab801e503a251c00f280d10f600794188877003c84f43f9801e23f21e1c00f233d0e2e007919086ff003c3f140fb801e03ea1bdc00f0b95008e007802285db0b1489942bd8bf617448be42a98ac215dca45859105ba5bda14bc5610aee270213dc03f238108462b293b882eb184c0d9955c82bb0184913414f8422015492f40dd8fda34fc63383a11a5d031e30c821b0dc5022600180c701123392063c1e503c63232044c1e718fd014e04480531aba10ec66780dd09523492029c0531ace342c3d88089018e000c673819719f2057429540dd811206540298d671a16000c67380dd2512184c0cb8cf881bb003c0638d3b00a6359c04481951a1617949418d790876333c0018ce70f9a1f2c2a885551aba13b425e80dd13a6172c3098cf9033231cc01e82bd022e338a06ecd5d00a6359c2f280c71a760e9463980db807a0dca044c0531ace031c69d8d0b0aa2155404480db0f4e1ec410184ed1aba0a5c1d2839718e634940dd803d0579036e04480531ace031c69d8d0b0aa21f242aa80db01ba053c6ae83a5073a31cc6a681bb250a485432d8b450a2e11fc2768507186d053e68580c71a76014c6b38175036233e4305814e82eb014c6b38d0b018e34ec04480dd0bca15443e48555250635e40ba8ce309ee132459c40dd8006339c18082f50f923494baf8395072e06ec6a68d5d289207f46b681e515c5036e04480531ace031c69d8d0b0aa2155406e860f0cbe1fdc06d8cf90556182c277814f0551037604480531ace031c69d8d0b0aa215546bc860701ba057427684f719f2053c13d8175a4ba31cc1d08d4d2642560a0a7c0c71a76017404480531ace342c0018ce70f9206ec639975f004e0e842f291fd1a9a232c6678c9703c6053c41786e102e618141038d730e021b7a0a7c00319ce1f2c3e3825f029a35dc12e82ec81bb35e40a7808900a6359c0638d3b1a1605d414b80dc85534a2413d429799c635e417d82ff074a1c9c6398cf9057e06ec1488b0282eb053c04480531ace031c69d8d0b227a33e40ba8b370eae47fc41c88310a5635741d2872518e509ee8e4975e82eb014c6b380c71a76342c0dd8c73074a03720a7c0531ace031c69d84bb01b635e425e80dd8a56357206dc7cb0f92183c3c2408980a6359c0638d3b1a161f2404484bb0406036c67c81b107862c7cbb88b1a81b7003c68580c71a76014c6b3808904061f343e587c901b635cc30680dd029e172c0ba89de84071e9c3d88d79097a35720bac4bb0f961f243c2977113b1053e306800319ce1f342f285e10c8634946178d6c81bb003c0298d6701b635cc30680890976031c69d8d0b0006339c3e687cb0f8e1f244c18b1d163e474c2e58d770b9a179469280dd107247fc14787610f1e35e206dc0db0d6e05bc18082fb044220ea06dc00f0d6e05bc0298d67018e34ec3e683010f960bec3e48221041a) (ReplayFast.packedGroup 6 0x24fc2d38547282a24bc398894510da15f42308d490a8522ae1218b168d5f252c280834d069e41dc83190430792035c71544d1962e0d4c1a7876f125e09349a3894b0e9a140408284d10d5e22aa58ccb1716322582590c21b057d2c6e411886506892c6628a89e8962f04dc49a4b038d7a11a4ad249bb8ad226ea4f4c34d06a61ca42b29183290512e618a9192896f12dc29984b883330a440cc48e791ce27a2571c1ed04e927ee3a2813493eb073c178825503fa433c0208022938b2a8c52a899b14f514d64e885351389240e0e785572a4a583a29dc3172c85084628793af0422240c29d89f1911625ea4f7c06b21d51f962b587e493d72edc5da872f1871279e01f937301e9277e10d80932a2d276621096e293af0cbca4d93ef02f20bf43a695fd0441274619684670d8e23da4e5c6a121dd24c62af893082870cd418c856d028526fe16780f6937b130425e8f7c936f075404f49b585ee434a2f9c5f3120126c67be8f87097a3e024d7c0f114a526b60d281528ea717540d28628801b00343a94965801a25920a1c00d0285171600685c490f3003443c4919801a24624b1c00d12c503ee00680fa9167003445948cb801a232a2d5c00d0b550d56006835493570034a6747e3801a1f8a3cac00d0f291d7e006875e8ea300343a84745801a1d1237ac00d0de91b9e00686e68db7003436d4677801a19da32fc00d0cbd180e00686028b9700342e54557801a155a28bc00d0a2d141e00685068957003425544a3801a128a21ec00d087910ee006843a87f300341fc48b7801a22da1bfc00d06fd0dee006837a8047003401149a980b248024d1d473033a068c77449a18afe1484a4b49958e563f4a4c9c4772775261619e85be92ff0564a354977a4665c823a9c3190ea525c638686630e1d25ae0af87f692cb030c06080230fc65a820c7c64d0283071401d81be8267050401181d507864bbc0c7409984aa4f82033c067018a04cc04c495f8ed2095c15c45438ace0fdc2a14097812e10648a549598b06525a478c5610e5623c443748c38016001c089482b83fe585421b47d38f9620aa0f7c00303dd08262bb82088b9f0e943e942298b9e08a2379c3ab0de50ab617b82ac80a3014446149518dfa43a24a4c039043124962c3892492870c5cab247fd867e1ff2356c2f90d59199620f866492831a54a5a4939879e49aa499c00318a509de13b80f68cef51d433b492d866e5afa2e5c3370b952486b7196d2909b1784b46426b800609aa373c2c50dcd1efe2f0937884eb000c13a4725863e2132356c3010e4917162c289190ff1050e4a0915481130cd49f84015a9661642006c089001a005449089d1046a256200ac08902865c3418f80151265050e00680891266050c11986ad137d16fe3e3967c82871a7c00a400d811217142df8143001a0c143df87c913a21b62006c93301120d0c0a08015063e2c840064927867e0c0a0cbc197034a3fca48dc2492d45245e18f8b208f7f0cc44ec46ad848608d44db40898f7e02244bf823f046e268a2e4c56b0b4d16de13f82d6828b1d5476c401b89364d52006c00d0036051435689d7015d140e37f8222828b05140a08503135a1ab2281c14502820c640fd8088877f4f742d3438f80f60efa0a3c07b1b79007e1618984802b00544b58327003d005600a8949132a24b4191801f803e25c44af40158976051c2c0801f0b7e17241a089bd03861fe43c589431242005400d8977018a02fc77f41c38b024fb20a3c965003e257c2df85b70b92051c4a885610a365d0c4b587c90386252428188bb068242944378927001e08e448d41c392ca007c4af89510a365d0c4b581c3132a24b20e1c965003e257c4a8851b0ac21cc4435888b1325007e4de89a103860d0c48b800d002a007c00d8139071e1494240858305a2525c041943c922f070c1a18143001a00540a08939010a01ec09c838f05a2551448b49a18c9a08fc48b41c3801a00540e1864b0c9a24e4042891700fa37e20e1c00d002a070cb2a8082933f43cc281499b96520b8cb3149999c563e8408a8f68932b0ce40a181470222513a4c9c5910aea250a3eec56d0fb920f6286883c92e342b44b247bf8f7e02244b882d1071e04e24c6c7a9268d25ee287883c92e325c43e3898d063a43444c9897a92e325ec4b88994932f11fc3874995847226bc4d088371361264e19e899a931b25c43df808905ad25c64b8897b811224ca4bbc01500364d1c155951092e31efc16183390112050c0a2899b0d5a08e4110899f0d6e1b4c4d48307136a24de2be96048f7f5b9cb2a8089001a0054042864f0d5b26ac4e5823d13450226199808883bf1b8c3854089926e264c0ef87bf0b6e17243e387430b8a003400d8053015a022435696ed08fa249c4f38d4501aa32423dfc9930b6e172449b87c703be1d0c4cc8d7683bf24dc4f582d303be277c4b841df926e264c1c789eb05a60b244ef87bf0f8e1f240a08977132a265c4c6897b061e1584124832b1892339c0ef81e510ba577a4f5c93705ea0d2a4c9c93705ea2e3c49b82f52b1624dc17a834b126e264c49b89df8286050467c819719cd264e160899312f617243e485bf0f0e265c3ab8d78926f05140a3893706320c0a49bc91b13be27ac0a081e7126d27ae006801b015927a67d6819f1f8d279e4b2872b12bd27961d592fe93c3)) (q (ReplayFast.packedGroup 6 0x8e4515496d890225b25c8c23314852d065a08a7e93df27bc3864b49862e1a844a181cf16921c2c38781fd0da206dc2f38658971f045c8454b818bc20c5c4a181cf23660c1434781b10c2653b41bd87cb05452d8e29295c696ab0c5c5c147d98aca1cbc3ec4b498cc20cc418b86a1039e272c29d96290e1d2d0609b83c09607262c581889305ba5a1a59cc33d02692cde240843e93a30cf4350831b039e51d497694e513b602ac2ab825112b9267e2b4847b12db14944c848858cf6159ca5b8885110e428c4808c0d272d258606a8e4e92b70fac30d94ca92a7169471548978b4a410a3eac2550e891b1619490aa8c0f1b143f5860708990f061e081388cef0c6c33b81550d1e51aa1e0c3c115651e56b47889726f90f0655c896d0782523c3ca8ab512a657cc16687d48f2b523c3ca867510132ad43eac24114211e56a478ab5154e15d44c98a2a878325b455c83c10f2a27443ea8661039e0c5c2b0833315762a9c55a8a590aee1af484d830f08da441424f88b9153619c453690a3219e276c16490d7015202ac181874d0fc609544b082ba8fab256c51543c192da2ae41e087958ac22aec55b85770a362024341879514d90f0655d899f0ac215dc2c988bb214a19841998a59154e0c3c3eb86710faa28ac1e0935915351f5633083170a762e0cb158a6d0e0e1adc24f43c18ac215dc2c988bb214a198452c830f0fae19c48b08a8d0a3201ec3ea88bd105222fc4418b370d6e1c1c311864d0782284425795d2966f28ac2bb85931172428c24f87eb14da1d348f6823714212c6636894ca92db2ae458c896c92a7158455b8ab512a611dc879974096570b34a434b1996324d1c3a68b2b156e2964478c51b11e12cbe2c491550d964cb40ed926d170e534a40bd4e5102d2cae18a8a432b360b34594c23114212c6658c8a4296370f94ade4b198462284433a822d145525b655c896d157520262b08ab712a6146c404495392a62ada58bc47708de3072575c30f08d9274623b8ab492b7256c2bb8aba933f119c553496d8ac2290c4e88aa692cf0ccc5ec453588ce14d24b0c1850045256e4c98ab492a721bc52c494b8d4245824a2c945169208dc5754945845a08c456d493f8c0627d2363c6c708ba4dfa1abc76b06ad24ee18f88ca81c7073cb368dc50d6e02e44c5406d81c601b241ed37521e620f2156c0e311be0ab4036c06d0225119623286bd2e3124d623293ba925f0b34ab2492386164d9c84e9540923b186c48e49218d2e5d1a48ed107072201ac93648c98f8e5714a3c831d0e76151c2a286970d16232432f82f70e3e1fd436784a291ab1dc43b3837a912307543f14795858257ca250c4952a090ef6365854e869b0ef41a6895288af161c255813486a7192c3dd879522c10d36287834c86a31b3c46a434f8aea12821a6c3bd12a615741a6834f06a234e46908d59078a24ec03d891c86a30ef44a983510aee24821a8c96d06a20ef409c435186a6252c2c283bd12a60d3c1a8892f12b64fb48aa894512461adc2ba8467017e115c4488594925f0ef44a984770b2a22e4475892f24da02e44a2834f06a215d4227492f86a6252c1a7934709c213ac831487f8ac2267c43745278b12050a266c6d32cd90d4e1de835312a512ce3d787e086a721fc2bd84bb077a0d341a7855d125e12cc6898d0d0a4e0f4c1a98c58896721fc497855d0af612ec1de834f0966149c695893506a6318a259c87f125e15742bd834f127e0d4e2c8834d06a60d3c45c88bb114a227c2668115096524fe49f8d2b07be317249fc3c50792318a49ac0652e3e13d2497c55d0af624863e1835306a24ada43fc3bd06a60d3c1a8895312da15cc43f892b0e9a22e4a5f88eb114a1adc26680fd24da02e422b894490ff0d4c1a796c721ea24aa258c0f109610ef609b83bd126913461fe837a89631cb425b43c781e22c621dec3bd09a224ea1dec3bd0a3a251425884d108c624fc1e3847f069a0d3c49743c7928a118c1de879112b6189443f834d069e422c83183c7208521fe2d2834d069e417481f83c720fd1a8e3998556877b12c449f8921162e13442c189610a4224ec1de89670d460d044a5894508c621fa351c4d1127601ec18587c106a60d442b2894b12da0c9c2bd891d16350ef6268893b0b0654bc35182ef0dea252c4b689450af6118c1de49cda0ba49f47104921962e160c25884d1292e273428984b109a2273403d834d069e248258bc24312b521fe2bc83bd86a60d3c1a88509077a21fc47588a5089e552c266492980de4472490ce2b20864a04831491d869a0d3c69c8d21250231c2258cb29096122061b7836d000e4bca258cb17080a13441a6835306a2158c49d846b00f60ef44408861113e103c20884b1096619c4053872101d603c448e8929295a24840458dfe96531344289893a877b0d341a7807b07792c6603d8b2a962f2c5c268834d069e169449d892fa07e417403d892e962f1344235893a925f4a04710401d881e007425848ab81e22caa22fc45f08991abe19f88ca89a3134424088ab12b5134626886af13aa259a357c4d1162e1abc49749e985be4da2497c96d12ce15ac392823912391abe2928961162e0c9c28f84f912960d4c1a7857b0eaa4d749ca44d189a213e42928b1713d225822a1c24f2a91134658c84d10f822c5c1a986af0afe25b4455895b292e) (q (ReplayFast.packedGroup 6 0x498c0948c2b0f4e0f342794c2b8b0e31ec66c8c2b07e20e141e18cbd8606328cb5384f08c8b5b5419985870b1613ac2448487059e0c5c5c181350212043c61280ab197a1e9c3228639224a32842764cbd8b1613ac24484872daa0b4c1678c7b19660f3c967969918aa07fa275d6d5062e0ccc04486df09d625046668b8305a60b3c6608cbd18f6336461583f507d6498c1c2922b189133062338477155530ae2c3836706d2328446a842d124a30ac27844eb982e3334b6a831717060b3c19984eb197b161c3d386450c72328427684f1189f0f54094966689d75b5418b83330b0e333416982cf189e498c09a810f09d649dc96787b303fe17a465e4c4f982e0fd4b0a8cc1189e599a66cc7cb18aa276a669c7710f46334a66bc3eb07e6335601e972a99a72eb43ef44eb843213ac8974cd19bf2465c80e4ccfa62e13b2666cc690b1612246214cc9ab6e2d42663c7d7061e2972662c1cf062e4e4c8774cc3a59e07ea660c04306d632f265fc5af255525be9a1896e997b4d4c0ff4cbb92aa489a65cc05f24c132de38689710dc52c7eab981ed1965244e8ad8912963b2bd458f88f3163932ce6598da101a6393a65ace2b019a3c6a659c0cd019236220cece2b033a3fc25a8c331062e46cc46f8b5121be4374901838a96a30cc40e795ed2366004c5a84caf9eb2385c08a8f98995b23543dd4cab90620532654d5a32455329e10085ed03f532967f6819d1c41328e2aa96730605328624a9673193f547c1bd4c9d91aa5a9ca8f4c9b861e2a1258bc0f10a1e2c5c2c74c9987760ebc6fe4c8b8212096a143c73b19160a1a64bc3eb007a0fca649c58527d9324635089410e0e18cc1bd4c8f8e1a1c2c3198602991b0c6c85b4c8b850a459a644c0372349321e30d860f07e52bbe1218233047e2bba642c68314e9320e3418a06990308cc523450d8a1a2ab263fd3e113f531f60558c248d4b0c7c2a384950fc21a9487c4985839e261263dc5bb0b5e1dc463ac7490f6531ce4798acc98e301048d0482b8156592c4154c6f837207fa612cc250152008a636d44b241a31ae0e98200924f1f240e7892698cb1ddc3e48c6504b6547c48c4c658b5e16cc2d8825b22d930be6328c2f23a131a623b8473230931962dd85c123a1318e334939e98c3512c3fd4c57848608cc5d04bf382aa42825d5d13918ad2ea65d58ba90e5e2fca5d5c72d0e522eaa62fc3410d1e1a6c2e24c5d84b616ec47a4543858a150a62dc54725e931661ba83ee98af093c15f4c558d4e1a541bd4c25984a008a623c0d1188d314e1e181fa9603157459886831601314639484b4982f11dc233846f182d313e1ba932f0bca17aca6b4c4d8116012a625c3c30b7d312678b8c4781923b124dcd3fd0de626e48134c45a0c60f3c7154c438a1e41da61cc3e3038130de325870693f70cf44fd4c33a03a3e2408c8df898631254278421181e20842617c25b2a3d30ae0878129095630961e1924e97f311cc233846f17f1307e2aa936f00a5306e27b84f10a46304e889934321c9060e1c381830c41303607895d29767006424b93548d4b1a943a34ba38d3e433a5bdc065259900562ae8307064e15dc2878014954f073c0fd4917974614d4618449d96f614d45d9440f87ee1274207480987860c0a102cb290cf229fc4048b3f0d3e0c643e38333069608140e789172b020c0c2f8965e840b29fc33c8319040a58dc553420590120814594867929022ed460642058cf229fc18c833306962cfc34f9481291e4d1c05b8615040a1b2c8e5926d0db617c48d84b298cf2202453f953912060ccc2528aa79652290a152c2a52219202633c858b10122e4c29494810b162a9c59648098cf229fc19984a51011303e3a691ec981b2adc536816d157530268a28672980f0a8c5c88557044130160788f68980705f40e04c01868e0b3499d40f98026001c07c429b8cbe1b3c14d4bf7822a3d1258bd1432ba52a9e5538b1718652e4e287851518692ad62ab870a94ff19e409c8ab5273a2e4c53f479d8e5a1e7255acab5048629fa5e2c897207d01b6036821e92070c7c34f8b3f2d5a1ccc481454f8da6153c9f6854528fe1dac3b28bc517ab128cb1f4bd1ad5a197a5e3d0c9122e17c418f869d219e01040e789d1067a4be42df94910e2e155c4a0837a978b197c8a04bc384aa0afa5ded6ad016e4d1c3b2875097731cb407893c2976f1c64072c0e509352ed62af8a9a975b1a94349837a973315d405f86c113152e5e5f68beb17792db619b93c696d318743c74b51a1be096a59acb5116d92b6e5b48adb047a2cd25b4c241046e2da242fc5590e3a126a002c00510bd2dae2b0859321e64f025a8cb6b0eae2d425cacab72dea2aea5a0cc21183e1d5c5e44ab99536029c5154aa788ee306a33cc6791571248e0458fa88e6319343da46798cf22e4c5a046798e621adc5a083c10cf2248c1858abb126e2a9a398cb4107821cc41218ab508fe546a5c8c7cb2269248e0e18b908e6319e45a083c1172a070c11f873106162a9c55d8ab7142215f449196052cfe29b2398c23f03862a6c5538abb1422159c2be83270c9a1cc44328867214642943f8962f2d3d1cc6398973914da1b9c52c4b9596822e461218ab48cf32e445a0434d869a19e2403c34d100d217e1a6885e8b5b0d342d647ff869a1ffa002c34d000920061a688009727) (ReplayFast.packedGroup 6 0x25cb1d864515fe1b7c2c583170252468493186a51666101c58f86ff040246940e9816b0b5e1b8a599c58b2daa0c5c03380972c76468419981290d4a191457f86df0696498c89c86d501721adcb2884db163e116437f8201234a0f0c13e806b167e13cc27c96eb0b2a22e447595912de230ac5808b32985715d49c64b1f8dbe1c3c65b869b0c2e316257fc3330b0e0c5c8b187f90eee1df467696510c061b2c8d2816119dd1a962419343281a18546158cb718be1c3a322d6d5012e0cccb1d86d5062e0d2c8d0864500be06d46294645812e58ecb6a91a10b160c5cad083332c6e04a4963834b0b0e1b540338645268e5a2cb5d951f0dc6183430b940d09ee13cc2b786a509f211645bc4645862e58dc30a84db18da1ddc67186cb0b8b190c1bd456f87de4cbc0e043819e9204547c643478c160e0204bd6d5062e025c905860d068e101c8b196370dc6074c3224347812e183490580672daa0c5c2c583470e0215bc37181d303fa08042e2962706661b764ed831718811716b6a831703fa06e4623456f862e0cd4acd86cb0b8a190cb6b82d8868f276c18b86df19da1b7419a8ce703a60d2ca618cea812f56dc03396d5062e2bfc676809709b65a2c2b7808b19d2555caaa82d9068e1bfc1f281ff25c613ca1a3c3172aae1c3c34d869f068e161c09a826b129207ec17e8741051515be0338aff2daa33b42b787e98dfe311a2b7d6d50666161c09a810f0e2e019c57f858b062e555c16c809719da4e6c35b89db0e1e530c22c848303a60f0c371815f0c2e07fc02183f109f22c7c2ca88b92146286c503857706561fc204bd6d500ce2bfc67683170b16161419a959b0ff21b3c36585c505b21ddc301959302c21c3c0ff80970b0a15bc09a84e70fd133b618b86df0f920cd41a5822705b2074cacb4aff80ce5b5418b955719da4b146738aff0dfe198c34d8cef09b633a4b4596d5062e555c57f95a10b0e0ccc38b81352d76043c4b0803703e202141818ca309da0f7c6a68d67196233e49478d2499df0cd42e24cedadaa162c18b95a12aae33ac671968b062e161c1998717026a5aec0878b1d0006055c4044ce3866a1b2c67185c499d70c5c36f84870b0a0cd43fc898326f63192674c9390c2e32da673c3170dbe0cd41a58227036a339226dd0db0c2a136a672c1d32a1d338e466838698930cbc5c84c47acce035c0688da092c3311c4b08c48844f1b7ca258226927f50143ef4185830a24fc1814ce18faa0c0a613c51b184d337e005815718b925be0e7831712dd337646f93d3184924fe12b8187127d336e0c288de99a72b3424f8a72993f0a8464f47e98f921fa2667c5e12c4133361c1860f09e53326adb8a06985748346154c9da45e4b3c1444b318b0a54ea578cb31168a14d45784c91a4ee4b7c10c4c89892a10aa642c09b27ed31ee9839571281919762d9865c98e74f8c50c4c719dee03346f64c2f8252328c61740d98b2a500406c438f8a320e3a635d2c70389316e24a8786989f03dc9604c2fad4e13da274c15509d243125d2cba5149130ae63586dc81f303e491a4ba7892a1d025d2ca4b10de28da085c58702120f0c0854b798aba165445d90a5174a2de49f18c85159d2e96566849d18e6245a5bcc55d14c61a0c5d28ba70f2a2de2085d6b5194613b204cc10b0131306e1e185aa96a3292456285bd15992c760e09757221d2bfe0da8c8903fd25de02a85d511c10e1e0ac81c0828f07ec21280030ab1019eb6a83170112019c0e786610662250cb228b830b0e328c0a387a9070e46cc46f8b5111d304d43689336870f04a460d4147862e073c5c186610662328c2c39645028e23a409483871836252c3af896fa1de31c40fe48e98b0e0cc446f897702690e1e094896f09dd051e18b81cf0cc20cc46518587011233240948c1b09de1dc4a7a90dd28de32740fe800b02d5019eb6a83172aae019c29196d509d6051ca4082cf0f5e2cfc57f858b09160e1a275c3171609051e03396d5062e23a4033852309f25b5404483170b1613ac5aa9557059e0b4c61585bb0b5e051c9cd870d1922120a0a3c08b01ee56440a344ebadaa0c5c2759556828f2c741ac814689d7019c29196d50b160b3c169848918d20e1e04580f71c423d7c03d89ae80cf5b5418b955709d65ab4b6a8317059e0b4c617806716461a7c59f85470a8a583c39987ad09da074c1bd86170e0d019eb6a831709d630bca40858b182e121c03387ad0fc2151c2a28c5b09da313c98b4067adaa0c5c2758c2f059e5ab43e38b830f661ccc63d86d52c760ccc99c80672a3e16fc279837b070e0f0a63dc4eb2daa0c5c61787b30e66022436f94810b16121c60b8b8305a64f9416796ad2daa0c5c19989252672547c1bd86210706022c2878f12985f1d9c66944ebadaa0c5c27595568e2f006400586d508ad13ae2758ccd2daa252c32582cf062e2e0c044858b18f615bc2c383330e2e276c3838c2f0dc619a4af247178d1e1a6c3af860319421ecc3e587170ab20c0c0e88402985f276c38386e3185e16c464e4ccdadaa0b3c27583171706162c666863f0c661e9c18b85870666328466784f0999b0b4c1678317011231ec615ccb709061a8438386e30b62074c10081fd015605aa322d629040113aeb6a83172aae5b5418b83330b1613ac24380890dbe250424482d3059e2e0c32286d52c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe432241ab866246cc47488de831b051cb6a800f12860cc40e78067062e52440d589cb2cee05ac0c68cd916921d142c38419084e57920d5d6d5062e003c4a182cd2c6e073c198858b1946051ca488587035603044b7869f0d1e180c20187cb2a2506ae18b89432366237c0d781ab0fd251aa0a3c58b2daa019c007814703ee091418b83311286042c0f8829f05460f2c18242a3839e061c66c82a28797116418b858b03e2458c20381292902250c198913921ba1e0c47d82bf04aa1d1405590ef28de13cc27c95910b2a22ec8528a1718e6281214fc58b2daa019c007814703ee09140f883170662042c0e79669198202ac6a68ce083e304a42c3948112860cc40e7831705b21b7413594e50d2a1a9c0fd8c5528b607c43a28925092e13dc1c1852e848b250c19891b311be186499b95cc83ef051cb6a800f1286073c033831721c258dcb3b82cd031a0c5c0e78331194652042c381290e8a57bc3a181f1268e13dc2788c1307060f441e5837b0aba33044a086b7210e422483f879319a507c61fc830527d656c20c6c2cd062e073cb3b90e1066246cc46f8cdd0c3206acaf78ce506f5051eb6a800f062e0cc40a3810b031a305c2c5848702521912085c1cf2b46042a0c6c58b090e311a0a3c58b090e5b540078943062e051c060818d288206d4553418d801e5b542c58487028e04a460b8644828f0c5cb1b833112860b348d988df0c3206bc0d5898319ca1b642c2937b0939042e0e78ca9198501a63658cee801f051c00780672daa01a493183170666161ca4095b7026a5944087821924ee25246489567259e25843538417084a0bf41808559174e0a2a048c18d2736184c3834069828e003cb6a831706660d2c03486a10e2e07c4b1d8129021611f407a870b0e1e44e40fb8ca508ce143c0ce83d107ba10dc0488ae32c4d07deb268467141d042eb6a8333001e162c03381470e2e07c40948c7b0216162c297850f0339042eb6a8333001e162c03381470e2e07c4094963b2dbe03d429789988123035c6f38e151c62375c0488e0680d35b5418b83330696003c2c3814700ce1c5c0f8963b0252042c66080f503ee0914983925527b601a427b829f078655aa122cca500f2563c6de83d92616381c2548e2a83ef285411a8a028217162c08541f18b0e04d4659810f18f907b65fb8f88828f003c0fb814702d71a84b164147801e5b5418b83332c6e161c38b95a103ee136cb1d8cc10252019c1a1816b194607b40a38d4d03e20c0c61796a72875051e20b8429028d07c66a69661083e4a320f6c9db18360c0c0358c2e82d7520424e8cc10dbe1ad40b5855d05fa0f0c026805f00d601a42878b5103da07c40f796611872025a0f6c301032a077412286a503da106421381c10ab218f465046a58b2a22f44058393012e0f5ca9384f70e9a1e6c3cc85d10d4a034c76a88e11d251a9670a8e352862379a122d08521063fb482e86eb0489136e2c38135021e3094055815701020da407b804a893b1fe463287fa83ef5b5418b9637001e019c2c5858706660d2cad081f7093a1a844ed87070e16190c31b81b7194242f40ff449d8b16019c085c48918d2042a0fbc3172b420ccc38b963703ee1b7c26d968b0d42096c4ed964b2a3e0c0c37181d10c2e12aca0641f7862e0ccc38b85872c6e1fe43bb877d119a5a9c6328c552a3e592c67795bd0c860e1a0c5c08106d20fba0b5c3670d4e056432485f48217162c2978c42812f38ac0698ecc801f07dc08581290d4a5b5418b83330696025c033818b093a498c00781f702165b5403380970d4a04a40c5849d080e4f6c1c9833327b20c5c473963b234205acac880790e060f647188e351b12230470348e78e1a1c2c31a860329ca07c4b34449d862e0ccc1a596510e2e58ec8d0849d0e0e58948d2449d8d364e443c181fb05fa0f0c03482be831707dc045818a83ef042c35296d5062e0ccc1a5809703ee06ec0da870d1366017c04087172342314a0fbc6a52daa0c5cad09637012e4f64033818b0c9e5964386957b0ce21164b758b790a362b342bb8917093a164c18794528317162c5fc8483163d042e35296d5062e0ccc1a58587012e4f6403395b7026a043c0859651031607dc91592cf0116003c4b083e707ca05ac473823109db146c524416badd62bc428d816a83ef5b54033809703ed003e3e38b3f2af6564c39b826f0c6a003a0fbc31706660d2cadb96510b0e04d4087818b188e32cc57184ed27b207da276ccb32ae601e44d18703224a4c8470a8de71bae38c44698e0683ef15746648af10a1e1a0c50d410badaa0ccc2c38135021e56dc3528317012e4f6403395a11666193cb2c870d2af607dc1e783e50102042c2878d5c83ef116432783330b0e04d4adb8317196607dc0f881c1194644040c984ed09f22de2599d6d50b160c5c199834b012e2fe4241870d03762c7a3c1c77b0f06327a4bbcc5b09e51a96b6a831706660d2c04b858b090e305c8428b1f12ee58ec094926323421a924bbc587026a258478b810f2aaa00dc0dd81af036a021483f8fed1f8a0e4c4bb4b1f988e5984b1d91a095ff421476296d920fd1a960ca81bb035e06d460b820da10a3e7c762907f1fda3f1499885f9041a50d2322d66123b659320b5cc831435025e03396d5062e025cb1d864523422bfc0b5860d254e594a0b5d6d500ce) (ReplayFast.packedGroup 6 0x51cb22800f0b0e0cf42af857711ee2804167873b00f20a7c6fc4361801e28d400781470abe24c445c90a3145e15dc31a824106c22804313c1111395084eadb81110972084c313467f814e19fc76949a7869e162c00780b3134e029cb1849a7801e02cc2c586b1090e19168418ec5224219ec519434f88de0d3a24ec30d0492584a1a7c00f028e0cf40598645069e12742c581390a07198425289d6893b003c51a800f067a288c200c5770abe198425288f6869f191400780b3069e161c0a3855f093a0c64aab8401134e260428782370b2a22fc40e8503059a286a4d3d5570abe15dc2c988bf103a029c11b8503059a19b650b8427140d140e7629557067a594407b8e6b13c639dc0948cb3035e06d428189dc8c8b003c059834f0abe269c322866d13f222ec4f2859293f342949e080a71d460b4c11b8a188cdb051c4d3866d0cc2003c2af858b0aee164c45d90a5144228cc50f849f061e1adc4fac7d70ce21c2c383864b0905269e00789e50abe10045b58acb14ea109c5674401946a18d4200445d98c6269c201434f869e11744f2c5750aee2ac222ec58b02720c64b1b8407001e02cc22e89d781ee029c11b83591cd511762af858b02720c64b1b8407001e23da1a7c58b0272051c4e48111001e1174566851b069d11762af85770b2622e445d90a308ba2dac11b8a1913970b1c4eb49c985922e0c178954888bb003c203845c93671b44aff49ad814e2882122c6d10489269e0eb8220934705e49248dc4830b000c0c247eb95922bac531434f959e2ac41a78a348edb15dc3b687ea90fb3acc72f8e7f1d1a3b1c754860b0732066c43e467f8cfe4dc2490c0f71ed123de23786bf94022c5c50f4147828e1afc51f484588ee21140bb48b7a7c62952343c74d02221a1a446c5750d8f0c4441e46bf828e003c1168a26828f11bc0a3466d801e28d231ac51b1461170e1168a2e8627165445d90a52782292a0a3c1470626003c5208a1d26b2292a189c5c306265b54044800f0d7d170e29a800f124111ce51988f3143d117651990a514624f8c50f44018abe0d86518840114410c4e00796d50166161c22e836122aa458c35b88cd08e618d418944738b2a3fc445c85c311d615d41fb820b08a50d8623983610c6b02fc28645c38b0a3b3222ec5872daa0ccc00784f90b2a22e447585c322aa1fe435b84e124da02e422e89208b8713e4239c595001e248445c90a326fa1afa189c50d06c215d4189915504e722e435b827286c31434363851b159909ce475845c83db07b46fc422784e6100a0a3c50f08de089c0a3800f0b1602cc1b0898109063b121b0c1470b160d8400780b30b2a22e4851937d090616147624361828e162c0078483016619b476242458c6a1c320a3c46f2daa22dc29182270632157c199800f016611cc325964306c203dc4d185770b2622ec4308147148219b44468ecd095239aa0a3c55f0c96148c196948911ee1d3435b85c30f6609143998707028e128a4d1c0b31302258e2878ecc916f003c11396d50632157c45b85770b2622e48518963143a08dc5248a0326ca58dc51c49638abe15dc2c988b92146003c4aed37d124308b451448b7949a1afe1168a348cdb029c50e4585814e28a2239c0b30abe162c36f8487210a3b1423985770b26161452086bd148d11ce2398a4c8b0b22e4851855f26fa16f4555447388e6029c5ba44738d821afc1178b6684e719b4181422788de5b542c5800f0a1e0cd438b80b30b0a1fe43bb91550c2a458c18c87c7044e1b2c352806909465a9c4908303116e531493684e11d9a42342069042844f161419a87f922aa18548b1808906321f1c1138487241a19ac83b974721060c0c270932b04de09cc4fc8cd512f90e3e239838e8f07001c66f46c7865a1b1a189c55f0625016e02d878287f30a9c1fc4245848a4f9222ec45d185515462a88c1e853716e414d4949801e2ca2495c4fb125524d62ba89348963145425849418baa26b225cc32f09710df6280837c8efb0cac3be491f860e326a48bc31f1745240ea9c8902840b003c10248fb87924a02474c05f2455239e0e78dc4803f0cdc00f48e18656269a460c5ef2d0521f62e9887c9013174c4f247e98cc6258a00bc4fb002d1e0e305928a8efb04144e44743867a2572352c3bd063a0d8c21d85470fbe1a5c25189192a091a561858aa286c70c7421d87e086c31ceca1394790f661dc4251400586c60d840024645950a2a1c2bb8a2316d629ea24ec49d150d136e18e873f0fbd12765328a83084f146c200c577123d0fe61fc8b8b047a2d1a1fcc235045a2d721ecc22d16b10f2ea13873d06f5076620081d8854f090c119823916990a8e0df92e1038906160e78184853f558c64e4245a60e495415384f283ef00f41ba41ab8b0e5a620a3c3830c72051a0ccd6a71011063618b95a0828f1dc431040678c120662007d6d500ce003c0a3818d0356091435089db139602a419881cf062e2744061830313ea59420f8c9db298506aeb6a800f031a051c64989430662073c03383170b0e06ac05c812912de19c434f869b03e207dc30185570c6a0e0c182870d030e53bc22c82d909e609ac27c8aa7014203642ca88bb053e06a40d18fce853f2184b7596f1143652dc58041f79722539416c41f1828e5b540078943031a161c0d58129062e0cc4085858b0906)) (q (ReplayFast.packedGroup 6 0xb862828446852f52bc1628667214e54220c7c2cb02f2063c4b28dc5112256fa099c3f7257904762948d5c81230244b6a410d86720b14127951d0636547c28b9311020e043407e9133032a01e408e80eb274e0a0c3e9815f026652ba048c091052d0a7e08294a0852f051c14b80b3053e0ccc2378abb146a15cc5b58237159e129450d42ad959208f451a429f93020a7c18a8a35046e0b8214fcabb159a298c51a887f046e2b3c50d83192c6e29dc3c487591db10a5e237855f040a15cc282858f117223ac14b829f055a19845648a4d17322ac2156c333055a286c25287eb159d0ab6237855f162e298a14fc2970abe0814282846f0ae6163c45e8829062e0ab414f82e100f20484082824117b50a7e2af850508de15cc2c788bd105222e44528853118a2b3414f8a6314ee092408287592a160a649b49717099e134c07680ef05ca0ca489d854101471a2405180bb10290ab614b82ac85c3568450d42ad862e0a7cb1b8a1a853f090456442978abe0814282846f0ae6163c45e8829062e0ccc14b8b552c86286c03c8121020a29da14bc3330abe0814282846f0ae6163c45f881d1176227c18b81470b160a5c34f8b23167e555c294854512c60a7c13e827f03fe46947b480a11186278c7d0429f959a123c5dc8a62852f157c102850508de15cc2c788bd10522b3414b829f14ee04140c694a114350a7e1028acd080e0a5e567887f14c505163b093ac81230a5c23784010abe15dc28285911172428c9b5809101660ccc0a3829f135a288411b8a070632590c3c4814514e50a7e059855f0aee14142c888bb10c222e447590a306321f0cb1b829f014e08dc64a8ec51d9a245496c8d8900f6282c1f18a0f1da20fdc303938f104612441a6429f8abe0c64b1b8577080e1afa14bc46f0802157c2bb85050b2222e4851936b0122171c2008091052e141414f8b8305920bc417982ad146608dcb118a18855b19842bb8b6b08e50a7e2bb85050abe164445c90a3053e28cc5658237115a286435b93fb13950a7e2bb8b6b05c228c214bc505052e157c2bb85911172428c4ae42978aee28744578a4a812311bc20085770a0a157c2c688b921464dac47588bb052e024414f82ad089a29c2156c1cf062e3124b5282ad0d6e22b456282e715590ab68d9830512de061c5d6429f880202442bb85050abe163445c90a326d6140c2008091052e15dc282855f0b1a22e447590a311760a7c2de82e714810a7e2bb85050b1a22e485183170666291cab69737158a1d3425282c9142a2c5c52e824f09150a5e23784010aee14142af858d1172428c9b58091053e26fc53a85770abe163445c90a326d623ac45d8333052e29c4539867b0cc20ab24dfc55f0a0729c42de8a38853f15dc20085050abe163445c88eb214622ec0488333028e162c2818407053e0b240798671055a2b1c1738aae855b42942bb855f198e0b9c5758a5681e7101c0e783170666276c877896f03fa0c0c4aa937b11ce010496782ad01e6121c4be429f880e15dc282855f0b1a22e485183172c6e0a7c56389038482286214fc577052e297c5758ac4812311bc20085770a0a157c2c688b921464dac19981470b160a7c4b180911206275a048c3172aae2cfc34f85770a0a157c2c688b921464dac4eb8bd90a761eb43d789bf0122422c7b48ff1033e0d624ebc5050b161e242949093134f1d545394963862e555c59f869f16aa101cb1b85292ce203dc0e88f6906b201e47159441011a07fa14fc4010aee14142af858d1172428c9b58333028e258c14f8a75052e29cc5ec837d149d0a5e0e79395115a0b7435b8297044a19c44b7429f8aee14142af858d1172428c9b5829f0a7628e41188a06853f22e4851936b0abe0a7c5394963862e140c0e78c49128a1a6c3018557030e0c124a2c1cf062e276c4b7892d2aad140e5aa8577080214142af858d1176429445c90a3062e101cb1b8ba52ada08c450b44c38e424e9c91080eb2ba6280a200c333028e08140598ab9040a19e418c84c312c62c144a285030801258e3c48b951db1130e2378ec50cf20c64b1b84c31b124b6476696a50a362ada261c07914210a16162873b2a3a0a1428b87e32621113653582e78f860fdc35e90d7272e113426182e7103124c65f58755177d23de845928f2085171e53a8b6b1441122e14392c2884f1eec15c82b70c9a18cca8a429f8d0628e4ab68a6c828f5b540a3829f153e003c11e8a26828f051c14f84671531051e2138147053e324c55286610aba003c4e483310aee164c45d90a5144e29a452a849f0d6e122c55184a50b8d122e2ae858b062227d2213c1471926109c14f8aa4884f0a7c2bb848b06321574213855d080e58dc45bca550b8f2c5c506448b8aee0a7cb75848b080e109a245c48b1176429455088b71545109e550842714d1122e2c985950ac2309a1fdc721061a42fa14fc29f07f6122c60b43fb8b1655442c5829f0b8e121c00780b311ee02e476280a704e7157c5118a2907f609cc01048f78b8e162c243829f24da4d1c2708c428b8f0a7c245cc93028d0d3e1218a2e853f5cf41a78c17053d0d8608885c6853f0d3c2c5829f0272029c00780b3028e162c1b08ec50916148c4b1436186c208f456443618abe24c445c90a3046e08f42bb8ac5142a109c3138a70853f269c1a7858b0272003c1b08a350632) (q (ReplayFast.packedGroup 6 0x408a281c6dd17fe30d2245c61506f50d16183848b06890d462d790dd29e908060ff82010be20be43c642e18af6140a14bc2e1063a02dc1a886cf052d1de61de911c8e77213c08f47318a2a1e72322c64506f51b9e16f88108dbb14242858c0a8d8b0ffc01146bf8e664522352c33713450bde17b82fd04a625e21a8c3510d491ac62bc933e8d2b159c33d87292af242ea33fc48f18a119ae18e88ca8ccf18fc2ab4645866e05e416585172cdd181e31f85c78d361c3a2dec6db2931163624095c08b0b1494240929e8abf1cdc251444d889a0e221abc6cf06ad136e0e78331062e1f1c34f8917167e55944b786dd26f6583c4968c008917430c134427184e2583a232d03520e20ec470c444d90f60ef221dd70b100a25a21dec6172226088a173c31b05cd0b9631f837a852f4d1c172878a831b163cae588b881235b54010c0f30aba4d1c3a68021012215cc18981050abe22e2048c297040a259c0c640218122008453442e9866a2f6214bc02101e602440a383bd14fe0ba414b43bd81e616240488021028e157485780f70e9a0ef42b98313117222942c28a68877b08142458ab9016639aa14bca5514d229ec0828bfb2826431a142cc17165900860798091050a0a5c01082e1153e090c53d42e1877a02dc9a386cf0ef21b6c25184da80431f2418e94af00420b049a3866b0efe1b6c21d84db0bda542214bc0f3296202440a3858b0a1e14a407b8f69050f03c452a4285adaa03cc048828505820c54b1b8507141a08dc513428581e652c40a380910b7a19e2079c091154a0b8414280f30122051c53f82091796090c5dd42098a0a15dc1958761028a14cca4540f3852e0824282828501e60b840488339089a0c7412782c514f615741438b2713ed11362bb809114f62a7c52a83072c0a1af454c4209850a0b840488a9f0aba0c4c45c90a315421d5410490d717c10a5e14282e10122051c60e8be3176a119460a4285828e02441708285052e157418988b921464dac5344297983a2f241958bb50a1e4e6435e8c14850b163407982e106321f1c2bb8091153e11342ae83131172428c33985c7050a1cec14b94788b8f157451f964508ee22da226c091153e141455084770eaa165445c90a321ae2a62079d6eb028e02441708679062622ec28280f31546429454f844d14f503ce0a380910cf20c4c45c90a326d629a404882e1028e19e45518091062622ec85288b9214615dc54f867302ee171c16480f3144e1b9c51f40f3a14a024454f8177028e162c5138477147e03cc3388a55061e44122e3c5bd058257cc51f444d864e5a7c3759398828b4dac082814485c315742268091028e0b8454d8aa50a0a0c4c19389f7118a1d543b0886d154229a4b9c8a55095b54e425642e18d2a2a6c1708aa4889b1574226858d0a0a024418988bd1052171c3038a7b06660c64b218a55181a28322e3c44d0122171c303c96714f5171e2c6850501222a9455188f314a91136048858d089a29ec18988b921460244552936b080e29a22dfc1d50045113655083131176227c2268a548b7b2a84551887f14a916360a380911535161608290b882670ef459e8b3f2d5a2f442a281328abf229485c42e5816e1b2ca47934706821f24389871b167e0c0c0ed94c505c9141e18b959a8a0704143b090b8895b0c7439d9479058a093c34b868b2a06145c39844918a2e1ed2237c72f2d250c4e2b9894684e70b0cac6406d868201b2099c7330fea1b3c1bd40a3863652ba048d73d2daa02440a380a304e60c4c18c80b308de157c2c584911d8a352c6a48ab90b0a15cc2828132892302dc24386ff2d561bd2189c6790ae61414248948f06251246059846f0b16121c358867f0c890c4e2af846f0b1e22e447580b70d6e12441168312892328a45d78a1c88db08f45af42738122028c0c6850508de051c2c580b30a5241dc7668487014e1614139948f017e287219dc817265a076c172d4d324d906360a3858b157202cc28780ef8a523b32036c06d24d9028e05196d481db041436240a3840a1414048858908de162c18b80a3268e03b4b56915f0dea141c24387df0f4241da076c021268e18541028505028e162c2949077090e0c5cacd8b3f12c6472a051c2050a0a02442c4846f0b160634a478487014642bc4a187a920ed028e18b8091031a249c1238147291e073ca988207040a0d0425680a3102e4d1a051c55f0a0a11bc2b9858f117a20a445d90a51172229442988c509220cec1fb846d159629d45308105053e542c3ac9369053203bc07684d305ca028a256c55f040a141423785730b1e22ec20396350676240c45d90a52cae12961208a0488db15ccb2b846d14be293c16e89e882c30c5c0b082c12569063618b855f040a141423785730b1e22f441488b911d602442c4814722aa566c9a386b7094a02e4b1d964f2342063433a87a924c6025a252d34724da03f415594d311860484057957e831b157c102850508de15cc2c788bd105222ec85282050a0a12440c68b87141e0a7c5354491955e2ab49f18a56891703c452c433ba14a2b1c52e93e3158905860aa87c9063652bc0e8833b049e547c0b0815f0db61f8ca5f8bab24d911ce2948f68889b1cb4b4944018c2a205a141c24f0586055414195e324410d3618d81cf095a553a142c24f067216fc0e8831b2a3e0a12173c155154d) (ReplayFast.packedGroup 6 0x23d412e80170446051c1b483152aca143420384490aba143c17485750b2222f441484df0dfa10dc01b8c4689bf137c83b8ff111ee3c6a26fc0fd09be5a441f7444988b211f4045850f0b1614bc1098e2b033a06a489e908a81df119c174402f8b160814017814701662ae45c980ee805f0814b6a825d002e00bc2868ada805f097400b96d5005e14341028cc104fa090411b8a2e886b086ca8694ec84fb143c2ca88bb214a286450b95d91401084e2ae84ec805f5b5418a825d002e15b401782130fc24f7c286873f0e6e1a441bd812904fa1124666838306c70fcc64b95d084fb5b54102802f0426097400b856d062a1f84094873f27be1a4439b837b0a1a161c2c5852f0706330413e83dd07d24a8427b8553086a09ecb26427d8ada0c543f0873f27be1a4439b837b04ba005c109858b0a5e0e0c1c987c70252143419e836304fe09bc13e93e106061d1410b836907de57ac57f436384ba57cc00b42138ada149c3e3858b27be1a441b182130a5e11266348c428427097400b850d067a573408782130706112431794da8893097400b833d2b9a135c20f8960805f097400b96d50f8e084c2b68527062a161c2c5802f0a6a12243f093df0e7e1cdc348841706f615641c1848d0a1e356c78d8d5920c60ba422485750aba4ada317d2a9226e088a29ac25d002e0cf401795cd2daa1f1c2b6831509ae105c8a9402f8b16097400b84890726030cb6a87c7042615b42938587080a14d428793df0d221084214812906c6410c7668fa10cda17dc1c1802f2116418c31794568cdb3334892897709dd14d62c5825d002e12243e3856d062a161c19e83d707ca1f849ef8417085257943a2834b04fe09f4025450d862a24ba174cab10aba0ba2276c66d1435130e10f90df21ba185c35644b99e36418c2219076878311dc564433b8b6616bc3c741c78ca2071a196c1610cf10ba65568a6b0a1a1a0a0b6ca2102da28c2166c6990e1d0b06989837a85531c2c38686330879043618a810c850731ac3864161ae7e0242086c2cd2b35025e18e952e802f025c51b96d50552025c0b080f3002e2bdc18a82c11292141419688bb117a227c4148505149a292c10485611472043414142c18a1e0ba20b0c0912daa0aa404b80170b1242bc3b58333059e45548af87c902c219d462a8fb505fa3234339879a82c3162c00b80890b12050c276401782c2005a141c2831405005e160801714910cb64488594802f29345238a4308ee1d5400b8a408583130c3e38333149a29242ae816d14720b0425c833b2b6d058601085890b16050c26183c10ae6141429a86c70ac20c4c45c88bb114a227c524848f0cfe0cb4075816114711b1e2c48143149514d62c584ed8782141417444c3801e13b4174ca4b148e211450e42a98552025cb6a8a370b1602441748315052e16248aa86cf268e0d0426183c1102e2cbc35085070582472c52585050ae6162c294908d21221f4441e8a488987003c5258a491482223450e42a9812e14d451b80f32e7e292c2c5973f12060f044b386c70ac20c4c45e88290a0a0c545268a4904121d5451c82a9049e0b042614903ae7e259c525800f0d8f279450e86c714911e6eaa18a028a6b025cb9e8a3a81b3079c06c425b8e3a096a04bc0970a6a08d452e4535812e14d4487820501225b54a4089170a0a003c2c493470e9a2474481879b14bd245e42783128f37024435085050b1622f4405879b0c461c3c23e852d20c6295c1bc8a5292070c5cacd91550cea252c9e487a90f4e022c9cd89032b2201ec57a491594c2287c4c98a5c921f025c1168a1e8a6b025c531853514ad240e275974a90f711dc43d46318c624b54aac4687837e0504b5b45c38a4632b21a9c52306a502c651480b1155d0cb60828759099d025e19693472daa025c17483150a0e568492a8205001e170a229c467017e114a2e1c5050b1614a47f8820b1e361b54b1d812924c603d44cc4097812e024219dd6d124a5025e04b82350b85025e04b80b70d960c543e4824f058258dc25c932d0d0d025e05b86cb268e1854174831506761ddc48c843d2aae0b34445808b0b1614bc2878cb52426025a445c47d29f50cee30a834106751a1e93681db00125772339d26329b118d64988b9687b34df4339432dae7a0f64196863501225cfc4814635865a0f64048856d2b8a5cfc29a850d0a6a33045558c090b290f665438091065a2bdc28783d9111629fa1ecc00f0a6a0f62196c32d0d0e18d2445c5350aba5cdc3aa8be68d0f14d453e4635950e0cb64b38915065a003c31a432d865a19e231ac68726fa243c44584670b2a08b431a46878a1a2abc556856102da5cdc3438a6a865b1414196937d121e222c2338594865b0cb448b83130ac22aba48bc8b921464e5455646738ce62aaa48ac09112062ac448a800f0d4219e42828467017e08c450d95350142036403a807b1656193c54b49158aea28d456686c7159d240e11a8ac891971d645ef48c98f222cd43ac8b52916f30843ac8bce852f232414b48af83a2493a448c47708ce2e6a43dc4671761213e2b08a609047162c2948c42903b00dc8e04815946a4dac51047f59bda37c41d58de88f3b1f7c3ce47eb85e24a1a3efc7df193211923efc3a9076a0edc70047d39c325b941d18e088f3b5ccc70b478da9f25caa3bfcdf51e8604547c246dd93d6)))) (q (q (ReplayFast.packedGroup 6 0x15b418c96c101e21574495848f09f62392010d6d5053602c40078089004219840a14089977a050a010c08901620a6c2c481cf062e0cd43e480210cea42bc05b89432d6a1e9c10d810b2b222812010c29b011202c400786790ae6008443d8317124e091c103884f0b2622e445e88531016298452e8a5f14ae05dc527875926d25b240c682dd032105deb1a84a482870c5c49381cf2a621f249a382a5128502c6172802f011200840588143143e24d452b4143805e2972058c02f14c102262c4808902860242044c58904ba0a6c103802103520224a5890af016e19e43a686b70a0a02c418b892712864d2c4c68c04816333042828595117642942b980b1065205dc51043298a0a165445c88a50ae60414b03818c835306a42c78204835300840d4867922c60844565851b198229d451985951176212424e41a98ae60ca40d4887f132628c2194cac710fe2b1214dc29b05cb149c048429b802e084400b87d1053619e40448acb01ee1ad4078872d1ee10a6e2c48017004214140d48a4b0a6652c4857859514ea1d3445c82490652041440841a9907a2b2a010c1610be21bd431f948f296202dc35b93470e9a0224422829b005e19e414f82e50a0e0c5c34d8607131a1e8c2499615004214144a590632116410c1cc81a914150b961a1802105ca29042e78a3908ce15840c645f182c2523c00b93470e9a17c410285f5146208b452445f591e2292c1168a328be3523c00b858f907a1b1c565449185961242269c4c717290a66b5896b4831b041428285730b1e063445c88bd01760a62267c48709123154a54449383fa07fc2fa81d10086108c05742e5846208b4500429fa91e52c446686f50c7e16248af80b70d964d1c30a82d3109a575c0e2814105ca2c6c3dd87bd0be2197a14cc853114a20a414c84cf09a60a7c090849300ee1a22385cfef1fb60ecc6f042cd8c860b32172c70b0e1e1b2c1724817902e2fd43ac8bc088df2284237488b85e653d20c6c5730319216e42c885b101a22a4ae44845923a4d1a263c4c7159a1d6453b483d8ae625ec2ae872d24a25a4a411c33506322c8c34f8b3f0a8a24fc4c745758c0e1bd2229c57508a518c60ca86308c6b1f9c31a427185fa09c233fc5650cfd05162bd8144902f12ec4984435886a4f6a3efc69911151e0e27c87de88df1594237415f82be1e0a402c6fd17011fb6287960889b75cfc26d429b8b5e0a6a3e8c25d002d096e073825a841b02a44574197832e08323cdc337180d1e5e3e588dc8f1f5c047e2476b935a29a236bc6d703ce2e2236bc89d1f911b1e4f6892a8d230eb47094673a75e29d2336cab113fa2ab231ec61b248918be7ce9075097e416a2e7ca4b0a4e28ea2dfca8726d6299229aca6326d6293a299c477158d13b62338a5689bf010c9d244c78ec2269a0bbca7502ee29c2058ccc101622aaa261c23f04722b6225cc23f0472280222bd0010992404a0d4c19f03523fc4aae8e2a889329c43418ac48877165c36c44078eaa2c220cbc197098d0cb620c841f0e090c5633d8b2485d35c2c21d88050b9e1e5a167d0771f3e12fc82e428ba2364912142c3a120bd09fe7148dc90992382a13ec7ab051109ae84b906909923e8a036c23915bd00be017806d059e5b52077c223043e1834356406d84ba005c19e858b2b7604e2017c091005e097400b806d291e162c09c8407067a0c541a5850d04ba03bc00b411d88fa091421e888b156903be28284bb0b1614a407784bb0f1211f4224844d0239084e2df95ec83af075c112419d9f321324828407382f601fc039406d84ba005c036850d2da9047625d858b023905a631e864906f504b688184c304450476b74852d1f42418c264909280db5b5401784bb04ba005c19e831500da04c408e9155268e085c36b8816823b0c5412e8017067a01b41a5812d039e07c413581fb04ba005c0e780c3018200bc25d833d0b16141404880ab023a1fb2096c12d00da04a42038213005d051e3aa88c8825b00bc25d84070f120c5412e8017067a01b4094834b198212ec287858b0a5202442b687e104fe051a036c31504ba005c19e834b080e00bc25d812d0f9216248aa934724da01b436b874d29c203f4461954f239605a414580eb0a0a047c2b988251052229445e84cf0a661642096c09104ba005c19e8315069604b40e781f10d4e53944bc412d825a101c017819d042712ec3c4858b0a52143c660909320ee3e8413e84890992418c88183cd079e56420cec4bb24b6534c46180ad196504b601784bb0b1614a42878285005e12ec287858b0a52101c3c4831522a604b4660909320ee3e842648489299a418c1e7971c828f162c8498f6920ee3e842648489022a3112096c3150f8e15b43f09153005e12ec0968907082e3304411406d85fa093c036402fadaa00bc19696d5005e097400b8315291e162cab2850d080e143c1748457025206740a3852f08ce41da0a3c02f04ba005cb6a948f062a051cab2850d080e115c094819d01860ba4287824511ea12e410980ef81de41da109c3e908ce329410944b9867a1c34387821729ca10f20cec50f028e162c22c847d042614bc045819d29de54a222bd6d5005e097400b948f028e0c54203850d2aca0ba4287833d0b16573408795ed03aa115c22484df0a5e1de425c44df84ba005c0a383152aca14342038449048a) (ReplayFast.packedGroup 6 0x3a22156cfc5236e45e48b9882f0dc20b3c0b88feb095e3cc20abc157010209820a0c8e702f20b2c328814112c907d6020966d04ae239c15681f50c1a333c4b2865283eb010412b966d04aa0ab44738179062607d4a4e89c0862701040ff815904ae59b412a82ad039e431447383370626568c042431382f2071416580c10e8a1f8c3f5830581ee0262156c2ad11ce59b4020825704aa0bc40e790c503ba055c0ff8179231a17840e08141059600e42f585cd197e00949a18195051e445c094816d0cf20a9418243119eaa12bc83243059f8a45cc41786e1060a0c4c8ff83111fb10c4e7c99053239a3f82188d1ff07323f9a182c5010a5626bc7ac42cf9f1a3f6402d902684c309840ff42ad84ae121204cc615258202643a8878485373d247ad83991ea1095e02081cf218a59b44738179066e1334a4886cd03e6155c3228b91062e0a6c37f81f50dfa03040e0949d18c6095c9a18085007a0ab415282cf182229e2152c2e5054a2a22172c46b08c22a2a167c209025204e409887eb13561dec2d08679138a0b3c230866c855b2954529846b1821095e0e0949d04ae020401187e3093203dc074429b91ce030402081ff02ae59b40f9855704ae05e414d81b70fc646ea14dc04103fe055c19b81cf2cda07cc2ab8b91062e524410488e70e1e318c3a284990e4604e20f9c69b2cf10106473966d00820c5c18d81f302f25abc0e081bd05360ab41728243158d0b964cd824314b90ab616586230d6e2a145408a7b14a22a0c2b3867b08e217cc437429bacda133402081f3062e239c04986b7017205e48d0944100860704380864f26860a6c1568a7885370a6c19382ad1516569c54442ad8dee11ac152c46315310a6e5588aa5152e116c37b404191ce024c0e7829b02ee07f402080ae82ef1a6c0bb429bacda239c0bc81cf012625549bd91a1288216ac0ab8261a31a17840e04255839e592486742118aae1ab4112420f8bc24632104c7cb0f9a0dea102ceef268d071e2b588b283530cfc9a2418d85de4b6a0c4cbf32a4243120c3c9e103ca079c73d416d867e2cc43c08b20811302242368bee82c30034a7b40f38f3a1e0c0798465075a4102079c3b92e29036600686b50db902d60068b10815331c406880d71b210246394872d15f50226121823916e100be27f9483230219fa010c00d0311005e0068bd2802b083c006c02f0019003e0e7831b069a25ac0fd400d812215dc00a800f2daa00340108a1f01e605844278a610622005c52c80890b2622ec45f90a51106295c3eb86712bb2297c4e49161149e294c24f851901b21adc22587070c460e3a044c00d09d9005e0068015143e003c04880170412293c044818f046e2812044c00d2daa003c0b08a61002a213c18988bb214a287caec8a5e802b0034b6a800f002e08140108a6301e608243508077149d003e00785610f9e02442bb800d002e008452e891508ee08142c984fb1172428c29a824314a203cc04483050d6e09043b68c0f1409003e0068a61001a297400a800f01510056010800d01e602442bb855d14ba11dc2c988b92146005c52c85352daa0054054c23d143d0246006802114c50036287800c8113073c18b8c49030e315403bc9db015100563e386a901510036006855d002a15dc2c888bb214a01dc339855d0aee164445c90a326d606341028683049222f441488bb109223cc5198acb01e20c34ae981232a8e098450c8075152a052416981c680ef00340448679040a157400a80b50aee164445e880b105222ec44f88b921460244202801711e62a1407880772ba62b2c1b08a18811300342ae8015016a0222054c337039e0c5c8778303015602a412a874519b6008a044c55d0aee164445e882911722294851801711e6123c54280f12ba606a44e593b723d90056006802104222b3a006c55d2daa0c64048973f011215dc2c888bd105222ec424800d002a08142b6801701e2574c0b696450fc2281c1fd8a0082db05b411e8448802b00542b68021125622e445d90a3113e16fc18c855d053500362ae800d011215dc2c888b9117622f4851889f1052202cb6a96a501ee024420282050aee005c07895d3054a01dc3138a1680ef03c4ae98577002e1cc439684b12a8e047c09187990bf603f403b9705139608f450042a58b1611ca006d6d5012212ec18c973f01ee15b43e38017054a003416493df0fc21dcc0c382bb2bb6105c6609014854b12ec2c5852918090a6eb60969281135cf40488089040a0084543973f00420ab2044c7cf0042022454341a98d8e28620c8c33d0fc6061c86a87d5057d036603d846701b1061625982ba82ef073c19b8b910aae02c60e78337172243940c381850c0607f200bc1770162005c1088a4a82ef05dc01080f301620584a408a47047a28720bbc017032215dc0bb80b1147506460588021149905deb2d89f110d502d618384468163143c05a819102c202c400b85770aba05dc2c84191816215dc4bd88b921460f6205ac0b1016a005a0c6c8c510da596c1088a8482ef22e4851937d04222aba0a1d1230e1102d62bb897b11722314851886d26fa596c53e40b1802e0844b6a802101e602c4b9f8ace8163008456780172daa00841e080b5004222e445d88eb016215045648ab10d82114a058c319004203cc2b680f10aba227c28796c10969022601080f3159e)) (q (ReplayFast.packedGroup 6 0x118420843bd877a49c2096c28b0259140e2818f05072a3c32281c3ab073e3c02142c5030a0a0a142878e0a8cc31d544654147828e2cd2048c0910cc22d0a336d11b223913b627683ab073e3e2a331c72d159519863e780910e5e2be2053c0a7051d197e2998a888c8b191408d81171afd191672881191af918d666b88548c4f198ca1086e28beb29943ab8a868be714cc53d45f181e229422e7ca9514f2271c54b45938b263d1c7aa83af1ea5164e2c98f61072e3d322c9c3a30b2517161b696e3102516fe7638ea907323aca2d5c1190776046c793459588e214cc72e459387323d2a2c8c6370b89163e2c7859120fa0e548234591873e0e6481e458fa0b640bc1d590668b17419482c83ab205915de0ca89228ae714cc143456d8222322a2b2c64d0115158603d8deb1bde0e5c6f4455d845a00722a0d67b07b114d69e58c4c8a67029c00e4171845a05c2294c2c30d91149e2bf85210b91146e7d18e2d022a3daa28ccf7f1bda046480545118a4a0fca287c505073e388a282c503050a0ed41ce8e0c850b0ee41db82848a071f4cb7283bb074a414a27fc3d324f913ee4de9006896b12d44dc86f30d5513b67cd8f95072a3e3a267cdab1b5e0eac6d944078eb2101a266c7b709961ef225ac9b9096a0eb41ca8e0c896b38041d0902a89671ca456341d38b020be40e781d318c24d12258c0f114b912961938910890f15ac4674479a61249b48a3806f24d252fa1e3c2d10f7503be0d980ee869f18d440b8bec8623149423d85c8861304a4112401d803a11e451a8311026e288c1938307061228ac4fe8a31069e13e429283c6869f00741848a2b04ba03dc07885011ed10c2618881371446160c1848a33094a1724243834e894b0074188813714460c1c23c8a35064e13e428f83c7878e2892243c01d062203c412e80f70b06525c2408a27144a144c1af807b1e9639046d84309803a0c4409b8a2308f2271c51a42e18e5215949e2401d88f228d42528a2305c20c9c00e90ad146500761888479146a12945118a29048628bc1708a1f0b061f1c2b5831d0fc2025c87c87210e7e1cdc51386710d16128c3ca8a1d0aae12e431b89b30e1a03042408403144a1564288848d00390b861848a2b062228c4243858314520b84513847f292e1494512807b08c60de44e642e194520c2451583111462121c23082e10a4a1204280907685c328a4230830914560c445188a250a12101450f82e106be0b14b7f8bc486130c445188487094a288c23c8a35143e4b945198309064e160c2a185211442525caa08a2710ca219c2b390a3214a54f4b4f87210ce228a42be93b10fe21d3435b88552a4a28940459748890f129424342e1944211e451a88151216229c17044a5826e0c4224fd35f0dce23ba23cc311026e11e4243ca2f0486288a23cc31103865c0a23bd3470eca02dc30a8bd50de907b609481ec88e708242ac446d9fca3de42648ff48877445c21d431393022a920b8c231062505b60b6879502e111ae18b952c88cf17942f5870e88cb380c70d83951c1d116e1d6839b1fc10f86178957481b70f8406d4453835e03fa00ec3f70ac60d7c22d801c801b0034281444b801a27aa224c00d1131111e0068b4a87f7003456043e5801a308a1ecc00d14dd0f060068bd6871f00345594355801a2d921a6c00d16dd0ca60068aec8627003456e4311801a28b2182c00d15850b3e0068a8e855b00344a7428f801a2a72130c00d14b5095e0068abe84ab0034509422f801a2cea115c00d08f1083e0068aa883eb00345224171801a2e720b6c00d1859055e0068c3a82831054460409982ae29dc04c8a65028229d4193830b10d1055e006809914ca29bc11981571472070c53841578132090c5324141813229940a08a71121629ac0ab960d14ed055e006814114e229bc1bf8a6502ae28e419f893b047628820abc00d14de0504538856b045e1c945104141828202645324141801a29bc9ce823914410266006813714dd016e037806107dd01060d281a318cd00b60ee819502f2239cb36804104ae09540fa839302ae00b402d8171013207fc0e08cbf231a17a41f283db079e16cc267820f231a173465f91170bd2198c1788207051e05b433c8141045609848ce89a5105e142c44b945f1e5612bc7e542618a023fc2115c22b134a3f8c79781171ee908ae2859062828305041158311205508ae8ce882f04c212fc1158f2684c34104a2f8fc6845712fc2548f8e82833cd47bb81171fdd02660fa805b11ce59b40bc804104ae055c12a814102b2083c3f580990e89083e06087e282e359b40bc804104ae07d412a814105e20cdc667820f03fe06dc8dd82b706aa04448ab405b91ce59b4631804104ae095417a817903ea055c0168745090e0384391402d82f259b4020825703ea055c12a8141039e431447380c10e8a1f8c3f5802d04c20564182402dacda010412b825502f207d40ab88e701821f8c3f5861505e2526c1c981cf218a06540ee8207051e06ec0da81ff0cc646342f491170b9a17ac0b6891d01ee05c4016903520f612bc7ad402d845645e48b9882f106a21d402d8311005a4674747405b9f1e3f7402d902a845703547404171855a08ac7dd82cf062605c441c887322ba3a12189c0d51cf10b3e7de85fd1f5508ae8bc9173106a20c443a88d1045617fc2fe8fdf22ba) (q (ReplayFast.packedGroup 6 0x22c32687bb22b61ef45b493f8845b08043e78181015e4b9407b85a50ad611dc23f939d0166120411487bb06764e041b682e9135e197c72b42298c9a2b42100c045107608b43e78181015e4e7497282010a4a022c114827301ee0a644d7807b0fe909ce3e78181015e4e7411680b3040208a429292e501ee09cc29a856b026e011431987ab0f4a128c3f0966b05e61d0c56842738f9e060405780450a0a4a62116c0450d3a09cc38242298f9e06040578525008a0db4b7195af253108063e7818113aa02ba0c8c22d053506163f58184830308042b582290d2e1a2c28b869f0d3a12b40228583067203dc05981810c961c0c319864d227e169c25185350f561ec4b35966f12be1f84a8a82f30e8506061148201026e1a7c0c082cb15a20604165820104521a7434f80b3095a03dc34b868b0a2e011438689cf13b214d40c885a50f65064611486970d16145c02287c70e661f6c251879b03aa06420c0c20104521a7434f84ad0d2e1a2c28b87bb0f6a1494290873309460a540c08686852b5b8c3da87bb27960a5214cc0b31cae36a47a08f390766197a14ac08b016603dc14a83591cae36a403d865e852b02cc03c8577162a360488a89ff0cbd0806114869f0d3a12b41004229ad4a08a409c42738c6618fc02287dd2a5e1ccc17982c084530114383856b253243e43d687ab0f3e0bc417782f305720c24213420182fe03dc05980a71cd501163e7804504e602ba0bfc0f104c105ee3c694ca808b05fc2b5929f008a1bf43d59298808b14940bf8527273a4b9410087dd01ee011493c817b135e197c059808b1afa035c72e417b808a149410087dd25325b8c0bf8228808b080429287dd25325b8c3458697008a05fc293939d09220a64226817b096a23f40eb8a7f0166041415289f30f52163c264876b1d6108b61168f55072a3d32116c39f0459075e276829482f71494100929902fe149c14c844d0d2e155c368868b092215ac3f082f305de1f74b7192e501ee01149ce87c7135e299c186817b043e0b7cb5782ac82f74b1c0bd82cf29a6044c2c181d7135659aa167cf2301a23b6a14cc20125321a5c34584910ad61f8417782f10a4a1f74b7192e501ee01140bf8527273a0a6416784b5135e0c3416f86190cae1afc37142df896a06540e086872d6e1ea446182df01ae3c8a186ca67020a29fa16fcdad1b46369c45a8dba859f44548c581c1000e5ada14cc20125321a5c345849105310ab653f865f11fa041472842998a4a32e40bf85270ad608043f082ef11fa160c09a42959f363e341cc8f92845b0eac7a3420182fe149c29287330e7249e43d78201273a4b944b8870f07161a74b7186870c6208a4574822d15a908a604584b482ff1bfc3e7817f015e4e7411493e704025c0a0bfc2290e661ce410086ff28f21c043e396a504e615ac23f939d090243e42cf836d05e20bbc32f8299052a2b4416587bb27f21dd428b817f0cd20ba4042800b279e1bea14ac52105290a6693c93432b6d0a562cc87a10f5e0adc15c838b0cd2241a139d6a5027108a637f9747253204e2100c7390d45028e0518a95059e04dc53c824304722a449ce8a248147028c53c8137059d07f6394849f0f31028e10080a3152e0b3c0e181fc8147028c3e790b1094a15f454540a3840208a453382cf01460cf43ab8a930a421d343e790b1151624dc35b8239144a439488491132d3908a605187cf046628f4114823f141508a608883390fce0d0c0bc82730529028e1148a9705322a245458795147a099c54683430f9e0a540e780530af61f3c85880a314ce1d84252429984862a44133822906861f3c1198a3d13a20a562e78a5284cf08e400e4229859e07f40e18201846628f20fec243152107ae094898283af100c33481d683d307a40948c4683d306bc0459273227a325c22941e18106022c03283ea8397066c0a881e91066236c11441c9a0123ffc1ca901482970f643c88021060a09840a5832b0392083c2be87ef2c361cac05741c98042098418780ae82db01ac948416194ba1cb43978c3c82af095411881f482970f6412b8757060901060e78331062e05240fe8aa708d620149bd89552bda5abc020830318ba1d8a099c6070aae323a093c3e502da055a092c09d060502d60b080b4814f14cc0538354815f02bc09c411f8ec214c416f84a4815f02bc1fd410385320c0a057c021002a040c1ec82610492083c13080f109b607d4b9f828f0632555c591854501ee2cfc390869f08c202fc057889510365a3c18280b7119a04cc411806905b208043218159014258740e040af83ea02fc19988291096099c0a481fd03fe074405794412c76362c09a807901fa095408f853b0a2a095a081c01d07b2098400a973f014e092400a973f06321f1c199828f0166040c0e481cb060607d412d820f08c20fdc0f0812527be1f843cb868b0d2e4ce44bc801902624d52092c30d0ab6104c07893cd1111040e1868249020619c4ba3872101ee03c463b826518f2211c9b1812482070ab41868319024e08dc11681eb04aa07d40a59645291e095c18287570206211c24e4127ae7e0a3c18682491082210c431820f296e08b429b8539024b07d442e948f06560c12081c32b0f860924851885310ba42ac14a853f024a049c08187f310022082339c9252671143e17e95f88a0b1eac382441187ee) (ReplayFast.packedGroup 6 0x3efa0a6c1c90b0602d423f8137067a0b6c0b986370c86082400681c305ae025c174839301860ab4027830d06e6009433b95cf036e06c48e4825d032a081c0c88fc506121e3c0a6882f0dc24d340698e8a861b322421e43099bbe36149a681e3195620e20c8c0b5039211fc09b82db02e6190c1c982e9001a070c2c182d7012e030c156804f23fa06dc0d891c9032a0c241d082071bce4d3441c88311b7a375c12f8e36809f0b6c31b8643036e06c48e482d704ba0cf433b81950182081c1848191009e0d5418683a11b9e376c2ee934d107220c40a991e5004a02b46c1430d9bfa3f14b9a8fd90bba0c321aac5db072a0e6c7e28ddf006a0c36a68934c809f47240c8820904ba0cf481885db009e116c1d680291f8a054c41786e100a212bc82b8bfd1ea1013e2ed820904ba0cf46ee8dd1006a054c41786e1095e36b4912932d0d5a3844250860509c2013a184d5e70e821c5409484f683230c240c88e05074240ea184d0590d2240b20ebce0501ae40ea0c8c3950736387a0b9c33d0726003406181c908fe0ab405a813705ae0b6c33b8195040e0c24368821b042e09d40e0881d010a48d401e8191086e0d6c21e94e5025209e40eb81730b160c341ca839920f50c3681d839f208905ce12f882f0dc212bc7ef805902e64d342ff902a8613072423f870c85d325640e4c0af00421f3c1c981c8859f008416b41c98fda14bc35a80f7089605fc7b240b5859e00340618393016a448c88982a3011502d605a82cf001a030c1c98085007a072216fcea101aa404a167c0b5001a0b3c6fc901507424022167c0c307260ab69a191230e19037606b80d31d31032e80980d71bed02d623f80af0f9e012601080d8801b032c1c98049026e5cfca478679089a005c3c4820f072614b41bc800d20c101260658393089a0cf402480b505ae19dc010858308fe04d4a6988c3015a45c44c140b581960e4c19e81390b0611fc09a88fd015101261c9808b05b602a423f852d0ac202d42118421009207fa065c33d2b9a0ab423f80dd021e0e4c054922701950b0606880d51c85037606e82d7057304dc156d48f02b7052c12b40dd855a0cf4ae6810f07261de433b802108fe025c19e95cd021e0e4c06e82c10109037619e80210ad257344c1815b015a0ffc0ea821f227a07a406e84d682b7056c15c42c1806e00f40dd82c1019203447588ebd07323a9a160c5031e063c241cc8f148573260c0218287227a088c4a882b9019a035c5f48f028573119415c8d951b2e0e546c942b981a23f146fe8e0911a6377a156c2ad05b60b6409b8020855b0cf4ae695f5039e0bcc156847f2aca02d2156c393011602a2108c73d0e6a084203ec07d01450a161f9828501450a6e03792908533005c8124201864e080214ac559013604d2143c3ef096a028a139c35f014507f628a81fc840315ec3aa850b26d9076624786b083971a844cb41818a42006c63a409d86da0dcc26f94968097151c2a640458afe0efa00dc7cf030202bc09b801b0f9e0604057856b0b09006e3e78181015e4b9404e939d00361f74143853325321a2c34b80b300960b54326836d135e01143d488d514fe4e0428485be808b1f3c0c080af25ca006c02582d50c9a1ecc3e78181015e4b9402582d5008a169441d409d8f9e060405792e5008a012c16a864d013a16943864183899e060c7a483b91e99060e1d983ad1eb502763e78181015e006c94c868b0d2e1f74972804b05aa19343d988d5013a0db4b7781f70902053e64394f8813b1f3c0c080af00364a6434b868b25ca012c16a864d0f66235407b8045139e4e042c980a2803706043e780af25ca012c16a864d032a4e7402287af01ee006c0d787071076273c34e89d9222602cc17489af0cbe396472f8e611afa507c72d401b8f9e0604057804b25ca1ccc16a864d008a0a543e78181015e011402587a30ad61ebc97280f70e661ce416a864d032a4e743e387910b7218842c194970b4e02cc240836d0036060c04e80850012100c2ac84e5029e072c32f876b0a263d9c79282911e65072e72c8e5f1ca239847348e55075e487a0a7c0b3135e144c14385331d9902763e786e5015e15ac2c185b90f8e2ecc99c939d0166188407b819503b204a409584e50ab2100c004809d27e60c0c3ed814f135e01ec2898dd30e1637fc7118d871c4e389420681ca829f053c1008272829f02cc32f8e591cca398472a8e3b029e398a100c29907760ec47a641d981ee076410082730b560a666d983af1b5509ce7b08db107663d2a100c0b300f608043858e291b0e3724116c2910ed5080608b84a91b85076605980f7135e197c3228e5e8037447c00880130035012e10087cf030202bc14d822d03b2169402541d98f9e0604057856b008a1c0c319864d21f20bbc445404b84020a6c116854f0f9e1b940c080af25ca03dc23f939d016612042b5804522b61ef43dd873906da0ab487c952505e2022c9ab804b0b3a09cc46a81d9095631fa139c08b01ee4e045b4827305310ab63e78181015e1ef43dd915b25ca03dc9ce84a30c3a4fe431883591e890a6e3e78181026e02ba116c7cf030202bc9ce8229045a08043e78181015e169402287bb22b61dc414ac4a30e0d053e2eb814e84e703dc05989af0ae621f474a83af1d3908b610087cf030202bc97285a50ad611dc240939d045a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c38f409d88fe072c16d870f0c7e1ec404e91ee8397050c568808b08fe0374006808b08fe03740a18c470e1e060ea7889a115a211fc2c180c3292e09ecae781830f560a2425c85f08287022c23f81cb05aa1a844158c47028601ec6f682311bd5050e035814284630e7c1ca8df12df237a20e5c47f0396546c30682310cb20b6c3df423188fe546c0e5860d0116311c4d0860714fe12d421989a114fe0f3403d808b08fe311c09484c3020a2bf41188b7c898737043d88dc8896b0f3403d86b7046608fc2198ae5020a048441290a32bf61bd45794433843a10ca154c2a90cce08bc38684670aad12b600d81c30a4a273c3258b63048a2cdc366911122b60f2c55e44a189862c3c11b8b58893f0cf40a681352abe160c01082d50151127605981cf12e9122e2458e0689234a0c3d3865c89170e5c70a44879c5a0ebc703447988e611d46ff83991c1511ce2398479090d11ce1d1839708e5121e6fd83af1c1911e606980a3074a3a9223bc0d307663aa223acec701a6388a239ce0101a63aaa210c06d090a10840ff4447a5ae449cb0a945108fe4bb40f143299c5638b41d18e1482e305c41948237088d11ae00e823704a9075e0eb846b01ae0e6c82c446b9c260e5470f43a98abe0ea2043c5bd0d96021a232ca09046228ea231ca090486285222ec06d03862b42048c091047e2ea211acc57171a08d45f7445b9502115611a8a3a83c72bbc0f1416182c2090c5d4406d80da08fc120823716b901b6036823d04862b4a036c06d1625101e2038b070ec22d1221ec6a10d0e05f421e4371807a0dc42d7927088a7012c471445193520a44476444d800e0dca225c307115511264d884492006132480d4449897e13ea213c481084d07860f080f2886f142ca504295852a03120efc1cb0d42165c31981de88671b341ad44318a4a26ea213c51f11b1103e389848a880310043fd440d955a42b455743f5898239c20f1c3f503c608d457343f583c62c4a1f9d0191ffa0e5c8024393872618aa1b2c39306c90ec61c985a881470ec405143b38766028a1d7c3af01450fbe23180a287db147405143e588ea028a1d6c3ad01450eae1d580a2876f0edc05143cd89fa028a1d3c3a701450e961d280a287470e8c05143a18742028a1cfc39f01450e761ce80a287370e6c05143998732028a1cbc39701450e561ca80a287770eec05143b98772028a1dac3b501450c5631280a2836f446c0db4001873e0002178c567062909c6178827087830f3423c43bf89ce2eda06dc5e501b50ea62438020871719ac0104385a5ca00821bfc563081d0de604d845c86bf08244d5435b84121c9a1acd27d2e7603ca1aaca7f06fe19e21a7c3a901450c3622a853d08a10c2628980a285d329fc9ef8678859f1d9c61842b9839e0c5c1988302855b32045404227844e156203dc07b01450a664a680a2851b53ac16b40dd81ba5bca117c28726861c320f1c23f03c508ae2648dc08427084c56b82391619084e11b823f16ad079e76e81171dbd078e1208231171507362a984e309ca0afa0e4ccaf0392045c08d8dc683933d6479181191b5d03ce07983f50145060e051818321d6270a0dbd103248a087a0c8c379014505fe19b8221044604a428740018456112444d800128cd05de0e7869b02ee03044bc40778d4201da0b9c6a108fa4d1c2ba870f0c9e190436d82d8828f0cf488d866d089a0a34acc4143a4d2050a08ac46706e90366292864b0c69005e92d95d10269003615c80d9001a160c2c48146801b036415c8017085e107c21886a10d321a3400680a308fa091410489ab0ffa0cf4b92804f220e04d440e82870c9e0b6c06540d9802e107c2188699001a028c2c380d8812f1a6404b843c81b311f41228097023902d61229106802f0034051847d002e036488180b5022a01ac46f9724816b005c06c800d014611f419e80b50b0605cc09a816d130e1c120b9c33d009e01bc0949291221102d600b80d9016a051e167829881b3005c00680a31926036423e864f02e60e0c1c281390ad2147c159814711f610cc1ff8023015a12ac49289d1189e1e1a0a3c00d0146147c2b4847d02fe0fd40e6841d09c5036600680a3002e324c1c2847d246648ac06c814702fe00840a582d92ab208ba0bfc3830b0e15a428f892505660fd44fd8367083a13942394147801a028c00b8c9307a2051c0b9c13702b5051e2c394970271036600b8c930b0e51c4a4b80af00421f3c16c80d8822b4a44ad49106816b162448e87fc807f37ac7be81151e75005e05a803f002e0034051847d02e6070c09b82db2bd6032e3c480cb069e08fc11c814715c105ce05a803f00420b64a478298802f27445e381cf05b219e4aa68789029a05cc00b814b1f0e04141e04173839e05340558bc713a20034051858313f6047435a966a829b0cf409495f4807f02d400680a3029a11f40b98369007e0fb428f80af00421f3c16c86b5089605fc7a14173867a05cc094810f0212084a0b9c0a3029a161c4fd849709de147c05780210f9e0b6407b86b508961dfa0a6c587067a00dc10c88e9026902d6006962d0145025e104969a809f534c46180ac801b0e4c174852b05d2072405a847f026e0cf416b809705b619dc2c181c3001a030c1c982ad02e606dc32186370412013cae7830d029a00740c88e7d03ca3ada0c8c1e303ce) (ReplayFast.packedGroup 6 0x2aa06ec00f066612045ec826101ba150405740f5862e58dc0ab40dd96aa02ae2ae81f4812307d40ab84eb0ab901c6877896f093901b60c7800c806300b4006400f890204e2006c071046e00740388079047e04e4007800d067200c40e1939d00da2a1c53e8a85042a1f0c2be80f714a217c448f872f012219c435087d914f623e447f890108c220a442588872ba60994175837e81234e7405580910d6902ae0e78db92b46020c01d8ca903fd024659b808b1b7901c65048239003a090c007800d00e208540368a1480e304e40078243142a070c9ce8a191436271c502406d86720bd43e5817713b5003e232823f0466280a006c00d001e04e4240806d048608fc50a406d8272003c0068481006328241208a80801f04e40068071012258440188a7f2ad202ac041922b001200f40a1852501ba498c19e80f500da073c007828b05aa325c22481752536439207ac5250c962c644e740dd80620244055922b259e5844ab48583026a0bbc17c833d03f62b42055c0912c2200c4ab48a7f00e20034003805f00ca02ac16d852501960cec3d3895b235e4a7a065c0cb01a20366317819d098212f47c940cb81fe032c26084c91e15032e7718ee08157024402f800d01b2149405580cb03c6073c24f40d9806229fc03880dc806303642bf800d0a3e26ec018901481b315fc006851f01220b5406c806d03c6073cab380830432019402584ee81b303d416d82d5284e003404896111342273c59b9447025a1d7c303887901b104b61c28ad1269e508419e849f04225b6a07ac2db05aa0244931805f2ba223a4004800f00da268410985331d8a11842504091801a311c048851f01ea0b6c096806d03c604a40e782d506360b6c2bf851f008a1e9c4dd80f32b3e0dac8d08ca6825b15fc28f864b166e04a402289710b4e03cc46a836b225503d60cf8c468123311c0068a7f01220b6c292812d03c601b40e7812901ea035c0a0850104fe0cf41454141990e1e9c922828481eb0034623809105b603d4096c5250c96273c0b6828481eb003404882db0a4a0b5453f8c4700e2078c0e78129039209b419e954f025a34a410182848123311c038800d012203d4292814081eb060c53f4071801a117407a833f039e01c40e581b703ce0b6c0eb41e7840a14420ebc071012240520e5c071188e003428f824d05b6067e048814182521462038c0f508ba073c19f955f2ba2559c16a8071202903d622e81e301ea498ca6c926d006e00ec92d8c5f03fd03d60f1845d188e58ec36a857505b6050407a812912f903763c480dd1dfa034480941838f120374809414385b629fc3c480dd05bd050616d8071012103fe7878f19097e3b9206ec407047e205a048c0d71bf101c606a800d00e2034406e88e901223be206ec0d501223a6a065c64b139e2d8c3dd860712e2103a055c00d15a212b4036403188b200c40488c4701ba476c0f6409181a2035404882c12ba200e472b8117025239ba048c8e9245601848fb81e68063034406a800d0062024477c88e91d35024606a807187d20f4c04882c11d2e3a74ae8805f259e009401c8e7b1cae01c4468883101e22502048c3d307be0fa406888e9006e48ac7798ef51df603fc02691f70bfa1be42e98eed1dba067c019916f072500c606b8459001a311c06e8def23b636a404883dd078a4cbca6a8df11bd637346f98031034a01c489485d88123035c22c8c4701ba476c6d4800d1bd200cc0488df1050e1be42e992331bb255642ff83931012234420488311be6513407881531b99024606b845901ba311c006813907a237ac04985250a3e166c2d08a7f025237042648df70c1e5384ad6840306bd003600682e5012100360068a7b047e2832048c08b012201ec710409d84e629ea048c09100f6022c1848952812f4c2438082228123120c006c139011615a4006806d03c6073c04b865b00a60b6c0488c4701ba02ac2c181470e8a0a14143841d2bca14aa048c5a5012e0034029865b03c601b40458091013a10a413889852a9e1ad204ec06d03c6073c0a38143088e1082048c09705b60034029865b00da078c0e7808b0b06051c0c180c10186024400781432c2a1082048c33d219202ac211874507e609440484097812e0034036948103c6073c2b4808b0b060cf40a381830182030c06580ab001e0b542d284cd0282050c26581a90139060e19e95f50269032e00681e3012e01b40e781470b0652042b4808b0182030c3a280cb001e0b542d28129099a200c0a08a7f0286132c224414388e611d423b8478819700340f18745012e01b40e78147067a160c2b4808b083210a44ed82512bca0b542d2812914fe112426583cd2dfa118a04bc00d00da078c0e785690116311c060833d0186051c06580ab0286025c4c8824d086a267453f9559141e0fbc0c89000812f073c1a88096828702ac0e782d515c60c6c85087f70d4e249c04bc09d012d032e06e800f05a902769b0961f21c9025e1b98286801b022c23f8c47012e4d0c00689a113dd0036045847f02862b4416d800d01b9025e0a1845d011611fc6238569013a1a6434e818305b6032c06e857f2166107ca2680970b761d0413d81d7051202420c1c08b02862b4423f8c47055202740e580dd2166060c11741cb8116311c2dd94ed08ba0b54129873503960a1c96b84b92ae628220e5c7b10922)) (q (ReplayFast.packedGroup 6 0x408202ec1dd026e0fe2028c23d03ba02245d080c12ac900d630484508067014432180330b4a0052019c033006a06ec2f18e37094e38aa019c0cd006a014401993090c9201740518f1b0c8e1924028803301be01740d891cf2612179c2e685a50a5a3bac7788ee709ba07940338f2081bf4c242f08f1e80bb00d40288033261206c40dd85e70bc2178c32186490b6216bc0ca8d8f1b1a36746cf88d7105e1b8488e804d0c0a129c09881471b3100d60288033261217940dd8e07019a3c1a019c643002a00cc0dd85e51c0e40c432483a50bca014444b8033806a037c32480330736028c83140338376178c0198e1300ba129c705405d80a2169401ac14b00a100ce02881b10376190c3248397006601746f080df091100ce417803300a2179c32186490b9a065409c803502a6053612e80f6827306ec9868dd280bb065402e86e1269a181410381318376190c9168e34806706c40dd85e70bc2178c3218649032a04e401984af0262384c6f28e2f0bb2465441786e1269a1814103922d1c6504e66d68da71b4a36d402e80350bb220bc370934d0c0a081c9168db681bf169402840af80ba0d1a028c1b1037604942f385e50bc2190c32481951f8a02bc06f81390bb220bc370805081bf053406f8125037617948e78157070237f20abc1570c9201ea0abc0df024a06ec2f18e1f095e36ba0a6c1bb0bca19240204141828240cc6fe83a5204d05060a080a3073641420a0ce09072e385a06fc14d0bce04947e281950376179405786490bc204e42ec882f0dc2037a09cc139206d037e0d881bb024a17943218649032a01460a086490c8604942f281b1032a01447ec839b1fc1014602880df245a081c9a6905c81bf037c81c41419bfa38246ef8141269a081c916414d8c9216bc8fb911c828f4c240d881470911052e32195f0828f088ca36874b0351050e060897e828305047048ddf25ce38720a0c39b01be01447f04139a0aa0e6c70d41319f820e6c6ea412d85ca2a7a092c643024a19241f78aaa824f1d5445b41258c920f92085c70d02da0a1a076c10b01da0eb41d58df082173fe46f683b3201903b66f483b91ff5037e1cd83ad20ad03763d8827c8187030c1ca83a11c0d030e70a83ad206102fe3318a60816304942ac40af9f8a5cd401a8dfc815717c407b8ba91e8502a61618288814f404c6fb83a1200d01e620087f880d30f141b74049a1160ee483b40418082410c83b83ad1c550106020903f076e381a020c34f0146388201bc07b0241008609c8037066200840248015015e523c3e7814b04ae0104034834b05e611ac32680a700f202ac054800f00f5029e326820f003a01241ec8261291e0c1412481bf014e003c387870d0d6e46a41c7835301ba50cc31640a78c9a06fc0be833106960bcc32a95a307de051c0589227030e029c8068ff907324002053c64d014e1bfc2128417087a1a64346822502620d7c8b587b48157471403c8de91be202a40078147073237aa054c283015101e6ad1803b035a0a8cb5b8077801e1c3a034c2d308d50106a47830504c20c3c1988049062e073c29d894304aa0534020810b00f21cbc02489330572096c0e7831707b209841988263108e214c3be838f0b0e5734061806900ee32f4b5385230cda13da03bc2b901be03c46dc40698f461ebc3394037802a07d4010826100920f6405580770b12141c8aa820f268e1adc36580bf0e9a00dc1c780ed0af221644068baf053205cc14740378b1245543659347119a1f2418b833300d2093438b87772ca25a9c2c881f306060e1c01b94c9078501de02483330296095c29d815680e3003ca7340498092055c235801500ee01c2024d639058e00540248b550156063c23541038652040c1d283a721150436710839b20b9040e70a905d20d216941dd906281ff0c8408140f58a4a525a060c2ef245102c6169864d238a19540df803d25f5029e007848280e311ac18b832f01ea25140e78c4902ed003e038800f08fa120409c80b1058e03fc0538507041e0a3c0fa87950609029e05980a7058e3a8a058c46b02ae0c5c8d980c1016103fe163817902fd037629189d28123161c4704071890204e423e84810042003c05b814b066611640388317069603fc33880dd04ae028418b834b00420b4c04890e5154e33140af81ee81bb037414740ff8e0e59645bb40dd816e052c057950104ae037444794b7041d037618b834b05a6207c12a809100f22624884407188fa12040108261001e02dc0a580af2a02029c147820f01ba0074342807081bb0fdc007848108b2104ca5c8671186e0d32038c88712021f62007c4810dfe1c0400780710da60cd406e8171062e141c07f802105b209349a385890dea21144c687a3092658540b1801707e103fe07a817081bb01c4007848101ba1f3c2da82c7015d0376007848100e21b4c07f8481041e12041ec8481001e01c414f8257090201c4369800f021a07d405f93470e9a116435b82610d961c04093867901560c5c06e4127820a15e4076850b10b503764669347021a0cd43e4847d19de1c5c0f9815912aa0704040819880e3003c37f847d090203740938071128a0b2405980a71d4501c6240847d001e0ccc37f80af025a14ec038412782b62514093812d841e0a3c9ac801c824f0fecb1c846a81bb003c23e848101ba049c0a580ff81ea) (q (ReplayFast.packedGroup 6 0x38841d9827d207d019e06e827d00cd03761d683ab1c59019e70383b92091014601f817d02861ec413880530306052c147805104f600f42d9808524ca004c164896080a309c48bf828e807f050c06e818302fa03b4b9d803f00a203b4033803f02fa060c03088fd0116489c19c81b3006618ec0f9812d09a103760c1817d01da5cec3d2803f026e0b7c53f808b0c9a037407c829903d60b0422b40dd81da0b7c0be808b0372026406e42df830605f4076973b007e0142076c03f02fa03b40c184ff02fa00fc147406782fa050c0338183007e5cec27f80ec85b7060c27f42c79f3e0eac7d142999efe3df41ca8f7a80cf05f401f814300a20a640a1817d011619340339014853305f401f8143051d08ae0a1905c83d73cf479c83951e75029e1f782e5183100fe01f817d02860b1c021d015203e0e7c804403f82fa5be402180db028607ac09b818314fe47f40be80db0f4a050c1638299014e08ac01f42d98c1a4812164c49b08590b1e0c1817d04f9096e12d8f9685830f9425842bb82be1562154c18502fe058a151c1570c2e10ea14cc97d074200fa147c28f05320e541d59068851f40fc147907e853f05dc03c4271854609c414f83a11c590a8e83f905d074e388214fc39f04e10a6681f9031073e4122147c39920b9046e330811a85171fac0f64283918e097a13fc5e5089a448a01ac793006909f688f83890b5e113213dc3df1c8101a601e806884eb04dc53f4271a0d20ee470a426d8fd60b5a134d5bf1d2256fc3a782ba84cb099483b8e2b0742418a132c265076e0e9482e42659c2a0e74710426388720ff436c40358e2200d20e4d1f7039109860a180f084b73e441ca8f9e84af01d4b2683b90a35095616d86e905ad094e55382ef21c9094636b81ff0039089e89f836d1c820dbc2d794650509026e113809a828305d40b140c38282030c0a082511bfe0e54705425182820e841d69028847f037c805422f9e8a045c7c44227845e0ed4113422f845e0e741a7902a845f08bc81a4235846a08dc11dc3af20d108de1cc8397211508d681881bd04630e8c824422f872e414a113c09b07460ebc813422582ae4332111c223153e11a45f0422388e211845f242198bd243f2023c0472255026e04d903320520e7c820409b813641441cc907081370e541d5905e8043026c0104213a1f6008202ec05d004108462188020841f114c0104087810e008207ac0f50041082e21380208207040c010420592a60082101c4ad004106060c0802083eb268401041f390a200820f6d3a10041079e4dd802083cb0d54010404b80960082022c0450041078e188802083a7074c01041df8b9200820e3c1c70041075e2c6802083970d5c01041c3927600820dec897004106de5b18020836325b401041ad933e00820d4c6af0041068e42a8020833f38f4010419da92e00820ccd3a30041063e9ce8020830f46bc01041858afe00820c1c521004105fe28f802082fb149401041778b0200820bac583004104de09b802082e711fc010417188f600820b1c5a7004105862d1802082bf1684010415b8b3a00820acc56b0041055e2b4802081e303c4010414b8b3600820a4c1c1038a09d48e24147804215a4306843a823730fc3b08bdc8233266408c95891b95046608d81191e51050e2d280208277008414284590205037e06f80208273196c01986528263148c95885c2825b1da4b3741258c86171a086c5eb01e503ee007843e8137026c04990fe80ab01548fc40f181e203ec44b83b3211503ee1dd80a3209103c62438e2a81870edc1ce834f1bf502c632d803321c501460618050813347dc91a407d86820e2a036c5331531009e80f8fff0732402200ad551002a140407880b1068601f43b7837d159e009c563809911464fd425b855b0ac60d74551847f00da077cb814099860e20b4407812304d201d40a481a314320b2c9df407d813211bc53a4015802a140407880b1003609741a1856b01ee01f40138a71001a08e415682cb003a05e447381cf16da3cfc18f812901f6061203ec0f1048601f2058c1050e76246a03ec01b159252c49a38a710e9a0c8c082891b27d242aa00ac01b0029009e18380f1064e14042bd97392c0a0d14252844b10ce1ae435d813b004e1d6c44f93f5096e158c2ef87ff105e21c41b2807d047645ca044c0b1044d019e1f2812c80a3043481f403380a200cc092901480bb022402e40518bca190c32480510262122409c91130112019a09ccde71fbe028c09c41318c86192424480510bca16bc0d99271026204e62d28ff082633f7c1cb8fe481bf169480e408989160e94051903080cf169402ec953112e0e6c83140518c86192401985e70bc2178c323805102de06f402e848925323bfc02f923505120584811405d826e1222028c16f0c86192424486470172014402e81370469017601985e10c86191c0a180c12aca0222028c16f0416019c02880b90b5e192401985e7037a49c432184890bca17842f1929900ba4374916814301820cfc10f95652a12037c1218b61169e1cac7e9904f0f8a41b206fcb732c32297202ec20b017205bc2f385e50bc2088c02e8b4d26ee0ab202ec6eb20d641344698fd080a302e401985e70c86192424485e10bc6191c0f2823d0472017411180c121ba1f9419f8051043e542452e9565132a2fc2033c0330bc2) (ReplayFast.packedGroup 6 0x25e02e8397075e40240329235071a3d0202ecf7b022e026479c400f890a00260078009012e050c0ef800f012e00240a1805d02e6003c89f40978012050c0b9800f011632ec04b80cb01f61c0c63740fb801e05cc72082348197003c0b98cbb001e022c0b980fb03fe1c0c06540fba24e06e40be4097801e05cc004814301f64d44893809702f903ee004814302e6003c07d8701012e39040be40fb8286002400781731976025c07d870304a103ee00787070197508c0be4097801e0c22004c161028605d40b9800f2226025c65d838d24e249f49ad8b7b127216e4004803b0e0e100c065855909ca03fc17782f9067207ec07d40ff801e49f40ba817316f6002493885b9080632ec01d838d12721c1c065855909ca4d6c88981351972094c11082fd039a03ee0b9800f06123b347f88fa1045a424a065c1730f8e0bd418081fb2841025e0078173110205840a1813702ea05cc00780cb283a1c0c1e08097224a4c5c984973b0c2200444aa81352b6e063417c82fb01f6138c20185c104521e1a07dd3ff09e219bc24a859115a1032e0078260812f003c88980968153063c016818905ad021e11380f280f316ec49482ce80e30b5409495b680db5084a198784802f01dc05b86fd06824d1c038813702ee1f24007807907220efc15880170fbe1a5c2f5869b064201b41f5401782ee4d1c03c83bf0722523c0c9801b00e204dcb548077016e1bf436583410f92003c043891929a6230c099895b050e032c00b86a10d0d01e603b80b70dfa1b3c3658341268e01c409b8177291e1f2400781352c7601e41bd89190e3204cc4ad810b02be532414a4079816e1bf41a09347291e05dc3e486970bd61a6c190932d060603fc15082af22c61a1c931810a80e301dc0bb948f0036003c07d817f016e4d1c1a08297108a1bf410c8071010e1f7c2f585ed050e01e405482890556498c09a4079816e1b2c01c94472e360064065407180f205dc03b801b052e4d1c3a680b70dfa1b3c07d817f108a13e409b948f0f92003ca70878b029e1c64215822503ca0a1c03a94c9018a49b407e80710242209445290b90af2022203cc17700ee006c9a380b70d9e1b2c07d817f06821a8418d860300f21c640e880ca829f05dc0439433284246d43c594be826710ac1ba40fb82ee003c0b1807701f602dc62f86cf0dfa011a07dc137291e5c0a03bc07701eb193c06cc1370019032e0bb87c908060aea044ca6b155e20dc53e4071950608cc524406d82be022200dc00f007e192c00d824d039606c407d8047a9f244aca65401b808e003c01f804b0672505400d81b703460b2c1558070803700fc007804702ea067402594150c96006c16281ea8037032c325803f008e006c48982cb00d9032e325803f001e011c0ba819d009650542d7817a80e3192c01f800f02ea04d431e836280db003c01f804b0c96006c0ba8339282a058c03694f9192e16ec3b9910303460bb43a4406d830e0782023c64b007e003c0f480cb00da03cc08c800f0552011c07d406d81b200fc0f4800f0196083c1e481f5029e0614167813301660ddc022874d0c9601c410186b70f4601b47558ec7094e3b3a06cc03f03d2003c06581f5029e06141678133055202cc2a580fb00e2080c2ab85ed034a3f1406880d51c7e036410b821d01e90696007803f029e07a406581f5008a083c0c282cf026601c435b820306ee1d340d2806d80da0c4c3b5857d06561fcc486880d0192035418641a5807e003c10783c9026e00fc00780450f4601c40fa8185059e04cc15480b30a961e44372833d2b9a085c07a9179001a069416883b111a220c445882390be2396472f84a71ccd03d691280f681b3394c73f81171cd9032e0a781e901960cec325803f001e256c12294f9046d032e325803f001e068c11180f529f25cac01f801b0cf2003c07d842f00e2032c0b680d901aa08c411d87b91d6508ee25e83f4846339d476584bf1d71032e4c183c9019503d6325801b001e16ec36881330e0a50840ba80f48447192c01f800f048a532a0f4c14f0c9600fc007812903d2230c0ba819d0446068cb95817b13660782111c33b04f6256a0f4c1290c9600fc00782a903d20e4464b83eb08ce061a0f4c00f007e012c3259469034646ac1c1823101e607a42f480fa83d300fc00781e903ea006c09b833d04460b543a480810b8203ec10f84ab03a21aca118c03f001e068c32581f50bde07dcb9582b31305088e1e5827904de480a0a7c64b007e003c0a782310476088c142427b918608da11dc1a30bde003c01f803d046f061c0a042318c9600fc00783eb0447088c30b80708447192c0078cb6829f192c007814f0ee232da0a7c64b007e003c19d895b02ea06740fb814f06e907ce80b81171f0507ae3dd877302f505f60be906283bf116408141b382fa418c11d903082fb08dc118904282a7054c8948392814f029c1f7817c830741bc84483a11c71052e0c1814b155d060e3c883270f9e10320bec0ed08b20a940be8aaf026e052c53e417d826e29f411c801d04660034520812503ae271c19e82450d1e0d6c52b414b831e099a096c3a9042503e601f81de81db03e40768461155503e623880ed81da04dc11140ed86862a7c121822281bb17ec31489051351019e0a1907e80a305d409a403f828600fc3d8817d0306014416d806720fe)))) (q (q (ReplayFast.packedGroup 6 0x3549478ecd2d5e3c6a00dc515003500ae83f805713ce010a00dc027079e06041c183d5000200ac83f805701da279c00b801b1da2407c89681b504ee00d2015c195004e0f3c1548159008a06041c183c907aa00ac83b904301da1b941d888d110e620c48ae8ecd0166077480e945f036a3f32015c0270002045c0158f5f1e9e03b40eb801b0432129c7b8402b832a03dc4f3802b207e3ffc75780ed036a09dc168912d002e00d65538cb68057174c0159553076217fc37280ed202a21dc7f6402b91a221cc253802b210e40543d19384805703b48ae801b1d464e1476b4027809200ec01580350002022c0ca8027161606bc01c8143036624e4032922700ae015476681171cd5015e5c78f6a80ab0154998882f10621b844688057209a0ebc84740578bf21bbc3a983ed1fe2016430240559f760ebc7e6403980722dec0c94027809200ec015803500aa00e45bd802680ab00ec0a1804d845e4072024c03b028600d404581bb00ba407201dc035011600ec0dd802b202a0e3480483951ffd00ee01a808b00560a3c0328085244e00ec024901524d606bc0cb4049805600d41478065244e01241d580d51d5d01260158035051e0194913804381aa3b42015c049006a00ac91c803d011623ec042926500c6010c0dd8057009a015202bc1650069015602a8fc31eae3f94788906d00ae41a202ac055073e3c5c7af8fed210e3f1402bc28323ad015684a8f1d1fe63f3c7b5825f0c164c0a021c03511f600ac06d8042809b00f48fa8084809300d45858035011606e447d8043005700d47208035007a0214031808b032a499447d81432846108c024802b0976067c184908d20c63c6c7f8908b1d9a3f342fe8151105e1b848ba8055015d00ae0b0815b006a00f40428063009a022c0ca926511f6050ca11800105d2015c2118053079a041408090631fe23b348ff84c9027a023c41c9093100203fc0158f6880af3c6c25f8f108093036c01ac029028600a400080490c4609c402b80691c420eac703862304e200fc29584d90976137471c9113223a55cc6f390a9006a38da034c00107660ee481f874b211201a4a31908680d30ee41d9903f09b23f140d3803f0a5612ec88980351fd9015e024862304e200a400085af00ae0ecc1dc903f2666095a02bc62304e2186c30f861700a6388471a8de71c720eac3768e0700ae38dc2e8879302fa037202bc5af0b7600fca0287410a560db40ac821308361352024c00100f638b40248029007e01ec716813902423882024ce210c261834308860f02fa379c71a8e1503060a4422084c903190106132804100ae0124034907f076e38b2034c3bb076a3882024c2650082015c0248e2a80af5cec0c2816302ae44fa014c30900f638aa000c0011f3e0024014817100ae3e8c0348f97224a03ec1c68007007e372c7d080a32df23e42034c0011f3e00a40b880691b960e940d1406980ae3e8c0008f9f005203140bd405780023e7c0d180011f3e00a40b883af07460eec7c88f9711f6372a014c0011f3e025c0148dcb07b63e440348fa1012600a46e5803900ae47dc04140578052372c03a8f73012e00047cf83cf1f2e0f6c7c880691f42015c7d181950a2a053497b40758052372c03a8fa7011a3e2203ac0291b96025c0008f9f07b63e4403484a71f4100a603480750051025e0008f9f0346015c7d183af07460eec7c88f9706e2372a02bc0011f3e002402b83e7090901a600081431f3d015e0008f9f001212146e583e30053046406680d3034900060e480011f2200a403480971f2e0e846e58057018b06ec7c4409780d200a4000827f1f2101a601480011f223e8c1dc839f1b964a047cb402980023e440d88096800300a4000835d08b20eb412d838d1b9500a60db802900020fa404b402981da06dc00080690052017c1f48fa10c9e48bc049c4a91e5101a60db834f00d23e82014cee707aa3e5c22180c301d9000604980290001024e06a8e7680531be47d1400188b20b1c7d1835d039210140c080011b960a1c01480cf1dce05b47d285f91012440c0d0400188b20b1c0e48097039210147d185d308b20b1c1e98f97000211042218fa51dce277c02f809311d203147bc8195040e4c14482934c839306dc06a8e7701a25abc77341b781ae372a034c459036e01a47c882c723923e220dbc4591f2e096c1cf92851f4506860d08f7883630f7c6e583d701ae3e7a0d2ce7723b63b9a0d1c1431f41064e0a181b2831b47fc8f880ae83130f3453f418182e206020c3ca7f2e7e19e20c0c157055105f609b8195001905ee0b8808a82ef05d42ac417380121c320a7c5eb10f1052e1a48b7e826708241b38052806f0fb401b412782fe083a090c3ef018503fe20a93d10ab103ee308813880df01bc14240cb824e032a05fc0bf0e5e1ca452f40cb979a1d8461440c3826e030c558948f148208cc53e40c3818604dc0a58a7c81872ab4053c0a70186006c01f8009044e05d40ce40c3803600fc00480ca814f006c01f8009030a09340fa8227014e030c03c80fb010e022c938935b0b5e0f1c0c040fb8012448c1c693170391030e00d803f0012030a065c3590187026c2b280c28133005c371409782ea079a02ecc3300ba00f404b837311f649948ee84f301b649b4adb87bd0cb9025e1e6827480bb01741d78397012e045c0f9838d1ef9) (ReplayFast.packedGroup 6 0x840c78679026e131c00d8679014e00040828a75009a2e141198bbe809b006c33c8001020a299402384f905c100860088007020201dc07a8173002e189c0088007020203d40b9807700121a5c034802122024b141434025804a09aa010c021025e007a010c051000e040407a8173002201dc34b80690f8e0314023815f0036029c06c94c518c603ec0858081060644c418e83192cb900460ba8007020201dc07a80c502e6011c0af8017014e03640678011043a32140638021031e04b434b84a300ba1a1c1af831904d90086080801b008e057c03b800700223214085801701ea05cc06280c7043a029c06c8021057e00b4036402182ea006c080804702be01dc0038011190a042c00b80f502e6031406380d9009a5c1c01081c0809b040400b80f502e60314063821d019e01dc05380d901de07bc2198209037e0ae416b401182ea0404067800700ee03d40628173008e057c00d80a701b202641e9804d2206004406081c50382100c00185ed06be15642ab86a50e2a07b4a1988df0519026608080c3000e006c00b80a701b2002400f818f005a19e43c4806581320192039c175167101960808017014e006c3c4800700ee19c483786790af2040400b80a70012019408d83f708c21f042b38f091a4e3e4c06484c52639008604089fa803f001c00480b312c1001e0ba810101ea03140b9804702be006c06c80090196038c0c3800706ee037400f80c301aa033c010809900e61b141af4021820203d400b80d9043a4cb4063802107be052206ac1750202007c00d801701ea05ccb45849b00ee0464061800706ee061c0048001013213240108d790855008608080f501b2002414380210089007e00381010036061c07a81730012030c00f86150da21b5404cc001099242242218f20803f05d400d800706ee040406c80e301ea0314023815f002e029c104837b01e2126412c855901d2007c3c4810d2935001e08080f502e6006c06a8617000e004c883400782ea040406a804702be0264026800713f5026608080f502e6185c0628098823b5a2c24d401f82ea040408e80770d3a032c07a8173014e0364004855307fe106c14380452cd6096435a80e90a1a007c2db8281037e0cf410d813481ab05d406c80e3020201dc07a80c5008e057c004905d0242033c09280d506bd04960ba810102420474004905d00ee011c0af812522d6035620f80d51d7504960ba81010242047407a80d901ba59ac4fd4121820203d4834800100ee1a7400d818701b205cc00b8195014e1b9408c906f01e21864b67846d057a41b208cc101002e029c08a41178672014208ad68b2705043616180f6821705d417f885e808f05d4023800902c6006c08080f500ee05cc025814f0c2e532a025c10101ea00241f58c972255011e0ba85bb0012058c080801b01ea011c03b401b82ea0024080817f009613c400d871b0ef60aa42a581270706082c0c080f5002e029c06c807702e603c4a1982b9067a0144aa781ef258e597200dc10b020200240938383030205fc10580f501b20dec03b817301de006c01d410b820203d406241038012258202fc05f00c20142080c009004e04a44b0815d188d02ae16b80aa81ff055c13140fb8012042a078c009196d03be004812481c7002416640dd82e2062a06dc1590b89034e0bf8b5a819f002412240cd8cee036202bc13700ad026e1f5809a819705ac06c40c5801225c205cc159287102d60ac8724815f030c55540a382b225ca04bc03f0f7500ce01980ee812707f416e935e811f05d4543857d0d7a1e544c58a3b01720cf409a80fd011e0cac53295b714fe22b44858829047a10dc00e80e31411023e0ba8a870d7a15f44c5808d150a1e5451d833d017204d407e93970482242c5048857047a00744c281cf01c6091c10f8a650bea0a72046c0c91109021e53e8a831126203443090a5121a11540468a87272e021c16e93d51509023619f823d003a070c54282f10482595c0508a0905ce2942043c7c70dca08f400e831f010e06a422d4087847a0074406890d1126212454390d7272e1e542fa82dd05c628ec10a8a510be22e7a041c88701920bc203cc24308a901d60ba803f0aaa059c104407183ce009a035c4690d7a3d72034c0d903ee01049978007163901960658b4080c734ec3788d4c80bb1a740f6837922d5016698b912300d60142026c009055202d2020c009022900ee00491b50dfa0432014c03f005201040268285013600f404280610075015e1268188809b00fc0148041009a01560d9893d004d013622c8041005200fc0814041808236fc0134041809a010403292270076014e0948960809b06140048485007e01e402682d105a600a4029935b24e21ecc2d787492902009c0048129077a0fe2029c029007e00240298484809b022c020c029007e01040268053830a055c0b18053004e03c42729326809b1214043404980e213ca020c03f00120102014d231007e00a2022c08100fe008a021c3f708bd00e619b8bc2806b0254937402b85ae1d1c14540258baa054a00dc027079e01941e483d500020604022801b245e0784967922b00ae00940268877006a045c83b90431f9a3b340158ff0806b3d7c7a78f2d1cd63cdc015c0ed081617fc0cd86e51011006e01383cf008a06041ea80010056006c80e83c920860f3c83b88771fe2)) (q (ReplayFast.packedGroup 6 0x19c8454009840a3882003c7910001001603b824300e5000609b80011506000409b8a7d00020014126803f026e011454387c30afa1af40038a7b07ee158c00f8795150a28ec1c285f114a203dc665800d06c22994b0b82491212243440c880d091a010c1bb8090800f04dc022824d150e1af4234800702e20024007817d1411003e23486bd002201ac00780f6802317c4007c2d1202100260328a8502e20114126803f004a05f4504865106c22994b3d8a5105a2002428c810900dd0026328824d009e00940b88157007e020403f800900ea026c2a9849700461d140ea809f041a535400e867d201d002602784f50149001e126803f061201ec0048205000e423c0bd81290256005c02880330049002603d8029049a00fc00490731c2e188c012833d00be0214934803d01350016007813714fe0004002803f14f614040088a85070a17c449040118ac60fdc24784690af200fc3e0801f150e02dc6ac86b7107e020c0ec4005801e11a409b8a7f007e00040ab800500ae1404247817100ca2a1c0a28a850d7a29941be907314a20144012804f058a093c0be85cb1412014c0729688801f000409b8044800b0fbc00940018056029c000808d07de00a401f8309047d000613380a10056029c0078137000a29fc008824300764d1c3a6806329620d04185823300960414b40800102de3ad40204011848600e401081370056029c0078795002200c402040118056029c09b800f0142001453f8579023e012a002c011048600ec2a180210096093401c82330ace0c2c3e0857d064e0fdc0ee803f2a82129449b886510ce0134020874d0c021d7435b86c311d6214c43090a50fae1a042d68005089e0ddc2a884f32a9e03f40948247052626d2008c243008e266c01d400f807e04dc0ac87c7070a0264008800f04ce06640e380b901461c842dc8639002a29fc3b883830262016c02484f3025204ac087856d1896261401a8081196500561218015008d004604c8459070a00fc09b948100ca00440148013025204ac00b805901ee06ac668808b00660172053c243015d015ea58824d007e06b4008807b11fa015c715409786360d040ab93470282018c14f84e1000d004e0138a7f1b7e064411580128057090c015403d807a37b203ac03f235601d446a83fd02ed01be0b8806f01e60a14069836909ca04cc053802280df01840374017805200fc00b9147012d029e0ba82248007000c16040a580060a8a050c00301d902660ba80f8812b000c09c408d82ea084203bc00308b501ce00182ac80e3000c058406d800612c2034c003096501960ba81e280c7000c0e9405d80060a9a02dc1751765015600191e280a705d4a0840518006437a027c00321b9013600189568097000c538404780062972022c003150101060018a468077000c563403980062b22015c0031589009600186de8043000c54f4005817604fc12580bb017a001440380a50821007e35e857d07ee0234581401b81420b9a00cc273037a40fa00bc0550275004e0c883cd20c500460ba8070801703f40134009800641c483982d9028e1834b8780fe800f06040134003820203d406c80090006001c03b8173019e0044096833d02520334005817f03020aa4084803b016615244db804480170024003800300220cf4066800b009e014a008c137014e002c16b80030252002477f80d12029002e003810101ea05cc00180d9001205e40948111020e371414d81d50fc6011406e856e800f05d40058007000604ac094810101ea0364004801100b6004c059937b01de044c03b8173012a07e45c888790fd2126c061866502be018c2ac40138012000c08080f50016004402d80070252004c0ba819d02ae000c08080f50012030c14d9107065a16ec8c785591ae632c42228d4c802705d400181010196067409480f5002e036400480dd015a030c0318225231e16ec07840118202535403b400b800604a4081400780120404154817f01ea005c03b804b070603c2001c175020203d400b80d9032a029c00486e50036011c0af8173018a001c00880190016004c020937b08064a441438003036a06bc00f86d501e25a2c95d85f70b5e185401087c7031e15640ed80e101ce052c8bc8a7f00560974012402182ea040407a8017003e03c400886d500060064062800708064dec03b8173008e057c05386272d9e15c42ac80e1026e029c08b8254803f004408080f50012001c00580410026006c0b99291050e036400181af014e005c03b80cf004204dc0398217015201b401c867901864dec00f8001020a1dac53484611d85007e0808017014e134a001c0110032040407a80c5000e100c0b98077008e057c00f80cf004205d408080f501b20cf4039821b037e000c2f697070ab20dec38e81ee803f004436a804d031e007a026c011020203d406280d902e6005c07886150daa09a4004801300364a4406180650cf1008609684a301ee126493a401180420044003810101ea05cc023815f0036005c05380d9009a045c631810b00a206bc19c8115057d0146080801b008e057c00380f502e6008408b8c630216031400b8339018e0ad2026c007009a02cc0049668809b05d40108011000e040407a8173008e057c00d8017022e318c0268571023a1562026c007020201dc00d80f529aa5abc07d40218022040400d8017014e) (q (ReplayFast.packedGroup 4 0xbc200ac001000e2a14394804514f619ecaad88ff114212dc04e817f1eca01547b14013808a090450480f713ce0b9c03c400f8002000c53f800f01d6004c0228a7b0d2a2a12009c001005e0046121803a801f29fc001800d001e14a4008800100062a145328759020a024a008c0010486012c41b803a801f001c00180bf0d6a3dc400985f0800700440078a7b000601f40038001008a29f4043808e8023003c050800d0002003c1218021000601f401c8515063a0044161804b2bc229fc00a80db00310056000800700fa00e400882c300961d5c18e817f212619740028239067a00740e7898502aa0b9c0f894e50d260bdc5d681692d5e300a008c0df2029000e0078003016a099c00080b301ee01142f88a7b0be614542ca81431cbd000e0008515001e005407b800314fe00440098f690246050c06b8f5e8007001c07b801705ae407406f8f4502fe000c80a401781ee0444013817f00263da200ac00101ee01142f88a7b0a2a11c47af81431ed1004e121806c8023000441290a32766090c01c400f801e0114a40823d0039003ea4082668017002c01b400980f6001c1f2800f004e002406c80950022499c087811124625b3c91384e90155004600380950c2601c406c8027001223f4030923103720ce415b922707c1003e00083e5062a) (ReplayFast.packedGroup 3 0x26e000400e823d04720112000c0010006001c002800b0002209c8528243290600ea002c007000a000c004818114fe090c0008069040200e2004c001000e000c3e48009007642b44cd8837064a011c0258215008100261218007800200140018515000e06040048044800f000428a8003150a01140028a7f06fa00240038a51008a05c453e8469012e00040038a7f150a1ca454390870eaa5b3c91d9088800b000c0078011000220dc121800d000a00b4025400f8002003c001804514f62a1428a867b0e52556c48088870482282400980150be214a404484550036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34656 : (runProg 6 (evenMask 217) (s34656,get4 s34656 0) p34656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7697 u28 28),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),(R (R Z5073 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),Z5775,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),Z6842,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z183,Z3653,Z7808,Z183⟩,⟨Z1353,(R (R Z5144 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2073,(R Z6060 u28 28),Z2073,Z2073⟩,⟨Z2751,Z6953,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z516 12),Z3877,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1497 93),(R Z5355 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6512 u28 28),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2872,Z7128,Z2872,Z2872⟩⟩,⟨⟨Z971,Z4272,Z971,Z971⟩,⟨Z1791,Z5526,Z1791,Z1791⟩,⟨(R u109 Z2411 109),(R Z6720 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3044,(R Z7346 u28 28),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3401,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),(R (R Z5090 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨Z2626,(R (R Z6862 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1390,(R (R Z5162 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u42 Z2146 42),Z6136,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2776,(R Z6990 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4134 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1552 u78 78),(R Z5382 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2274,(R (R Z6565 u64 64) u128 128),Z2274,Z2274⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z999,Z4322,Z999,Z999⟩,⟨Z1825,Z5581,Z1825,Z1825⟩,⟨(R u80 Z2474 80),(R (R Z6747 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3081,(R (R Z7382 u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,Z7748,(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1983,Z5886,Z1983,Z1983⟩,⟨Z2666,Z6888,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1440,(R (R Z5185 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2199,Z6212,Z2199,Z2199⟩,⟨Z2797,Z7012,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4156 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5414,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2306 45),Z6612,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2993 u106 106),(R Z7242 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z1038 u88 88),Z4472,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1844,Z5662,Z1844,Z1844⟩,⟨(R u113 Z2515 113),(R Z6768 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7536,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,Z7780,(R u65 Z116 65)⟩,⟨(R Z1328 u28 28),(R (R Z5125 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u8 Z2034 8),Z6000,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2705,Z6911,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z5324,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2225,Z6288,Z2225,Z2225⟩,⟨(R Z2838 u103 103),Z7059,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z927,(R (R Z4179 u14 14) u78 78),Z927,Z927⟩,⟨(R u42 Z1729 42),Z5462,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u45 Z2332 45),Z6660,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,Z7272,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z1099 24),Z4588,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1860,(R Z5717 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z6811,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u128 128),Z7597,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u24 Z1149 24),(R (R Z5077 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1936,Z5779,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6848,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3674,(R (R Z7817 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1357,(R (R Z5148 u14 14) u78 78),Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z6076,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2757,Z6962,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z551 79),Z3882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1502 29),Z5362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2251 12),(R Z6528 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2889 u88 88),Z7137,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z981,Z4280,Z981,Z981⟩,⟨(R Z1812 u103 103),Z5532,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3048,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7734,(R u1 Z39 1)⟩,⟨Z1200,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1200,Z1200⟩,⟨Z1966,Z5815,Z1966,Z1966⟩,⟨Z2650,Z6867,Z2650,Z2650⟩⟩,⟨⟨Z283,Z3722,Z283,Z283⟩,⟨Z1395,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1395,Z1395⟩,⟨(R u42 Z2151 42),Z6152,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2780,Z6994,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4139 u14 14) u78 78),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1564 29),Z5387,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6572,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u42 Z2958 42),(R (R Z7187 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4338 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1829,Z5605,Z1829,Z1829⟩,⟨(R u49 Z2490 49),(R Z6753 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3088,(R Z7490 u28 28),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R (R Z7758 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R (R Z5112 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,(R (R Z5950 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2670,Z6893,Z2670,Z2670⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3767,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1446,(R (R Z5189 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2209,Z6228,Z2209,Z2209⟩,⟨Z2809,Z7017,Z2809,Z2809⟩⟩,⟨⟨Z883,(R (R Z4166 u14 14) u78 78),Z883,Z883⟩,⟨(R u80 Z1644 80),Z5425,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2315 109),(R (R Z6625 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2997 u106 106),Z7249,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z1042,Z4532,Z1042,Z1042⟩,⟨Z1848,Z5674,Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z6772,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7547,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7786 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1333 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u8 Z2040 8),Z6012,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2719 113),Z6915,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3850,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1477 29),Z5330,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2232,(R Z6408 u28 28),Z2232,Z2232⟩,⟨Z2843,Z7082,Z2843,Z2843⟩⟩,⟨⟨Z932,(R (R Z4184 u14 14) u78 78),Z932,Z932⟩,⟨Z1751,Z5495,Z1751,Z1751⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,(R (R Z7277 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z1864,(R Z5730 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z6829 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3228,Z7607,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R Z7708 u28 28),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z5082 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1946,Z5787,Z1946,Z1946⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z218,Z3680,(R (R Z7831 u64 64) u128 128),Z218⟩,⟨Z1380,(R (R Z5153 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z6092,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2768,Z6966,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1509 29),Z5368,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u42 Z2256 42),Z6540,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u49 Z2895 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z986,Z4300,Z986,Z986⟩,⟨(R Z1817 u103 103),(R Z5543 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6737 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3052,(R (R Z7361 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R (R Z7740 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5099 u14 14) u78 78),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1970,(R Z5835 u103 103),Z1970,Z1970⟩,⟨Z2654,(R (R Z6877 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R Z296 u72 72),Z3738,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1402,Z1402⟩,⟨(R u42 Z2157 42),(R (R Z6168 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2784,Z7001,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z4144 u14 14) u78 78),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1581 93),(R Z5394 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2968,Z7219,Z2968,Z2968⟩⟩,⟨⟨Z1024,Z4362,Z1024,Z1024⟩,⟨Z1833,(R Z5628 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z6757,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,(R Z7516 u28 28),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,Z7769,(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2000,Z5968,Z2000,Z2000⟩,⟨Z2674,Z6901,Z2674,Z2674⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3794,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1454,Z5313,Z1454,Z1454⟩,⟨Z2213,(R Z6252 u28 28),Z2213,Z2213⟩,⟨Z2820,(R (R Z7026 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z906,(R (R Z4170 u14 14) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2320 109),Z6636,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3002,Z7257,Z3002,Z3002⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4560 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,(R Z5683 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z6797,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3176,(R (R Z7563 u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7797,(R u65 Z130 65)⟩,⟨Z1342,(R (R Z5134 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u8 Z2046 8),(R (R Z6025 u64 64) u128 128),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2734,Z6923,Z2734,Z2734⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3860,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1485 93),Z5337,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,Z6432,Z2238,Z2238⟩,⟨(R u24 Z2850 24),(R (R Z7106 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z958,Z4254,Z958,Z958⟩,⟨Z1761,Z5503,Z1761,Z1761⟩,⟨Z2382,Z6696,Z2382,Z2382⟩,⟨Z3033,(R (R Z7291 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1131,(R Z4644 u103 103),Z1131,Z1131⟩,⟨Z1868,Z5748,Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R Z6833 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3370,(R Z7715 u28 28),(R u65 Z28 65)⟩,⟨Z1192,(R (R Z5086 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1954,(R Z5795 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R (R Z7848 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1384 u28 28),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2128 109),Z6108,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,(R Z6984 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4128 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1530 93),Z5378,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2260 12),Z6552,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2933 113),Z7156,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z992,Z4312,Z992,Z992⟩,⟨Z1821,Z5555,Z1821,Z1821⟩,⟨Z2466,Z6741,Z2466,Z2466⟩,⟨(R (R Z3075 u28 28) u64 64),Z7370,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7744,(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5103 u14 14) u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1974,Z5866,Z1974,Z1974⟩,⟨Z2662,(R (R Z6883 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1409,(R (R Z5181 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u42 Z2162 42),Z6196,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2789,Z7007,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4150 u14 14) u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5407,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2301 45),(R (R Z6597 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,(R Z7238 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z1031,Z4380,Z1031,Z1031⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6761,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3102,Z7525,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,Z7773,(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z5989,Z2030,Z2030⟩,⟨Z2678,Z6907,Z2678,Z2678⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3811,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1463 u76 76),(R Z5319 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨(R Z2834 u103 103),(R (R Z7036 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z922,(R (R Z4174 u14 14) u78 78),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6649 u64 64) u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3009,Z7265,Z3009,Z3009⟩⟩,⟨⟨(R u93 Z1088 93),Z4578,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z5701,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z6807 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,Z7589,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3644,Z7803,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1346,(R (R Z5138 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2051,Z6035,Z2051,Z2051⟩,⟨Z2744,Z6946,Z2744,Z2744⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3873,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),Z5349,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,(R (R Z6448 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u24 Z2859 24),(R Z7121 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z967,Z4264,Z967,Z967⟩,⟨Z1770,Z5509,Z1770,Z1770⟩,⟨(R u45 Z2393 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3038,(R (R Z7331 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z1141,Z4712,Z1141,Z1141⟩,⟨(R u45 Z1879 45),(R Z5753 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3260 u128 128),(R Z7689 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R Z7698 u28 28),(R u1 Z6 1)⟩,⟨Z1146,(R (R Z5074 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5776,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z6843,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3656,(R (R Z7811 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1354,(R (R Z5145 u14 14) u78 78),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z6064,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2753,Z6954,Z2753,Z2753⟩⟩,⟨⟨(R u12 Z520 12),Z3878,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5357,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2248,(R Z6516 u28 28),Z2248,Z2248⟩,⟨Z2878,Z7129,Z2878,Z2878⟩⟩,⟨⟨Z972,Z4274,Z972,Z972⟩,⟨Z1799,Z5527,Z1799,Z1799⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6721,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3045,(R Z7347 u28 28),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3403,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),(R (R Z5091 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1963,Z5808,Z1963,Z1963⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z251 8),Z3715,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1391,(R (R Z5163 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u42 Z2147 42),Z6140,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2777,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4135 u14 14) u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5384,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2276,(R (R Z6567 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u42 Z2949 42),Z7180,(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R u24 Z1001 24),Z4326,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1826,Z5584,Z1826,Z1826⟩,⟨(R u80 Z2476 80),Z6748,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3082,(R (R Z7387 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R (R Z7753 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5109 u14 14) u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1984,Z5902,Z1984,Z1984⟩,⟨Z2667,(R Z6890 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1441,(R (R Z5186 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2203,Z6216,Z2203,Z2203⟩,⟨Z2801,Z7014,Z2801,Z2801⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,⟨(R u45 Z2312 45),Z6616,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2994,(R Z7245 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z1039,Z4476,Z1039,Z1039⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z6769,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7538 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7781 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1329 u28 28),(R (R Z5126 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u8 Z2037 8),Z6001,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2708 113),Z6912,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5326,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2229,(R (R Z6292 u64 64) u128 128),Z2229,Z2229⟩,⟨(R Z2839 u103 103),Z7061,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z928,(R (R Z4180 u14 14) u78 78),Z928,Z928⟩,⟨(R u42 Z1730 42),Z5464,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6664,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3023,Z7273,Z3023,Z3023⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4592 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1861,Z5719,Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3208 u128 128),Z7598,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R Z7705 u28 28),(R u65 Z21 65)⟩,⟨(R u24 Z1154 24),(R (R Z5078 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6849,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3675,(R (R Z7822 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨Z1358,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z6080,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2762,Z6963,Z2762,Z2762⟩⟩,⟨⟨Z554,Z3883,Z554,Z554⟩,⟨(R u29 Z1504 29),Z5363,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2252 12),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7138,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z983,Z4292,Z983,Z983⟩,⟨(R Z1813 u103 103),Z5538,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,Z6731,Z2435,Z2435⟩,⟨Z3049,Z7353,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z7735,(R u1 Z40 1)⟩,⟨(R u24 Z1203 24),(R (R Z5096 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,(R Z5824 u103 103),Z1967,Z1967⟩,⟨Z2651,(R (R Z6868 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨Z1396,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1396,Z1396⟩,⟨(R u42 Z2152 42),Z6156,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2781,Z6995,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4140 u14 14) u78 78),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1566 29),Z5388,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6573,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2959,Z7208,Z2959,Z2959⟩⟩,⟨⟨Z1017,Z4354,Z1017,Z1017⟩,⟨Z1830,Z5606,Z1830,Z1830⟩,⟨(R u49 Z2499 49),Z6754,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3092,Z7492,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z87,Z3566,(R (R Z7762 u64 64) u128 128),Z87⟩,⟨(R u29 Z1266 29),(R (R Z5113 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,Z5956,Z1996,Z1996⟩,⟨Z2671,Z6894,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z357 8),Z3773,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1448,(R (R Z5190 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2210,(R (R Z6229 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2815,Z7020,Z2815,Z2815⟩⟩,⟨⟨Z900,(R (R Z4167 u14 14) u78 78),Z900,Z900⟩,⟨(R (R Z1654 u88 88) u128 128),Z5426,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2316 109),(R (R Z6627 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2998 u106 106),Z7250,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u29 Z1044 29),Z4538,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,Z5676,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7549,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R (R Z7793 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1335,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1335,Z1335⟩,⟨(R u8 Z2043 8),Z6016,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2720 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u29 Z1478 29),Z5334,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨(R u24 Z2844 24),(R (R Z7094 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z933,(R (R Z4186 u14 14) u78 78),Z933,Z933⟩,⟨Z1754,Z5496,Z1754,Z1754⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R (R Z7282 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z1120,(R Z4628 u103 103),Z1120,Z1120⟩,⟨Z1865,Z5740,Z1865,Z1865⟩,⟨(R u113 Z2554 113),(R Z6830 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3232 u64 64),Z7609,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3361,(R Z7710 u28 28),(R u65 Z25 65)⟩,⟨Z1186,(R (R Z5083 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R (R Z7832 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),(R (R Z5154 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2096 45),Z6096,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2769,(R (R Z6970 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z562 u76 76),Z3958,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1526 u14 14),Z5369,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6541,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u113 Z2921 113),Z7145,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z988,Z4302,Z988,Z988⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),Z6738,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3054,Z7362,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7741,(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5100 u14 14) u78 78),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1971,Z5853,Z1971,Z1971⟩,⟨Z2659,Z6878,Z2659,Z2659⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3739,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,(R (R Z5178 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u42 Z2158 42),Z6172,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2785,Z7002,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4146 u14 14) u78 78),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5396 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2298 45),Z6588,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z7220,Z2973,Z2973⟩⟩,⟨⟨Z1025,Z4364,Z1025,Z1025⟩,⟨Z1834,(R Z5629 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z6758,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u128 128),(R Z7517 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7770,(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z5976,Z2001,Z2001⟩,⟨Z2675,Z6903,Z2675,Z2675⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3797,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1457,Z5316,Z1457,Z1457⟩,⟨Z2214,Z6256,Z2214,Z2214⟩,⟨Z2822,(R (R Z7030 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z907,(R (R Z4171 u14 14) u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),Z6640,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3003,Z7258,Z3003,Z3003⟩⟩,⟨⟨(R u93 Z1077 93),Z4566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6799,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z7799,Z139⟩,⟨Z1343,(R (R Z5135 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u8 Z2048 8),(R (R Z6028 u64 64) u128 128),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2736,Z6925,Z2736,Z2736⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3861,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),Z5339,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,Z6436,Z2239,Z2239⟩,⟨Z2852,(R Z7118 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z959,Z4256,Z959,Z959⟩,⟨(R Z1762 u106 106),Z5504,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u45 Z2383 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,(R (R Z7319 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1138,(R Z4648 u103 103),Z1138,Z1138⟩,⟨Z1869,Z5750,Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z6834 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3237,(R (R Z7622 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3394,(R Z7716 u28 28),(R u65 Z29 65)⟩,⟨Z1193,(R (R Z5087 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z6858,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1385 u28 28),(R (R Z5159 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2773,(R Z6985 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4130 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),Z5379,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u12 Z2261 12),Z6556,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2934 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z993,Z4314,Z993,Z993⟩,⟨Z1822,(R Z5562 u103 103),Z1822,Z1822⟩,⟨(R u80 Z2468 80),Z6742,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7371,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7745,(R u65 Z64 65)⟩,⟨(R u24 Z1216 24),(R (R Z5104 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1975,Z5867,Z1975,Z1975⟩,⟨Z2663,Z6884,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z304 8),Z3759,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1410,(R (R Z5182 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨Z2792,(R (R Z7008 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4151 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5409,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2302 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2985,(R Z7239 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z1035,Z4382,Z1035,Z1035⟩,⟨Z1838,Z5654,Z1838,Z1838⟩,⟨(R u113 Z2512 113),Z6762,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3103 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,Z7774,(R u1 Z103 1)⟩,⟨Z1304,(R (R Z5122 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2031,Z5992,Z2031,Z2031⟩,⟨Z2679,Z6908,Z2679,Z2679⟩⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,⟨(R Z1464 u76 76),Z5321,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2222,Z6276,Z2222,Z2222⟩,⟨Z2835,Z7037,Z2835,Z2835⟩⟩,⟨⟨Z923,(R (R Z4175 u14 14) u78 78),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R (R Z6651 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3011,Z7266,Z3011,Z3011⟩⟩,⟨⟨Z1091,Z4580,Z1091,Z1091⟩,⟨Z1857,Z5704,Z1857,Z1857⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3202,Z7590,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3649,Z7805,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1347,(R (R Z5139 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2067,Z6036,Z2067,Z2067⟩,⟨Z2748,(R Z6948 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3874,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5350,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u42 Z2243 42),(R Z6496 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z2861 u64 64),(R Z7122 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z968,Z4266,Z968,Z968⟩,⟨Z1786,Z5518,Z1786,Z1786⟩,⟨(R u45 Z2394 45),Z6713,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3041,(R Z7343 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R Z1142 u88 88),Z4716,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),Z5757,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6839,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3261 u128 128),(R Z7691 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z7702 u28 28),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R (R Z5075 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z6845,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3671,(R (R Z7814 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,(R (R Z5146 u14 14) u78 78),Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z6068,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2754,(R (R Z6958 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z522 12),Z3880,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,Z5359,Z1500,Z1500⟩,⟨(R u12 Z2249 12),(R Z6520 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2887 u128 128),Z7131,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z979,Z4276,Z979,Z979⟩,⟨Z1800,Z5529,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z6723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3046,(R Z7350 u28 28),Z3046,Z3046⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R (R (R Z7732 u28 28) u64 64) u128 128),Z35⟩,⟨(R Z1198 u88 88),(R (R Z5092 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1964,Z5812,Z1964,Z1964⟩,⟨Z2645,Z6864,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z260 8),Z3716,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1393,(R (R Z5164 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u42 Z2149 42),Z6144,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2778,Z6992,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4136 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z5385,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2285,(R (R Z6568 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u42 Z2952 42),Z7181,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u24 Z1002 24),Z4332,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1827,Z5589,Z1827,Z1827⟩,⟨(R u80 Z2479 80),Z6750,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3086,(R (R Z7394 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7756,(R u65 Z69 65)⟩,⟨(R u24 Z1223 24),(R (R Z5110 u14 14) u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1987,Z5938,Z1987,Z1987⟩,⟨Z2668,Z6891,Z2668,Z2668⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3764,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1443,(R (R Z5187 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2205,Z6220,Z2205,Z2205⟩,⟨Z2804,(R (R Z7015 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5416,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2313 109),Z6620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2995 u106 106),(R (R (R Z7247 u28 28) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z1040 u88 88),Z4520,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,Z5670,Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z6770,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7545 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7784,(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),(R (R Z5127 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2038,Z6004,Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6913,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z5328,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2230,Z6384,Z2230,Z2230⟩,⟨Z2840,Z7066,Z2840,Z2840⟩⟩,⟨⟨Z930,(R (R Z4182 u14 14) u78 78),Z930,Z930⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6668,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3026,Z7275,Z3026,Z3026⟩⟩,⟨⟨(R u24 Z1108 24),Z4608,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1862,(R Z5728 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6815,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z7604 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R Z7706 u28 28),(R u65 Z22 65)⟩,⟨(R u24 Z1155 24),(R (R Z5079 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,Z5784,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z6850,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3677,(R (R Z7826 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨Z1359,(R (R Z5151 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨Z2763,Z6964,Z2763,Z2763⟩⟩,⟨⟨(R u79 Z555 79),Z3884,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1505 29),Z5364,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u42 Z2254 42),Z6533,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7139,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z984,Z4294,Z984,Z984⟩,⟨(R Z1814 u103 103),Z5539,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2456 u64 64),Z6734,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3050,Z7354,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,Z7738,(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5097 u14 14) u78 78),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1968,(R Z5829 u103 103),Z1968,Z1968⟩,⟨Z2652,(R (R Z6873 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3733,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1400,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1400,Z1400⟩,⟨(R u42 Z2153 42),Z6160,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2782,Z6996,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z4142 u14 14) u78 78),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1568 29),Z5389,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2293 u76 76),Z6576,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u42 Z2962 42),(R (R Z7214 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z1018,Z4356,Z1018,Z1018⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R u49 Z2505 49),Z6755,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3093,Z7494,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z88,Z3568,(R (R Z7765 u64 64) u128 128),Z88⟩,⟨(R u29 Z1267 29),(R (R Z5114 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1998,Z5960,Z1998,Z1998⟩,⟨Z2672,Z6896,Z2672,Z2672⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3774,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1450,(R (R Z5191 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2211,(R (R Z6231 u64 64) u128 128),Z2211,Z2211⟩,⟨Z2817,(R (R Z7021 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z904,(R (R Z4168 u14 14) u78 78),Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5427,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2318 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨Z1065,Z4555,Z1065,Z1065⟩,⟨Z1850,Z5677,Z1850,Z1850⟩,⟨Z2522,(R Z6795 u28 28),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7551 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R (R Z7795 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1336,(R (R Z5132 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2044,Z6020,Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z6918,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3857,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1483 29),Z5335,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨Z2846,(R Z7096 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z934,(R (R Z4187 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1759 u106 106),Z5498,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2363 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,(R (R Z7286 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z1127,(R Z4636 u103 103),Z1127,Z1127⟩,⟨Z1866,Z5742,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z6831 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3233 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3363,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1187,(R (R Z5084 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1951,(R Z5790 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2612 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R (R Z7841 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1382 u28 28),(R (R Z5155 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2121 109),(R (R Z6097 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,(R Z6982 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4125 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),Z5373,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6544,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u113 Z2927 113),Z7146,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z989,Z4306,Z989,Z989⟩,⟨Z1819,Z5550,Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),Z6739,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3060,Z7364,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7742,(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5101 u14 14) u78 78),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1972,Z5854,Z1972,Z1972⟩,⟨Z2660,(R (R Z6880 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z298 u78 78),Z3741,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,(R (R Z5179 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u42 Z2159 42),Z6184,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2786,Z7003,Z2786,Z2786⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4147 u14 14) u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1583 93),Z5404,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2299 45),Z6592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z7221,Z2976,Z2976⟩⟩,⟨⟨Z1029,Z4366,Z1029,Z1029⟩,⟨Z1835,Z5644,Z1835,Z1835⟩,⟨(R u113 Z2509 113),Z6759,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3100 u128 128),(R (R (R Z7521 u28 28) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7771,(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2002,Z5980,Z2002,Z2002⟩,⟨Z2676,Z6904,Z2676,Z2676⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3799,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1460 u76 76),Z5317,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2217,Z6260,Z2217,Z2217⟩,⟨Z2828,(R (R Z7033 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z920,(R (R Z4172 u14 14) u78 78),Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2323 109),Z6644,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3005,Z7259,Z3005,Z3005⟩⟩,⟨⟨(R u93 Z1082 93),Z4573,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5695,Z1854,Z1854⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z7582 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7801,Z141⟩,⟨Z1344,(R (R Z5136 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u8 Z2049 8),Z6032,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2742,Z6930,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3866,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1488 93),Z5342,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨(R u24 Z2853 24),(R Z7119 u28 28),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z960,Z4260,Z960,Z960⟩,⟨(R Z1763 u106 106),Z5505,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u45 Z2384 45),Z6704,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3035,Z7323,Z3035,Z3035⟩⟩,⟨⟨Z1139,Z4680,Z1139,Z1139⟩,⟨Z1870,Z5751,Z1870,Z1870⟩,⟨Z2574,(R Z6836 u28 28),Z2574,Z2574⟩,⟨(R Z3258 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3395,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1194,(R (R Z5088 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1957,Z5803,Z1957,Z1957⟩,⟨(R u113 Z2616 113),Z6859,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,(R (R Z5160 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u42 Z2138 42),(R Z6128 u28 28),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2774,(R Z6986 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4131 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5380,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u12 Z2262 12),Z6560,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2939 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z995 24),Z4316,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1823,Z5578,Z1823,Z1823⟩,⟨(R u80 Z2470 80),Z6743,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7375,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7746,(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5105 u14 14) u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1976,Z5869,Z1976,Z1976⟩,⟨Z2664,Z6885,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z307 8),Z3760,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1411,(R (R Z5183 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2197,Z6204,Z2197,Z2197⟩,⟨Z2795,Z7010,Z2795,Z2795⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4152 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5412,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2303 45),Z6604,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2987,(R Z7240 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R Z1036 u88 88),Z4384,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1840,Z5657,Z1840,Z1840⟩,⟨(R u113 Z2513 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3104 u128 128),Z7533,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R (R Z7775 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z5123 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2032,Z5993,Z2032,Z2032⟩,⟨Z2680,Z6909,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5322,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨(R Z2836 u103 103),(R Z7042 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z924,(R (R Z4176 u14 14) u78 78),Z924,Z924⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6652 u64 64) u128 128),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3012,Z7268,Z3012,Z3012⟩⟩,⟨⟨Z1095,Z4584,Z1095,Z1095⟩,⟨Z1858,Z5705,Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3205 u128 128),Z7591,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3651,Z7806,(R u12 Z161 12)⟩,⟨Z1348,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨Z2068,Z6040,Z2068,Z2068⟩,⟨Z2749,Z6950,Z2749,Z2749⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5352,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 Z2244 42),(R Z6504 u28 28),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2867,(R Z7126 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z969,Z4268,Z969,Z969⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u45 Z2396 45),Z6714,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3042,(R Z7344 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R Z1143 u88 88),Z4720,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5764 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z6840,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3263,(R Z7694 u28 28),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R Z7703 u28 28),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z5076 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1930,Z5778,Z1930,Z1930⟩,⟨(R u49 Z2589 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3672,(R (R Z7816 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1356,(R (R Z5147 u14 14) u78 78),Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z6072,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2755,Z6961,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z550 79),Z3881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1501 29),Z5360,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2250,(R Z6524 u28 28),Z2250,Z2250⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z980,Z4277,Z980,Z980⟩,⟨Z1811,Z5531,Z1811,Z1811⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6724,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3047,(R Z7351 u28 28),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7733,(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),(R (R Z5093 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1965,Z5814,Z1965,Z1965⟩,⟨Z2649,Z6865,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z263 8),Z3719,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1394,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1394,Z1394⟩,⟨(R u42 Z2150 42),Z6148,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2779,Z6993,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4138 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5386,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6569,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u42 Z2956 42),Z7182,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z1005,Z4336,Z1005,Z1005⟩,⟨Z1828,(R Z5590 u103 103),Z1828,Z1828⟩,⟨(R Z2482 u128 128),Z6751,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3087,(R (R Z7396 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,Z7757,(R u65 Z70 65)⟩,⟨Z1254,(R (R Z5111 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1989,Z5942,Z1989,Z1989⟩,⟨Z2669,Z6892,Z2669,Z2669⟩⟩,⟨⟨(R u8 Z354 8),Z3765,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1444,(R (R Z5188 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2206,Z6224,Z2206,Z2206⟩,⟨Z2807,Z7016,Z2807,Z2807⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),Z5420,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2314 109),Z6624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2996 u106 106),Z7248,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4524 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6771,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7546,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7785,(R u65 Z125 65)⟩,⟨(R Z1331 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u8 Z2039 8),Z6008,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2714 113),Z6914,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1475 29),Z5329,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2231,(R (R Z6400 u64 64) u128 128),Z2231,Z2231⟩,⟨Z2841,(R (R Z7067 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z931,(R (R Z4183 u14 14) u78 78),Z931,Z931⟩,⟨Z1750,(R Z5487 u103 103),Z1750,Z1750⟩,⟨(R u45 Z2337 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,Z7276,Z3028,Z3028⟩⟩,⟨⟨(R u24 Z1111 24),Z4616,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1863,(R Z5729 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,Z7606,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R Z7707 u28 28),(R u65 Z23 65)⟩,⟨Z1161,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1161,Z1161⟩,⟨Z1945,Z5785,Z1945,Z1945⟩,⟨(R u113 Z2603 113),Z6851,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3679,(R (R Z7829 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1360,(R (R Z5152 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6088,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2764,Z6965,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),(R Z5365 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6536,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7143,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z985,Z4297,Z985,Z985⟩,⟨Z1815,Z5542,Z1815,Z1815⟩,⟨(R Z2457 u16 16),Z6735,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3051,Z7356,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7739,(R u1 Z42 1)⟩,⟨(R u24 Z1205 24),(R (R Z5098 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1969,(R Z5834 u103 103),Z1969,Z1969⟩,⟨Z2653,Z6875,Z2653,Z2653⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3735,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1401,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1401,Z1401⟩,⟨(R u42 Z2156 42),Z6164,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2783,(R (R Z7000 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4143 u14 14) u78 78),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1580 93),(R Z5393 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6580,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u42 Z2965 42),Z7218,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z1023,Z4358,Z1023,Z1023⟩,⟨Z1832,Z5621,Z1832,Z1832⟩,⟨(R u113 Z2506 113),Z6756,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3094,(R (R Z7500 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R (R Z7767 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,Z5964,Z1999,Z1999⟩,⟨Z2673,(R (R Z6900 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z360 8),Z3793,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1452,(R (R Z5192 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2212,(R (R Z6232 u64 64) u128 128),Z2212,Z2212⟩,⟨Z2818,Z7024,Z2818,Z2818⟩⟩,⟨⟨Z905,(R (R Z4169 u14 14) u78 78),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),Z6632,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,(R (R Z7256 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5679,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z6796,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R (R Z7556 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R Z7796 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1337,(R (R Z5133 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u8 Z2045 8),Z6024,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2731,(R Z6921 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z473 12),Z3858,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1484 93),Z5336,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R u24 Z2847 24),Z7101,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z936,(R (R Z4188 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1760 u106 106),Z5500,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6692,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3032,(R (R Z7289 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1128,(R Z4640 u103 103),Z1128,Z1128⟩,⟨Z1867,Z5747,Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6832 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),Z7612,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3368,(R Z7712 u28 28),(R u65 Z27 65)⟩,⟨Z1190,(R (R Z5085 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1953,(R Z5792 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2613 113),Z6856,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R (R Z7842 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1383 u28 28),(R (R Z5156 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2122 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,(R Z6983 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4126 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1528 93),Z5376,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2259,Z6548,Z2259,Z2259⟩,⟨(R u113 Z2928 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z990 24),Z4310,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1820,Z5553,Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),Z6740,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3066,(R (R Z7369 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7743,(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5102 u14 14) u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨Z2661,(R (R Z6882 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3756,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,(R (R Z5180 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u42 Z2160 42),(R Z6192 u28 28),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2787,Z7004,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4148 u14 14) u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1590 93),Z5405,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2300 45),Z6596,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R (R Z7226 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z1030,Z4378,Z1030,Z1030⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨(R u113 Z2510 113),Z6760,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3101 u128 128),Z7522,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7772,(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,(R Z5988 u28 28),Z2003,Z2003⟩,⟨Z2677,(R Z6906 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3808,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1462 u76 76),Z5318,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨Z2831,(R (R Z7035 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z921,(R (R Z4173 u14 14) u78 78),Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3006,(R (R Z7264 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,Z5699,Z1855,Z1855⟩,⟨(R u49 Z2528 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3642,(R (R Z7802 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1345,(R (R Z5137 u14 14) u78 78),Z1345,Z1345⟩,⟨(R u8 Z2050 8),Z6033,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2743,(R (R Z6931 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3868,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1489 93),Z5347,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u24 Z2856 24),(R Z7120 u28 28),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z962,Z4262,Z962,Z962⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u45 Z2385 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,Z7326,Z3037,Z3037⟩⟩,⟨⟨Z1140,Z4709,Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z5752,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R Z6837 u28 28),Z2575,Z2575⟩,⟨(R Z3259 u128 128),(R Z7688 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3399,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),(R (R Z5089 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1960,Z5804,Z1960,Z1960⟩,⟨(R u113 Z2617 113),Z6860,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3708,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1388,(R (R Z5161 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u42 Z2144 42),Z6132,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2775,(R Z6987 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4132 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),Z5381,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2273,Z6564,Z2273,Z2273⟩,⟨Z2942,(R (R Z7166 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u24 Z996 24),Z4318,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1824,Z5580,Z1824,Z1824⟩,⟨Z2472,Z6745,Z2472,Z2472⟩,⟨Z3080,(R (R Z7376 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R (R Z7747 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5106 u14 14) u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1978,Z5872,Z1978,Z1978⟩,⟨Z2665,Z6887,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z310 8),Z3761,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,(R (R Z5184 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨Z2796,Z7011,Z2796,Z2796⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4155 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),Z5413,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2305 45),Z6608,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2990,(R Z7241 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R Z1037 u88 88),Z4406,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1843,Z5660,Z1843,Z1843⟩,⟨(R u113 Z2514 113),Z6766,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,Z7534,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7776,(R u65 Z115 65)⟩,⟨Z1327,(R (R Z5124 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2033,Z5996,Z2033,Z2033⟩,⟨(R u49 Z2682 49),Z6910,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5323,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨(R Z2837 u103 103),(R Z7057 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z926,(R (R Z4178 u14 14) u78 78),Z926,Z926⟩,⟨(R u42 Z1723 42),Z5461,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R (R Z7271 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u24 Z1096 24),Z4586,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1859,Z5707,Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6810,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3206 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3652,(R (R Z7807 u64 64) u128 128),Z177⟩,⟨Z1349,(R (R Z5142 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2070,Z6048,Z2070,Z2070⟩,⟨Z2750,Z6952,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z515 12),Z3876,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1495 93),Z5354,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u42 Z2245 42),(R Z6508 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2869,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z970,Z4270,Z970,Z970⟩,⟨Z1789,(R Z5524 u103 103),Z1789,Z1789⟩,⟨(R u109 Z2409 109),Z6715,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,(R Z7345 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R Z1144 u88 88),Z4732,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z5774,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z6841,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34656 ok34656)
