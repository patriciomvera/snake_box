import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s32778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564391104576) (lf 129756868477032) (lf 57349)) (node (lf 26941189349391) (lf 94569274867756) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948557) (lf 9298122889031309770816) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 1130512371275055172) (lf 16980549813) (lf 16980549813))) (node (node (lf 4899020807) (lf 107214463893556) (lf 4899020807) (lf 4899020807)) (node (lf 65424767508503) (lf 8264925065921484406828) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 972854494452875272) (lf 3195139) (lf 3195139))) (node (node (lf 188435) (lf 139651063988296) (lf 188435) (lf 188435)) (node (lf 8389140541) (lf 864786790799114286) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 747682759824424974) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 9002749776382260445198) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113757855906) (lf 7527046286976412385308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307900154029) (lf 1130512369127571492) (lf 130307900154029) (lf 130307900154029)) (node (lf 3482023) (lf 972886382169604132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 139649252352126) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 98967321428020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449493) (lf 1008923970718318664) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 1130517868967493702) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988683) (lf 864791188510081078) (lf 11610988683) (lf 11610988683)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1130512367248523272) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 7674728314962298044424) (lf 3195149) (lf 3195149))) (node (node (lf 3825393685) (lf 16107724878) (lf 3825393685) (lf 3825393685)) (node (lf 16980091053) (lf 8265060175009817395246) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1130534357884059662) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 118757188304916) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 9298023804341949300790) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 972885282792177702) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 1008900885470511148) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1144019869743693888) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 9371909871923351961676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306548920) (lf 1062963871671484496) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 11745222795) (lf 1144021519950659638) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 131952938696748) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 1130481581190922252) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 7305649320498383061004) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038557708) (lf 131956428505155) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 1144046258425413678) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 137998642249748) (lf 7986798663) (lf 7986798663)) (node (lf 3211601) (lf 118757322522646) (lf 3211601) (lf 3211601))) (node (node (lf 1400875) (lf 1080969474154692636) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1135007169977630774) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 138001863180336) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 878307490923020316) (lf 118761215098928) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 4764852231) (lf 918841538044854318) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 139649252048974) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 1144052852273938510) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054572732) (lf 130852286480488) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10134659219) (lf 1135012670153392192) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 7527082325669036064814) (lf 2056381) (lf 2056381)) (node (lf 1013431976714764496) (lf 936833944040112140) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375405) (lf 9076861010750892507148) (lf 3375405) (lf 3375405))) (node (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 918833285130944564) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 936833944711200790) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 7305658340891777351716) (lf 3195235) (lf 3195235))) (node (node (lf 59926403915789) (lf 963856087936253980) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 131954280824896) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 138005219033136) (lf 2007157) (lf 2007157)) (node (lf 1134992876326379548) (lf 8707800059272789360708) (lf 1134992876326379548) (lf 1134992876326379548))))) (node (node (node (node (lf 1106053) (lf 13087604808) (lf 1108015265201700972) (lf 1106053)) (node (lf 34637904994319) (lf 131952939434028) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 9371954901322555981888) (lf 5839151123) (lf 5839151123)) (node (lf 69826975031351) (lf 138003206406212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 92368171745412) (lf 1008905283517022260) (lf 92368171745412) (lf 92368171745412)) (node (lf 93694038668630720082395158) (lf 7084360466799689891884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 698140414741495816) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 972859992011096072) (lf 3326211) (lf 3326211))) (node (node (lf 3691175955) (lf 1008918473160097859) (lf 3691175955) (lf 3691175955)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1130504671069667342) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 891790796242944014) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 117661100425350) (lf 1080987067951611956) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104396091597) (lf 1062939682415673380) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342709) (lf 9076689887159191650340) (lf 3342709) (lf 3342709)))) (node (node (node (lf 872488965) (lf 783720897659125804) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 1135006073419169844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691524) (lf 131956428505160) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310421687) (lf 138001997692998) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13758603405) (lf 100060793167926) (lf 13758603405) (lf 13758603405)) (node (lf 9076626847213796245654) (lf 9371810775139363586092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2072797) (lf 138003205914632) (lf 2072797) (lf 2072797)) (node (lf 3244303) (lf 972886380290555912) (lf 3244303) (lf 3244303))) (node (node (lf 153933104447496) (lf 139651063988302) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592311) (lf 963865983540903982) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 1130485979774369812) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 738672805482364950) (lf 3211591) (lf 3211591))) (node (node (lf 8486285992611741450374) (lf 7527091322972686172188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1008906378532159542) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735787) (lf 137999850209318) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441023) (lf 118758396723238) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 131952938606636) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 123156577386568) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1135039061183922252) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040507) (lf 1130537660848177232) (lf 1040507) (lf 1040507))) (node (node (lf 1171597) (lf 918841539252813888) (lf 1171597) (lf 1171597)) (node (lf 12416622761) (lf 1080981569856520236) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 1130485979237498892) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 891789696731316236) (lf 3522847) (lf 3522847))) (node (node (lf 157236471185422) (lf 1135030264486920288) (lf 157236471185422) (lf 157236471185422)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1130537656821645332) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 972878684648570902) (lf 3424599) (lf 3424599))) (node (node (lf 15772000427) (lf 85767142047772) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 9298122883533751631926) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124990160) (lf 138002668585008) (lf 132507124990160) (lf 132507124990160)) (node (lf 918841536836894748) (lf 130856380121136) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 9597689991) (lf 1008901980485607470) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 1144031964371599446) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 1135039061855010902) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 135250333057128) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1220629) (lf 1144019866924638272) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 1080962878292787246) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 137998105378828) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 675618012652552206) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 819747501627588636) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 131953475518516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726059) (lf 137998776467478) (lf 15906726059) (lf 15906726059)) (node (lf 3228009) (lf 9076545771971115532324) (lf 3228009) (lf 3228009))) (node (node (lf 95119232770189) (lf 1144000075715428380) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 7896125303430559924288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675403390463279156) (lf 1130512370469748792) (lf 1675403390463279156) (lf 1675403390463279156)) (node (lf 1144000075715338268) (lf 9076861041537218084932) (lf 1144000075715338268) (lf 1144000075715338268))))) (node (node (node (node (lf 1597573) (lf 117660831776854) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 918829992770109486) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 112155421147208) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086115580952630) (lf 1130533261996294212) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7453250302387237781643) (lf 131954483036212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 1080962878158569516) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 1130494775062216712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 891787497708060680) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 1135019267223158860) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 918829986596061230) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1130512367651176462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 972891878251429902) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192639614982) (lf 783712101901647900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 1144046258828066868) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 91269867372582) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309943) (lf 9002947946860493013028) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 1369129474381430828) (lf 1008906383364194358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269451923604) (lf 139654083887176) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372058511608756486326) (lf 1130534361642156102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7527046286980775231620) (lf 1008906378532118582) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558581) (lf 131952938647596) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 1130533257969762312) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 118756383457288) (lf 3424537) (lf 3424537))) (node (node (lf 1286299) (lf 131955757965398) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8265105211006091182126) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1130504671472320532) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 738672809240461334) (lf 3375437) (lf 3375437))) (node (node (lf 92919941079177) (lf 1080963976596471836) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 7896125297933001785398) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 1130534359494672422) (lf 140203907735727) (lf 140203907735727)) (node (lf 92369916755996) (lf 891820483057057840) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 7231862348606289805445) (lf 1135014320024813612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864341) (lf 1008918477992099916) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 131955757334606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 16846094440) (lf 2056435) (lf 2056435))) (node (node (lf 1712271) (lf 963875879145463872) (lf 1712271) (lf 1712271)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 85221546786828) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 972885281047347212) (lf 3309861) (lf 3309861))) (node (node (lf 1581213) (lf 138554572562556) (lf 1581213) (lf 1581213)) (node (lf 12953559225) (lf 864790089333997620) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 1130494776001740822) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 9076626829067826954262) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 1134992876326420508) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9371954895824997842998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 16845176880) (lf 1990771) (lf 1990771)) (node (lf 963856087936163868) (lf 882806689014251576) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 10134610055) (lf 1135002774548742190) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 138554572603516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 1144046261780856928) (lf 680011) (lf 680011)) (node (lf 1148555359906676926) (lf 1099008061853302892) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557007381) (lf 13086867528) (lf 3557007381) (lf 3557007381)) (node (lf 1400987) (lf 819750794525327406) (lf 1400987) (lf 1400987)) (node (lf 942115) (lf 1098963530625744908) (lf 942115) (lf 942115)) (node (lf 3211569) (lf 6125057700878335901710) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 1008898685977493532) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 8265060178308352278580) (lf 15369609413) (lf 15369609413)) (node (lf 68726792478797) (lf 1130534358420930582) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391851) (lf 90166933192740) (lf 3391851) (lf 3391851))) (node (node (lf 130303739076749) (lf 1080987066340999196) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 9371864829330008408128) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980549875) (lf 101165472481336) (lf 16980549875) (lf 16980549875)) (node (lf 95668787241006) (lf 118760544206918) (lf 95668787241006) (lf 95668787241006))))) (node (node (node (node (lf 1597575) (lf 16107503779) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 1135002774884286510) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482329) (lf 1144026463994478664) (lf 16443482329) (lf 16443482329)) (node (lf 16577880247) (lf 1130537660042870852) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217805837) (lf 1144013272338382900) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 1080963977670213676) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1130504670667014152) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 7305739390291907379208) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 117660831105102) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 1135002771931070510) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 85221681463310) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 972859992816402452) (lf 3506497) (lf 3506497))) (node (node (lf 127005338443943) (lf 1080959578549895196) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 864791189248278582) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855504637150434525356) (lf 1130511269750145062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3219847) (lf 1098968476817358884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 918828892922937388) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 963875884648546368) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1135019264605536332) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443449529) (lf 118761215713360) (lf 16443449529) (lf 16443449529))) (node (node (lf 3154239495) (lf 1135007169977540662) (lf 3154239495) (lf 3154239495)) (node (lf 106115288719541) (lf 1080976072298299436) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1130537656016338952) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 6051171644292049518604) (lf 3473693) (lf 3473693))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 1080987067548958766) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 1130512368053829652) (lf 7047274567) (lf 7047274567)) (node (lf 3408207) (lf 8781397859094644441110) (lf 3408207) (lf 3408207))) (node (node (lf 101166412513444) (lf 7527136358968959959068) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344827939109294114947140) (lf 9371864823832450269238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372026984762366017710) (lf 1130538757541249062) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 878300893853155356) (lf 936857579513495600) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 117659019165774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 1135030259721961550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566525) (lf 138004682965102) (lf 8389566525) (lf 8389566525))) (node (node (lf 1712265) (lf 1008913531800387648) (lf 1712265) (lf 1712265)) (node (lf 1564861) (lf 9372080991117006307372) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 882790748511567884) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 972891878117212172) (lf 3227943) (lf 3227943))) (node (node (lf 15033958556) (lf 139654083887171) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 1621353597059760200) (lf 882790749182656534) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 936831192845123606) (lf 3375457) (lf 3375457))) (node (node (lf 26941055082509) (lf 8265060165114212745244) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 918839882200711232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 138004682096688) (lf 16443662547) (lf 16443662547)) (node (lf 131952335355932) (lf 972886384317087812) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 13355901063) (lf 1144009971319988270) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 6715398563727063498796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 107762542403652) (lf 1810635) (lf 1810635)) (node (lf 8523620417) (lf 1099009161364930670) (lf 8523620417) (lf 8523620417))) (node (node (lf 10537312389) (lf 16107724872) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 698139315632504846) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 7674584203072756809742) (lf 3391797) (lf 3391797))) (node (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 963869282075787316) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057873101) (lf 90170355744804) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309933) (lf 7305793448880598712356) (lf 3309933) (lf 3309933))) (node (node (lf 1062952877763674252) (lf 1144046257217454108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010252525640) (lf 1135012667535769664) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007269) (lf 1071957876786708536) (lf 2007269) (lf 2007269)) (node (lf 100066832859171) (lf 118761215295568) (lf 100066832859171) (lf 100066832859171)))))) (node (node (node (node (node (lf 286725) (lf 107215269986368) (lf 130856380121192) (lf 286725)) (node (lf 34637904994343) (lf 918828893258481708) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079633) (lf 9371909865326282195008) (lf 16175079633) (lf 16175079633)) (node (lf 2023543) (lf 936856485035114564) (lf 2023543) (lf 2023543))) (node (node (lf 1188989884648439812) (lf 918841538447507508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 30239992635415) (lf 1080959579623637036) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 1130481580922486792) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 972855593964519432) (lf 3219847) (lf 3219847))) (node (node (lf 450583) (lf 112163272900684) (lf 450583) (lf 450583)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 1130494775464869902) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 9076536752677232869390) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 7895981168451274506268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 1080981570393391156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 118758262923300) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178869) (lf 891802893152731172) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1597587) (lf 139651064332414) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 963869287578779700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482309) (lf 131955757334600) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 118760544624710) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758472331) (lf 878307492667850806) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 936833943771676680) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 972885280778911752) (lf 3244301) (lf 3244301))) (node (node (lf 3825393673) (lf 138546787237955) (lf 3825393673) (lf 3825393673)) (node (lf 16980091037) (lf 1080976072432517166) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1098963530759962638) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 972878684514353172) (lf 3293509) (lf 3293509))) (node (node (lf 127005875364007) (lf 1080962877084827676) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9371810780636921724982) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 118758397141030) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 972886382303821862) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 1008900880973979692) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 112161460944968) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248573974) (lf 1080987069562224716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16510550200) (lf 1071971070926241872) (lf 16510550200) (lf 16510550200))) (node (node (lf 11745222791) (lf 105557948653632) (lf 11745222791) (lf 11745222791)) (node (lf 12416639145) (lf 1135001672419491884) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 698139315498287116) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 7674584201973245181964) (lf 3440927) (lf 3440927))) (node (node (lf 12684861589) (lf 131956429316192) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 1062934734143586324) (lf 7986798631) (lf 7986798631)) (node (lf 3244369) (lf 82470351798294) (lf 3244369) (lf 3244369))) (node (node (lf 3154485291) (lf 9298023790048298139676) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 1144014369366589494) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107217) (lf 108862053597232) (lf 132507192107217) (lf 132507192107217)) (node (lf 85766739091484) (lf 114356189265968) (lf 85766739091484) (lf 85766739091484)))) (node (node (node (lf 2617434119) (lf 95668451000366) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447589) (lf 1008923975550238806) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843417) (lf 1080987070233313366) (lf 1843417) (lf 1843417)) (node (lf 1139548160517701820) (lf 138004682096744) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013707411) (lf 1135012667535679552) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 810743595673223214) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1130517865075179532) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 6051198666989325418510) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 774711505353801756) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 98961281581108) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 1130517865746268182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342691) (lf 7674593222366639472676) (lf 3342691) (lf 3342691))) (node (node (lf 90673421238059478307651620) (lf 1008892084881047580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 1135012667535720512) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329415221) (lf 882806692436803640) (lf 68727329415221) (lf 68727329415221)) (node (lf 1135014318951071772) (lf 118760409989188) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1138821) (lf 112161461657676) (lf 1108015258624950376) (lf 1138821)) (node (lf 61026184060943) (lf 1135001675372658732) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761491) (lf 1135039060378615872) (lf 1761491) (lf 1761491)) (node (lf 13798732086116386390070) (lf 107762542248004) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1006739467) (lf 1008905279020490804) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 810742495758942252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1130485978969063432) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 7674584199774221926408) (lf 3350935) (lf 3350935))) (node (node (lf 5838659603) (lf 1008918479804039244) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 1080969475362652206) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 118756785651726) (lf 3506491) (lf 3506491))) (node (node (lf 10846928735012479320070) (lf 9371720694350722990108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 9298167918430513791028) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104396091565) (lf 1071946881670430756) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162487) (lf 972891879727824932) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1409359877) (lf 878297596391964716) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 1144013272673927220) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679371776148) (lf 1135030259721961544) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204310323415) (lf 1062958374113345606) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13758734477) (lf 107214598160438) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 918828887084433452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 85221278810120) (lf 1810589) (lf 1810589)) (node (lf 3293455) (lf 891787499989942280) (lf 3293455) (lf 3293455))) (node (node (lf 153935386165268) (lf 1008923975214694486) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362592303) (lf 1008901980485697582) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 7305649325995941199894) (lf 3227975) (lf 3227975))) (node (node (lf 8486322021408760414342) (lf 819740899323330588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 131953609736246) (lf 15772246155) (lf 15772246155)) (node (lf 132507192090799) (lf 1062940781927301158) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506559) (lf 1071975469710950438) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074183301) (lf 131954482970668) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 16107503688) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 1144046260438679628) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007723) (lf 1107999867945271376) (lf 1007723) (lf 1007723))) (node (node (lf 14026924173) (lf 105558351306816) (lf 14026924173) (lf 14026924173)) (node (lf 12953526441) (lf 9298122878036193493036) (lf 12953526441) (lf 12953526441)) (node (lf 17114603743) (lf 738675560435449868) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 118756651433996) (lf 3178789) (lf 3178789))) (node (node (lf 157236471513110) (lf 1144037461594194016) (lf 157236471513110) (lf 157236471513110)) (node (lf 4362575921) (lf 1080963978207084596) (lf 4362575921) (lf 4362575921)) (node (lf 16040911015) (lf 1130538756333289492) (lf 16040911015) (lf 16040911015)) (node (lf 3473751) (lf 828744801788035094) (lf 3473751) (lf 3473751))) (node (node (lf 11745452171) (lf 963856087936204828) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 9371909859828724056118) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507124990160) (lf 14496784432) (lf 132507124990160) (lf 132507124990160)) (node (lf 85767142006812) (lf 135254426697776) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 131956429095008) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 1144046261109768278) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 138005219033192) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946329107) (lf 1144021520621748288) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 1062934733606715404) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 6789077437138304417806) (lf 3506479) (lf 3506479))) (node (node (lf 10773348923200854310916) (lf 92369446305820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 1144013269854912564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 1062934734277804054) (lf 16040943819) (lf 16040943819)) (node (lf 3260777) (lf 891802890870849572) (lf 3260777) (lf 3260777))) (node (node (lf 130303739125925) (lf 1080981568782778396) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 8265060184905422045248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 936849887965347896) (lf 16980549875) (lf 16980549875)) (node (lf 1144021518205829148) (lf 972891882009526342) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 1138823) (lf 123156577935456) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 95668786544686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352149) (lf 1008918473160097864) (lf 14564352149) (lf 14564352149)) (node (lf 113039213249465437307715638) (lf 1071964473856475204) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 9297969755648862617644) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 85221278351368) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 118756382998536) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 1135019269370642508) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559213) (lf 95662746697774) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 936833944174329870) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 118756786110478) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 783712102304301084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 137999849750566) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342711) (lf 9076734923155465437220) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2483134469) (lf 864785690951942188) (lf 2483134469) (lf 2483134469)) (node (lf 167130062790702) (lf 131953610522678) (lf 167130062790702) (lf 167130062790702)) (node (lf 1098999269854576788) (lf 1144052852273938504) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577896665) (lf 1130537660177088582) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1144008871808401452) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1071941932593037320) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1062968268442927112) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 131955757334595) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 1080981569990737966) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 882790749048438804) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 8707601875600417259542) (lf 3391821) (lf 3391821))) (node (node (lf 101716168335497) (lf 9297978754052024352796) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 1098969578946330662) (lf 140203773485231) (lf 140203773485231)) (node (lf 107213659275292) (lf 936856480001851440) (lf 107213659275292) (lf 107213659275292)))) (node (node (node (lf 1105927) (lf 1144008874291871788) (lf 1105927) (lf 1105927)) (node (lf 64325524299797) (lf 131955086917708) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191327264458147414166) (lf 1135024762163740750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 129756868862060) (lf 2056427) (lf 2056427))) (node (node (lf 1155209) (lf 963877535526600768) (lf 1155209) (lf 1155209)) (node (lf 1007679) (lf 9371954890327439704108) (lf 1007679) (lf 1007679)) (node (lf 6510321745) (lf 137998104920076) (lf 6510321745) (lf 6510321745)) (node (lf 3326245) (lf 7674737324360576057356) (lf 3326245) (lf 3326245))) (node (node (lf 1843357) (lf 138554572243011) (lf 1843357) (lf 1843357)) (node (lf 106115624304824) (lf 7527136372163099492404) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720617126) (lf 85222217875478) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473755) (lf 7674728322658879438870) (lf 3473755) (lf 3473755))) (node (node (lf 26941055131685) (lf 1144000075715379228) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1135039059707527222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 129752774836272) (lf 7986913395) (lf 7986913395)) (node (lf 1008895937198424092) (lf 891813888269008952) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 11208351879) (lf 1135002771931029550) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 139654084231294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844770111562) (lf 9372081019704308629600) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9408965512754617893054) (lf 1130537662727225452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99516339626131) (lf 117653516124195) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 7527091332868290822190) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1130537656284774412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 6789140487533087719438) (lf 3244337) (lf 3244337))) (node (node (lf 125905692598437) (lf 131952670900252) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 1080976072835170356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792233005) (lf 1130537656955863062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539307) (lf 7305739405685070168100) (lf 3539307) (lf 3539307))) (node (node (lf 846771849111306380) (lf 9298167905236374257692) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 963875879145553984) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 138001058168888) (lf 16980549861) (lf 16980549861)) (node (lf 107214062026798) (lf 1062968272603676742) (lf 107214062026798) (lf 107214062026798))))) (node (node (node (node (lf 1204363) (lf 16107724968) (lf 1204363) (lf 1204363)) (node (lf 131404458746023) (lf 1144009974139043886) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832836757) (lf 16106766408) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 1107993270875504708) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887652997285959254020) (lf 1144013269854871604) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 100617327796375) (lf 9371765739143089799212) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 882790748243132424) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 972878683709046792) (lf 3293449) (lf 3293449))) (node (node (lf 117659959222406) (lf 123151745400899) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685058205) (lf 1144009971320029230) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 137998239596558) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 9297942725255005323292) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368015970476) (lf 891803996086911014) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375485) (lf 1107975676206317604) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 918841537910636588) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 1008911880922333248) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1144026463994495052) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779608) (lf 138003206504528) (lf 16510779608) (lf 16510779608))) (node (node (lf 5301723143) (lf 1135014320695902262) (lf 5301723143) (lf 5301723143)) (node (lf 101717107974313) (lf 9298077842039919706156) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 1107970729612066824) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 972859992279531532) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281468375052) (lf 1144031964036055126) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1040447) (lf 9298167915131978907694) (lf 1040447) (lf 1040447)) (node (lf 7047274535) (lf 936833944576983060) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 828744798566744086) (lf 3457359) (lf 3457359))) (node (node (lf 92919873962120) (lf 864776895597117468) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344237589254090412032012) (lf 963870381587415094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 101165472088112) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 878301993364799516) (lf 118760543928368) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 4764803079) (lf 864786790463569966) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 123156577386574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1144037459110920270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 138005219836022) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 114358739894408) (lf 131954281570368) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548467) (lf 6715425586424339398702) (lf 1548467) (lf 1548467)) (node (lf 15101305049) (lf 1130511268005314572) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 936825695286984716) (lf 3260711) (lf 3260711))) (node (node (lf 303139) (lf 139654084452478) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1080969475765305396) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 1130511268676403222) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 118757322981398) (lf 3408225) (lf 3408225))) (node (node (lf 59926672416805) (lf 1080976071224557596) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139655) (lf 105558351347776) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 134150821412912) (lf 16577880275) (lf 16577880275)) (node (lf 131951864864796) (lf 891820485338775620) (lf 131951864864796) (lf 131951864864796)))) (node (node (node (lf 13356032135) (lf 864790095440904244) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 783720897994670124) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 129752774959212) (lf 2056413) (lf 2056413)) (node (lf 8389402689) (lf 1130537662861443182) (lf 8389402689) (lf 8389402689))) (node (node (lf 12147990677) (lf 138546787188803) (lf 12147990677) (lf 12147990677)) (node (lf 4362575925) (lf 1080963977804431406) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 698140415144149006) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 972867688995258382) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 1008905279020580916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057873069) (lf 828752501791981604) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162479) (lf 7674728330355460833316) (lf 3162479) (lf 3162479))) (node (node (lf 1062952877763625100) (lf 9372080982320913285148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791060552) (lf 1144019866924728384) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 1130534360702631992) (lf 16443547829) (lf 16443547829)) (node (lf 100066833752118) (lf 1071975472529522768) (lf 100066833752118) (lf 100066833752118)))))) (node (node (node (node (node (lf 548871) (lf 11274879011) (lf 134154915053672) (lf 548871)) (node (lf 26941189316623) (lf 94569274916908) (lf 26941189316623) (lf 26941189316623)) (node (lf 131956429430988) (lf 1080987068756918336) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826975260759) (lf 1130517868833275972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11342520455) (lf 107214463942708) (lf 11342520455) (lf 11342520455)) (node (lf 65424633258023) (lf 9297942734051098345516) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 698139315229851656) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 972858892499451912) (lf 3293443) (lf 3293443))) (node (node (lf 712727) (lf 963882476215304259) (lf 712727) (lf 712727)) (node (lf 4094074909) (lf 864786791201767470) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 85221681004558) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 972868788506902542) (lf 3506487) (lf 3506487))) (node (node (lf 8412526037914533249156) (lf 8264916049926136627228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9298122882434240004148) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823949) (lf 90170356203556) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195253) (lf 8707755005684329529380) (lf 3195253) (lf 3195253)))) (node (node (node (lf 7158066364012550996100) (lf 783720896249823267) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 1008905283852566580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832672917) (lf 1135024762163740744) (lf 14832672917) (lf 14832672917)) (node (lf 16577650871) (lf 138003206422598) (lf 16577650871) (lf 16577650871))) (node (node (lf 11610988677) (lf 100060390514742) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 1080969475228434476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1130517864806744072) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 882780300735184904) (lf 3162383) (lf 3162383))) (node (node (lf 3825377289) (lf 138551552344142) (lf 3825377289) (lf 3825377289)) (node (lf 9298023808193998979228) (lf 9298077843139431333934) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778560549) (lf 1107970730014720014) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 9076861015148939018260) (lf 3342661) (lf 3342661))) (node (node (lf 6715398561535624495238) (lf 9371756723147742019612) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302231115) (lf 100060793208886) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 138003206160422) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539325) (lf 891803992664358950) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 1008913530458210348) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 11274928200) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 9298167931624653324364) (lf 135804250415303) (lf 135804250415303)) (node (lf 16376332472) (lf 1130534362313244752) (lf 16376332472) (lf 16376332472))) (node (node (lf 95667109314694) (lf 107215269199936) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288703145) (lf 1144008871808450604) (lf 106115288703145) (lf 106115288703145)) (node (lf 778319) (lf 1130484879725854732) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 972867688861040652) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 7527091336166825705524) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 1071941933398343700) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 1071939182068629526) (lf 3359063) (lf 3359063))) (node (node (lf 11745468587) (lf 9371810766343270563868) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507124990160) (lf 138001997414448) (lf 132507124990160) (lf 132507124990160)) (node (lf 107212853280796) (lf 14496366640) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 4764917767) (lf 107214061289518) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 131955758006358) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 9298167937122211463254) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 134150821412968) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 118757658820620) (lf 876645) (lf 876645)) (node (lf 3457325) (lf 6051207674188580175886) (lf 3457325) (lf 3457325))) (node (node (lf 1400995) (lf 783718704608559132) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 963869282075738164) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 138003206029334) (lf 16040960235) (lf 16040960235)) (node (lf 3178857) (lf 972868789983297572) (lf 3178857) (lf 3178857))) (node (node (lf 90673421238059478307651596) (lf 131951864954908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 1144019866924679232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329300533) (lf 1130511270958104632) (lf 68727329300533) (lf 68727329300533)) (node (lf 1144000075715076124) (lf 1062968272469459012) (lf 1144000075715076124) (lf 1144000075715076124))))) (node (node (node (node (lf 1204357) (lf 11275624526) (lf 9076870070726705397868) (lf 1204357)) (node (lf 25841409253391) (lf 819750800967778350) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 1144046259633373248) (lf 1990867) (lf 1990867)) (node (lf 13798732086116386258998) (lf 138001863475268) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 9597722763) (lf 1008913530995081268) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 7527082324569524437036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 738675560167014408) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 972867688592605192) (lf 3449251) (lf 3449251))) (node (node (lf 5838921751) (lf 131955086164035) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 9298023799943902789678) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1130511268139532302) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 972885281181564942) (lf 3522875) (lf 3522875))) (node (node (lf 10847144912193109418018) (lf 6715398554930970476572) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 9371954894725486215220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057627309) (lf 1098968479434702884) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 936838889426518052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 1369129474381430828) (lf 864791195288076342) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269854691476) (lf 1144037459110920264) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 140204310323383) (lf 1130533262130511942) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95118293049477) (lf 963870381587324982) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 94563235069996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 137997836943368) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 972891877848776712) (lf 3375385) (lf 3375385))) (node (node (lf 153935386165256) (lf 1008923970718318659) (lf 153935386165256) (lf 153935386165256)) (node (lf 532543) (lf 131953072914478) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 7674584207470803320854) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 1135007169977581622) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735783) (lf 1130533259983028262) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178881) (lf 1108004266729979942) (lf 3178881) (lf 3178881)))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 138549740404808) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 9372081008709192351820) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 1130538760359821392) (lf 2072827) (lf 2072827))) (node (node (lf 1171593) (lf 107215269249088) (lf 1171593) (lf 1171593)) (node (lf 864792845495992488) (lf 9371909854331165917228) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587351) (lf 747682759690207244) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 8707691942095406694412) (lf 3195173) (lf 3195173))) (node (node (lf 157236471513102) (lf 1144037459110920259) (lf 157236471513102) (lf 157236471513102)) (node (lf 4362543153) (lf 9297978767246163886132) (lf 4362543153) (lf 4362543153)) (node (lf 16577781959) (lf 738675561106538518) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 8707691947592964833302) (lf 3539287) (lf 3539287))) (node (node (lf 15772016811) (lf 1008892084880998428) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1080987068085829686) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175186128) (lf 16846094384) (lf 16175186128) (lf 16175186128)) (node (lf 107212853329948) (lf 1108015258624950320) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 11208302727) (lf 131953073610798) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 1135030262674980960) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 9372081014206750490710) (lf 778323) (lf 778323)) (node (lf 1148555360443678910) (lf 1071986464089030764) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3556941843) (lf 112163272884296) (lf 3556941843) (lf 3556941843)) (node (lf 1466523) (lf 9371756733043346669614) (lf 1466523) (lf 1466523)) (node (lf 843843) (lf 1071941932861472780) (lf 843843) (lf 843843)) (node (lf 3522863) (lf 7305586271203111387150) (lf 3522863) (lf 3522863))) (node (node (lf 10773348927598900822020) (lf 92369446354972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940559313576148996) (lf 918833285265195060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 1130533258909286422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 936838887815643172) (lf 3309929) (lf 3309929))) (node (node (lf 103915460010125) (lf 9298122869240100470812) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1080976073640476736) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007283) (lf 1130517868027969592) (lf 2007283) (lf 2007283)) (node (lf 94569275613228) (lf 936857581124190278) (lf 94569275613228) (lf 94569275613228))))) (node (node (node (node (lf 1204359) (lf 123156577386563) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 1008901985317683246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443400389) (lf 131955086164040) (lf 16443400389) (lf 16443400389)) (node (lf 17114783987) (lf 1130534361507938372) (lf 17114783987) (lf 17114783987))) (node (node (lf 42333143932939) (lf 1135006070465912884) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107859607) (lf 9371756731943835041836) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 137997836484616) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 74773770403848) (lf 3178761) (lf 3178761))) (node (node (lf 117657878806662) (lf 1144026463994478659) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559197) (lf 1008901980485648430) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1130517865209397262) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 1071975468100337678) (lf 3408193) (lf 3408193))) (node (node (lf 100617059377319) (lf 7895990175650529263644) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 864791188845625398) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 1130504672680280102) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3449251) (lf 118758262505508) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 94568939323436) (lf 4630618117) (lf 4630618117)) (node (lf 167130062790700) (lf 1135007172930797622) (lf 167130062790700) (lf 167130062790700)) (node (lf 1761367) (lf 1008918473160114252) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1107994370387132486) (lf 16577896633) (lf 16577896633))) (node (node (lf 3154239499) (lf 131954483052598) (lf 3154239499) (lf 3154239499)) (node (lf 4362543159) (lf 918828887218683948) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 1071975467697684488) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 1135024764781297750) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 9298122879135705120814) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1130511268542185492) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 747680004737122326) (lf 3457357) (lf 3457357))) (node (node (lf 101716168319113) (lf 9371765730346996776988) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 1080976072969388086) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 1130537658029604902) (lf 140203773452463) (lf 140203773452463)) (node (lf 783712101566103580) (lf 118760409694256) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 1006706695) (lf 1144008871808360492) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 1135019267558703180) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1144031961552699470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 138004548747372) (lf 2072701) (lf 2072701))) (node (node (lf 14026907785) (lf 1008911880586788928) (lf 14026907785) (lf 14026907785)) (node (lf 417835) (lf 1135039059036438572) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 828747552983023628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 972886380558991372) (lf 3162407) (lf 3162407))) (node (node (lf 15101075613) (lf 138554572824700) (lf 15101075613) (lf 15101075613)) (node (lf 565315) (lf 864790089736650804) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 137998776008726) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 7674737329858134196246) (lf 3539291) (lf 3539291))) (node (node (lf 26941055131661) (lf 918820091125661724) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1144046258962284598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986896947) (lf 138004547862576) (lf 7986896947) (lf 7986896947)) (node (lf 1008892084880957468) (lf 9076861034940148318264) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1144052855092527228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1144052859924365436) (lf 1827037) (lf 1827037)) (node (lf 8523849825) (lf 1108015261108060268) (lf 8523849825) (lf 8523849825))) (node (node (lf 10537312403) (lf 123158389325896) (lf 10537312403) (lf 10537312403)) (node (lf 2056347) (lf 819750794927980590) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1107970729880502284) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 7231862345302922264590) (lf 3309873) (lf 3309873))) (node (node (lf 99517145063557) (lf 1134999475544096796) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 9298077846437966217268) (lf 1630279) (lf 1630279)) (node (lf 13429720636300764741676) (lf 1130538756467507222) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195245) (lf 7674674287159932289060) (lf 3195245) (lf 3195245))) (node (node (lf 1062952877763674276) (lf 9371954881531346681884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1008911876090347584) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072821) (lf 1062950677531951160) (lf 2072821) (lf 2072821)) (node (lf 98967322124340) (lf 1071975471858434118) (lf 98967322124340) (lf 98967322124340))))) (node (node (node (node (lf 1335435) (lf 138549740724348) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 819754099502661684) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 138546787237960) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 1130538759554515012) (lf 17114783959) (lf 17114783959))) (node (node (lf 9887797112474035109892) (lf 1144021519816441908) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968418983) (lf 864785691287486508) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 1130511267736879112) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 828737105206640648) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 123158389325902) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 918829986730311726) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1062934733740933134) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 7674584206371291693076) (lf 3178821) (lf 3178821))) (node (node (lf 127005875314855) (lf 9371729701549977747484) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 1130512369261789222) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 9076861023945032040484) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 94568939372588) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 131954281611328) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 1080981572004003916) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16510779576) (lf 114359612014672) (lf 16510779576) (lf 16510779576))) (node (node (lf 5301985295) (lf 1144014371850010678) (lf 5301985295) (lf 5301985295)) (node (lf 12416639157) (lf 9371864818334892130348) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 1130538755527983112) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 6125057699778824273932) (lf 3522845) (lf 3522845))) (node (node (lf 1279072875734867988) (lf 1144031961552699459) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575607) (lf 9371954891426951331886) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 1130517865612050452) (lf 7449927751) (lf 7449927751)) (node (lf 3539279) (lf 891795194289455126) (lf 3539279) (lf 3539279))) (node (node (lf 101166412513416) (lf 7896071240443822080028) (lf 101166412513416) (lf 101166412513416)) (node (lf 100344827939109294114947084) (lf 1008906378532208694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144046262788374702) (lf 138001057775664) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 864780749122306076) (lf 108858631045168) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1543626759) (lf 878307492130979886) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 16107503694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272279) (lf 138554572243022) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054703836) (lf 129752774836328) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1204243) (lf 131954280783936) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 7084360467899201519662) (lf 1548459) (lf 1548459)) (node (lf 15101305041) (lf 891797947766325260) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 118756651892748) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 197919140266056) (lf 891797948437413910) (lf 197919140266056) (lf 197919140266056)) (node (lf 3490145) (lf 9076861016248450646038) (lf 3490145) (lf 3490145))) (node (node (lf 33538393350157) (lf 9298077833243826683932) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806791) (lf 963875879145504832) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 138005084799024) (lf 16577880243) (lf 16577880243)) (node (lf 131954482839580) (lf 972891881875308612) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 7305658333200028598407) (lf 864790088998453300) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 7527055302971760164908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 698134917183275016) (lf 1810587) (lf 1810587)) (node (lf 211114689265760) (lf 1108016360619688046) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 810733704834072708) (lf 138551552344136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575917) (lf 9297978763947629002798) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1130485979371716622) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 738668411193950222) (lf 3506485) (lf 3506485))) (node (node (lf 125906229436549) (lf 7084324429206577840156) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 131953475567668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127639757) (lf 882795697320525860) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244399) (lf 882795693897973796) (lf 3244399) (lf 3244399))) (node (node (lf 1433647) (lf 783720904437121068) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 8265105220901695832128) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 1130538758749208632) (lf 2007221) (lf 2007221)) (node (lf 107214598897718) (lf 1062963868517335120) (lf 107214598897718) (lf 107214598897718)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11275624520) (lf 135254426697832) (lf 77978150488493595035746308)) (node (lf 61026184060967) (lf 1008900885806055468) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 65428660084791) (lf 118760410406980) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11342520453) (lf 963869287243235380) (lf 11342520453) (lf 11342520453)) (node (lf 65424633159703) (lf 6715425585324827770924) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1130484879457419272) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 6789077433839769534472) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 1008918477656555596) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 137998239137806) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 828740400520232974) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113556504708) (lf 1080958479038251036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121538) (lf 9371909858729212428340) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507057823917) (lf 90168208719908) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309941) (lf 9002902910864219226148) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 131953476304948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443285653) (lf 1144031961552699464) (lf 16443285653) (lf 16443285653)) (node (lf 140204310421719) (lf 108862053875782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611119757) (lf 107214598111286) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651925142) (lf 9298023798844391161900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 118757658787848) (lf 1810637) (lf 1810637)) (node (lf 3211535) (lf 7674737322161552801800) (lf 3211535) (lf 3211535))) (node (node (lf 1261038683465875464) (lf 139646433083459) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1130538755930636302) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707362447522) (lf 819740898920677404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 963870381587365942) (lf 15772262603) (lf 15772262603)) (node (lf 13503516619794991923246) (lf 91269867831334) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 972891879862042662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 131952939393068) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 117659019165768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 1098992668690514000) (lf 1024123) (lf 1024123))) (node (node (lf 9597722761) (lf 918839882200670272) (lf 9597722761) (lf 9597722761)) (node (lf 12953526453) (lf 8265105209906579554348) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 698140415009931276) (lf 1040479) (lf 1040479)) (node (lf 3490079) (lf 738667311682322444) (lf 3490079) (lf 3490079))) (node (node (lf 157234323701774) (lf 1135030259721961539) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114325167) (lf 7896026217641687826484) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 1130534358286712852) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 7305739397988488773654) (lf 3408215) (lf 3408215))) (node (node (lf 11611234443) (lf 918820090991411228) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1080981570527608886) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175186156) (lf 114359611818032) (lf 16175186156) (lf 16175186156)) (node (lf 918820090991370268) (lf 129756868476976) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025317) (lf 1135024765116842070) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 9371954913417183887446) (lf 761939) (lf 761939)) (node (lf 8523800687) (lf 138005084799080) (lf 8523800687) (lf 8523800687))) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 827427) (lf 85221547245580) (lf 827427) (lf 827427)) (node (lf 3359023) (lf 6124994650483552600078) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 810740302372831260) (lf 1466531) (lf 1466531)) (node (lf 11953940561512800755778) (lf 1008905279020531764) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726091) (lf 85222218334230) (lf 15906726091) (lf 15906726091)) (node (lf 3211625) (lf 747687705076613156) (lf 3211625) (lf 3211625))) (node (node (lf 90673421238057828838834188) (lf 1134992876326469660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100948774286038799349235726) (lf 918839882334961728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1675407238955417700) (lf 891813891691561016) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 1144003926019784732) (lf 1071975471724216388) (lf 1144003926019784732) (lf 1144003926019784732))))) (node (node (node (node (lf 1335429) (lf 13087604814) (lf 9076897092324469669996) (lf 1335429)) (node (lf 34637770711055) (lf 95668786495534) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309215443) (lf 9372081002112122585152) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 1062957274601717828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13624254603) (lf 131953475477556) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 8264952087519248678956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 747682759421771784) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 882780298319101960) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 131955087138892) (lf 118209782145171) (lf 118209782145171)) (node (lf 95509714830349899516968988) (lf 9371810776238875213870) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990819) (lf 891797947900542990) (lf 1990819) (lf 1990819)) (node (lf 3244349) (lf 972886380693209102) (lf 3244349) (lf 3244349))) (node (node (lf 10847144907794593103878) (lf 7084333436405832597532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 1135039059573309492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 1107975678689460260) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277175) (lf 8781587017975575740452) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630585349) (lf 878300894926897196) (lf 4630585349) (lf 4630585349)) (node (lf 167129056133164) (lf 963870387090407478) (lf 167129056133164) (lf 167129056133164)) (node (lf 1098997070428668052) (lf 138554572243016) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310192311) (lf 1071965573368102982) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112711552966797) (lf 1008906383028650038) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 1008900880974020652) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 1062934733338279944) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 936823496263729160) (lf 3408153) (lf 3408153))) (node (node (lf 153935386148872) (lf 1008923977362178134) (lf 153935386148872) (lf 153935386148872)) (node (lf 8523358271) (lf 1144009971320078382) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 85222083657748) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 972867689532129302) (lf 3342663) (lf 3342663))) (node (node (lf 101716168335525) (lf 8264961085922410414108) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1144014369366540342) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 1071947981182058534) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211649) (lf 9076861025044543668262) (lf 3211649) (lf 3211649)))) (node (node (node (lf 13221798021) (lf 1135001672419401772) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 139649252048968) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1008923970718318670) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 14496784488) (lf 2089211) (lf 2089211))) (node (node (lf 14026924169) (lf 963875884313002048) (lf 14026924169) (lf 14026924169)) (node (lf 516147) (lf 1080987067414741036) (lf 516147) (lf 516147)) (node (lf 139653010940118) (lf 1130494775330652172) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227941) (lf 7674728317161321299980) (lf 3227941) (lf 3227941))) (node (node (lf 1288081174635397134) (lf 1144037463741677664) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 11806208975238779568176) (lf 9371765743541136310324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 747682760361295894) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 9002839852772854530070) (lf 3359067) (lf 3359067))) (node (node (lf 8633859947400709554314) (lf 131951864905756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175169744) (lf 10402725936) (lf 16175169744) (lf 16175169744)) (node (lf 963859940924637212) (lf 7305793459875714990136) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 13355786375) (lf 131953072824366) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 1144037461929738336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007711) (lf 1135039062526099552) (lf 1007711) (lf 1007711)) (node (lf 1148555360443547838) (lf 1130534364192292972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 29139004465171) (lf 10939383880) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 843811) (lf 1130534357749841932) (lf 843811) (lf 843811)) (node (lf 3178801) (lf 8781325797102559870990) (lf 3178801) (lf 3178801))) (node (node (lf 99517413531813) (lf 963862689703706652) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 7896125296833490157620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 1071941933532561430) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 118758262046756) (lf 3342697) (lf 3342697))) (node (node (lf 130304812884133) (lf 9371909845535072895004) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 138003206307896) (lf 16443662517) (lf 16443662517)) (node (lf 94569274826796) (lf 8707800060372300988486) (lf 94569274826796) (lf 94569274826796))))) (node (node (node (node (lf 1335431) (lf 123158389915744) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 131953073651758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14161584277) (lf 1135019264605519944) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 1098986071620747332) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217674757) (lf 1135014320561684532) (lf 42334217674757) (lf 42334217674757)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 828747552714588168) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7231952413996934955016) (lf 3211529) (lf 3211529))) (node (node (lf 117659959222418) (lf 1144026468625399884) (lf 117659959222418) (lf 117659959222418)) (node (lf 16980123837) (lf 131953072865326) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 118757658837006) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 9076861011850404134926) (lf 3440961) (lf 3440961))) (node (node (lf 96218610196615) (lf 8264925057125391384604) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 7527136373262611120182) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368016167084) (lf 882796796832153638) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3187075) (lf 1062968270321975332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 107213927022636) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 105564391145536) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 131955086180428) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577667257) (lf 1130538759688732742) (lf 16577667257) (lf 16577667257))) (node (node (lf 5301723147) (lf 1135007172595253302) (lf 5301723147) (lf 5301723147)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 6510338127) (lf 1098963530357309448) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 9076861008551869251592) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 1135024762163740739) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 9371909855430677545006) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 891797948303196180) (lf 7986815079) (lf 7986815079)) (node (lf 3359055) (lf 972868789043773462) (lf 3359055) (lf 3359055))) (node (node (lf 828755251310133384) (lf 864776895194464284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 9298077847537477845046) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788374758) (lf 1107976778201088038) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 810737553593761820) (lf 107759119401008) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 1543577607) (lf 1144021519279570988) (lf 1543577607) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 1144026466813460556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 131956428505166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566573) (lf 130856380489838) (lf 8389566573) (lf 8389566573))) (node (node (lf 1712269) (lf 1008911876090257472) (lf 1712269) (lf 1712269)) (node (lf 11585104751533025017898) (lf 1144046258291195948) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321433) (lf 1130504670935449612) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 8707754992490189996044) (lf 3211559) (lf 3211559))) (node (node (lf 1843393) (lf 139654084190334) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 197919140266084) (lf 1130504671606538262) (lf 197919140266084) (lf 197919140266084)) (node (lf 3318163) (lf 972886381230080022) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416811) (lf 7896125283639350624284) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 9372080996614564446262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 130852286480432) (lf 16577896691) (lf 16577896691)) (node (lf 1008913529384468508) (lf 7674737355146901635140) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 11208417415) (lf 1144009973803499566) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 6641611587432091074604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 85221278965768) (lf 1810643) (lf 1810643)) (node (lf 8523849793) (lf 1130538762238869612) (lf 8523849793) (lf 8523849793))) (node (node (lf 99516339626117) (lf 16107462728) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 7896026214343152943150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1130538755796418572) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 7305649321597894688782) (lf 3375413) (lf 3375413))) (node (node (lf 125906229469349) (lf 1144006674798854172) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 9371864822732938641460) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 747687708499165220) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 828752498369429540) (lf 3244397) (lf 3244397))) (node (node (lf 1062944631225090188) (lf 1135039057962696732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 131954280874048) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549813) (lf 1130533261190987832) (lf 16980549813) (lf 16980549813)) (node (lf 107214464679988) (lf 9076861042636729712710) (lf 107214464679988) (lf 107214464679988))))) (node (node (node (node (lf 1597579) (lf 138551552704636) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 98967321378868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564237461) (lf 139646433083464) (lf 14564237461) (lf 14564237461)) (node (lf 17114783927) (lf 936857584546742342) (lf 17114783927) (lf 17114783927))) (node (node (lf 9887797121270128132100) (lf 864791194952532022) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 891797947497889800) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 1543675913) (lf 16106766403) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 7896125293534955274286) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 1071941932995690510) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 738671709728833556) (lf 3195205) (lf 3195205))) (node (node (lf 127004935774343) (lf 810733699665920028) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 1080969475899523126) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 936839992360697894) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3416479) (lf 118758396264486) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 107213927071788) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 1135012670488936512) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 9298122895628379537484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135256306548920) (lf 138002668781648) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9961593105863866925062) (lf 1144014369366499382) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106115288719529) (lf 1008900880974069804) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523604055) (lf 698136016963354636) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007))) (node (node (lf 1279072875734867980) (lf 131956429054048) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575599) (lf 1135039059170656302) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 85222084116500) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 936831191234248726) (lf 3178833) (lf 3178833))) (node (node (lf 101166412497032) (lf 8265006121918684200988) (lf 101166412497032) (lf 101166412497032)) (node (lf 100344827939107644646129676) (lf 131953609785398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144046262788341934) (lf 107762541953072) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 864776894858919964) (lf 1062958370958917680) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 2617368583) (lf 95662343831587) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740197) (lf 138549740404814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777879) (lf 139654083887182) (lf 1777879) (lf 1777879)) (node (lf 1139548161054703804) (lf 138004547862632) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1543675923) (lf 131954483134528) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 810743595270570030) (lf 1548443) (lf 1548443)) (node (lf 15101272273) (lf 1130512367516958732) (lf 15101272273) (lf 15101272273)) (node (lf 3326247) (lf 1062968268711362572) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 1144052852273938499) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9371810779537410097204) (lf 1630403) (lf 1630403)) (node (lf 197919140249672) (lf 1130512368188047382) (lf 197919140249672) (lf 197919140249672)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 59926672416781) (lf 9371864809538799108124) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523106831) (lf 1008911876090298432) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 135250333057072) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1134996726765027356) (lf 936856481612562500) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 783720898397323308) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1130480481410842632) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1130538762373087342) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 139646433034307) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 9371765740242601426990) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 738675560569667598) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 8707601871202370748430) (lf 3359031) (lf 3359031))) (node (node (lf 6641602578041397330052) (lf 774704902646890524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1144013269854961716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639725) (lf 891802896575283236) (lf 139104127639725) (lf 139104127639725)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391))) (node (node (lf 26941189349415) (lf 810742502201393196) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206733) (lf 1080981571198697536) (lf 15101206733) (lf 15101206733)) (node (lf 16980549861) (lf 891820488761327684) (lf 16980549861) (lf 16980549861)) (node (lf 105564391891008) (lf 9076861048134287851600) (lf 105564391891008) (lf 105564391891008)))))))
set_option maxRecDepth 524288 in
private def p32778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2e1af807b07151dd63cc8774a30b14842f446a58f2e1a923bec78d0ef9460e0ef851d076e45728c0d0cb045d45fe06281fd045d006e00d80c4a2c705748b15155807e02223c4c6df0bd21c443c4513d80ce4552377c6ef22791c1e3d3870705ad45f60918f2ca2f700d40698ec2a273057489c513fa2a644fa8bcc53d07c60dfa8bbc0bd219145d618e826ea2e709f48a0517182c641323b0c60f0ec21b7a219c625055110be2178477086545be0fe913ca2ab450486f827b22aa3e4a8b6c37f22d702fc354872aa2d3121c2408450a2cf0bac10f5165819a3be28b1c18f0466432e86586d4a2c30b7410f515f84fa06428abc35d22ad454e20f842122a63dea14cc4490532045a86fc15d21bd45762b08574a2b7140c2828024a2b30d5c1439117228244ce899872ca2af01241e683728897112c2485155889204628a9c5211f211e4630a8510853f0a7414f82f68ec31c443c947238f321d8427946138a820d5c88b843b0e5a184c3ab87908357058c0d546878d0e1c8a8a8c7970f15453e0ae805921bf150c86f514d8aca166214bc2970355452e1aa802f06d945262b285baa28f07442cc51458d6a1b02308c1cd05ed183630884eb0c19450e0ae8543050e06428a0c15d0a8a064289fc41f06da3dea89ec34d046544ee21a8116a27308140c7513783fa031289ac72d2266063a88cd1190dbd1ca68278728a2671d5c36e512b8e5a44ac2aa51318a2a156a897c5470c6244b628385c0a2571d5c3b651298ab6449e1bf9125a1821d92891c207031d1166868823288af115c23f8458a24301ec831511f8816115288ec5d70a5a144288dc28722054466388876f0aad445e2a0843b070144563ab869aa22701ac04442ab8a9a01bc1c642a985520b8c155511180ba022c003403782b600da881c15d2205443e0fe85bca21b43342ae510b8cde1702884c6d90d531e343545107801a0024089510580120452881c53b00c606421c3c35f070d09e603a838a84eb09e416d8274a09b01ec8265101888a0e1a87fd0ff0cf619e453a50ff94da19dc537411b88f611d41a2866e822f046c00a8116a1fb187c84b459f81c203f22cdc59f09ee166a338c2e105b219c2372c7810dc943ee29c855aa1f3070c10a50f78a62061a87ac2a1053206e220bc417092143ce1a182a2a1e3038408a50ef8e221dba876c529208505ae0ad803303c205aa875c0fb04e543a60b181ad8a9e06b2873c33f20b11c3616b871b0e191ea614587a90e071e5438150e5881a177a871c7990f0943860b281c70049432602d90c8a1bf09fc0c850dd8a8a0dfe1ab837ea1b70d5c0338380a1b30b7c17881f2a1af058c2a585109f4b016402d8fa4a1ab16fc34a50d381061b3636687990d2d43463b486f38f1a1bca867c559031e43362df8764a1971e5c37750c986ae0dfc04187270f2e1a52863c3a3072e3282862c1c5043d430e28886510bb612421b5c35506d50dee1ab837aa1831e5c39350bf82b605aa2ecc6510bb142f61aa8519073a0daa85dc6a30d9d17662ec8490806f093428d803702d942e630086608c5f193c266862f0cdd42de3368297044d42d61998103029542ce19b80bd029917fe2ff85f18be21442331c64f0682132c3378547062e12943318565214d42c626590af8c9e0d0433850ad8d1a1b0a855cc0518e219dc63750a9895a198a853c64d0cc2198c2eb85270a2142960b080410a5e099c0da8184a147001c341c6830d0142862b583ac871f01e41c7509f8c9e1854337847f0bbd1ac63ca86b0871f0d7c227854d071d42761a38672a137146c0b5509986be1b4a84bc3450cd9108e20a8423092142562a78642a0f314d42ae4005800a000483c509384860bda848c4a707a9423e2fe8640a11b1e5c3b2508b81c20462339c64f0ce541ee1af907aa1130d740b0804f0049421e20584908f0f07140f9477b8f2e1dea343c6870f0d42166908d1f0921420e83e8766a10314c40278372a0ff1d5c391507d8f321b3283dc44707111b4e223838c8d171a2c3694091826a024283cc5190ab61d26822836c8d7f1d2435f507786be0e2283ac35f071541ce2a88220a0c70d7c83150718976131455f506f867e0d4a82ed05d0d7d41b61f3906b8d1e1b12834c4cd20cf193c33850658aca16da831c551071541860b181aca0bf0384089505d8f4e1d6282dc0f901ea009282cc1c50449415e1af838ea0ab0d7c2a8838ea0a71c84351c78d0d451cde3d387368eef1e343bb50518c9a198a827c7990e3d41362a881aa8e8b1e9c3a2473b8d6a1d6a347c68f0e751b8e3cf86e28e931e9c3cd468d8d1a1d22825c7230eae1b42824c4ad07ad411e18990368cdb193c33650458e3e1e643b350438aca165a820c1c5044140fe27a84f70b6d40f634887a2a0770ab41758228a07305940b382f6a06f07140fc5035816608a2810c329204140ce38a86b58f3e1ad2818c16f063207ca37cc79f0df140be1b08363092140b61af854900f20e2a815c23b204d40a618082ff13a1409e0e2831905ed409624f813ca04703a4095502184720a2a376c6cb0b7f1e5c36a45bd8b7a13fc2df46938d261bb2374c7810dd11b9e3d386e6a03f102c216479d8f3e1e7280ec71320371e9c35f50198f561b1e3af86c6a02f0b6c1525015863207d2348c6910d75404e24c82ff0279404625d832d0295) (ReplayFast.packedGroup 6 0x2da27c9cf950a7215743b290c106fe018477d46a79ed63bdc7b08f1b1d820574102805f0062022c05f86a70d521b640c5818f04f613b408c80dd21453e367c68545040a1e9a7c8c0bf2212063a745cf81072e3e523d3c72f0e4e063a3cfc54b03511e6613d81168f2f3c7c1cb8f1a8f2b0d1485b478f8a76433a3c6c53b0ab91e0629e8e8a8c27019430943c786ba0f1a3bfc07723411dce02a919a8ee3016489c476386ba44723afc06722b11d761ab91168eaf019c8b9475582b6426a3a9c64d2171198e33190b08cb7191c32d416d82b605b21b3c35506cd0da61aa836886df0d541b7471b856240820c9c15d0325062e0ae818a87030d5c1c0418f82ba063a0c6c15d031919a6324866886fb0d5c1be438386ae0e0a364c71b0d911af638d86bc8e231d7c3ae46898e221a2234ec7110d391a163ab86848e5b1d5c39646ab8eae1aaa39ac7810e691bee3ca86fa8e9f1e7c3a747098f3e1c2233fc79f0cfd1cce3cf87328e171e9c38546ff8f4e1bfa3a8c77f0f1d0c3e3c6830e8e871e343a146a18f321a82003c797000d158e3b985628e9f1dc42b144f38ec613ca239c75508e51c3e3a984728e171d3c23947098ea211ca187c70f061d0b5e38582d68cff1c2416b40078cfe001a342c685000d1a2634480069f1b151403383df06fd3e2e2a483869eff01848bc4f7b80ce4502155c35f055509e61af82789eeb058487b4f6d8ca243920b5c51f02d53d8e03390dc8ce3132c3384f2d86c2428278ec64d21513be626290b28f1701e483d476f80f24262073c13301cd177e32885de839f05940e7466b8c9e19aa337c64f0cdd06a60b181a8834f058c0d343ad86c20eb20a2c1310289061e0b08186830b05840c2418182c206020c1c161030506960b181a48adb194c2b646618c9a198232fc64d0cbd1976326865c848f059c123417f82c205fa1b9c35d06e518be1a2862e8dbf0d74840468180c2019c77843c7878e0dca0fdc2eb05ca0a92076c1fb1efe03b403086808713102c22841fb86be0e340fd806b0712111c7c54681a2023be20c8c53b02ba457c0c841fb871a3cb4340806d019a3be402e906301d907de0fb82dd03f51a067968f631f160e3403180ed1f1a14ec3418f93050e440c36f87110ede46942ab8f8c89e31d9c3b287990f2e1a043c5800709e2183a761c06f20e91c7e03786d58a9241d2341c35f088a0aaa22cc5650b290db629c86d5211a43ea076cf8b1eda40ac0768f1c853314a48ab40ed9eea0e347c68f7f07263dec341836d083a3e4422c91a502ba14e41ab80d3019a3b0c77c8031011608140c786d705321e647c986810ba6001c076871e8d070db47c6815d1efe14e41ab838d1e5a037c06680d31df23b0c1028031031e444434186d6a0573e347bf8f75072645ea7bacf6d071a46941b6815d1f1a3dfc29c916521f51e161a1902a88b33dd48d2836d03123e347bf8539037211641c9919d1ef511667c6836d234a3dfc1c6913d21f63c740908f2d0e9245f47bd436d9f1a3dfc29c838d1ec601b41b683931f163dec8d28043083a02240d98f751eda107c78e812108b23cb238fc7850bd111667ba8f8d0c7a0d340d6855703fa116235dc6bb05ae1d7c385436d86da3e2c78e91531f1a3dfc1ab90fb0ece1e6438f913f22f7107c7bd513f871a45ec89f51a181c246821b6cf631f1a3dfc29c836d23461cb43ab876d1f163e348d28554a3470e348d18f931f1a3dfc29c83570702445c21a8f2d052a045a1b6cf7502423cb47c5836d0542112408b51a59f1a145c28c8f91083a3dea1b6cf8b1f1a3dfc29c83570c7a10742ae8f7b0ece146401c836ca34701b40d982968e4f1c4436f46d582ba0d5c36a872703220e0413d8435023146861508118a33b3e347b18f75071a06e42ab917d0eca3cb43cb86d51f1d44f68a9838d1f1a14e42ad87650f2e1b547c78f2d00d6038489e51658eca1e5c36a818f040a4592867c15d040e433a8bec04322254276266909c8e9300e41ab874886db1e6438f836ca2bf43342ad5101819a0e3214bc163052d40ce2a69100884b40cc1a74417884a105a1c6c38d1ed944d61aa836ca09b05740c84f8f82ba14ec8af4e8b82ba45e41089134835b01dc0b182a103591a6e0b1904c871b3a2c7c68f8b233a1a6c1af917d0c6e18e48d08f931f2214dc28b85d30aae1d943cb86d50f16468c7c7838d086a111c3078f2d04f60a1c8b88f629f1f15442a48f631f1e448e0ae9122a2fb1a6c7c58e8b1eea4694223917ca34b3dd434d8e8b024604947968f1d00f243c28d1cf8d00f601d47b1919b1df1468602c91a102c63d8a8d0c05900ae3d8c796904d852a41328cdc53b2271465e28c85350ab11a6e7c58e8b1f1a3dfc1cd91a10c723e448cf876d0eae1a6c8cb919aa3433a2c7ba81251f163a2c7bf8f1d232f016c7c6839b083e454c7bd919721f5467e28b90fa852f153c14b519d9d163e340dd81bf0c6e18e41618f931f2214dc28b85570eca1db43cb87570e4e1a6c8ce91211efd46767c6853706ae0e6c02d8381222e10d47968077023203848cdd19b1e391b4e1af85510da5466e02d8f8d073646660158082a32f00bc8cac76d23271d5c34d8082a32301ec82a50ef8d3a43bc2ac518fa1de1a72225c44d0895463634d822f0eae1bd28c5c6df09e61c443b15189882612428c3c4a70859)) (q (ReplayFast.packedGroup 6 0x352841c5330aad3e0e841806d22aa3c947c18251049a403c7ce80410a5e06127c1c06d2016022402180411fd23e0c7ce5083a016402486e841d1fd209240368f8321a23e727c1c51900da420c7c150dd849201b480790dd1f3a148c06acf831f3a402c06a90e5872e3dda06ac53921f61d9c3b2907d218205b4000803306fe3b8406380d51e2e0f7c7ff508380760e4c0b6908321f5437603690d1808206c404450b184760d0c1535053845e43442af501789ea41d27cdc319206d3e4e02080889f1b1d942df90a11f193e3e2fe8f6c8f4f1d0c3d386de9f1b033478b4f89a0fa3bea7c1d0631fed3df63b6855e9ef3034c7704f7781b23ffa7b9c05f040a14ec8b141ed83da05fa7b8d0751fed3da629290bf209644d27b3c53103093d8617281f89ebf14c40c144398daa40321ecc53b08710f4e1e9847907b108262a28067040e0f741044f31843a3c9e2a590609e3f08743cf4f1ba1ca106220dc41b23111d0619e83528e7f00d41d983f90e821cfc82790c121ed3c0e0308f7f041645aa3b5c60f0ea21daa780c2431ed93bfe0e685109dfb41142af4efb8ece155277bc20b0b4d3bd627f85949de744fc20c4ee58a3a022c01a81df013e414c1b54ee389a20562763c3b121793ae6252865c900b018c7c747c38e161aca3cbc4a108551ca602f8f8c88731f0c85042ab8aca1d8a0afc0ed02be0aac21c806d20aa1e5c7728ef7100a0224021803d007e3bd475c8ee31dfa0194394843b1e060a5c780480583663bf4779855f0ece413c77d80d31d72106477a8121083e3b8a3cbc43900da4154155815f01da3c9c3cb8089004e010c01e803f1d7a01747c18f791d823c6c1aa84190116037c38e8805000d1e5e076815f055610e4793806d20aa06cc3cb83df010e034c7988f5f02420f7c02e8eff1d8e3c7c082837d0e561d0c1fc83b3083e3df27afceff1eed3cc677f8f949e57145c2ad47979f061e5c7c080d31d82157c3b3904f083e3de420cc03508313c9e03690551e5601841ef8f269de30d4c16d82a29d7b0f7c5224a478a4244d22a0c10502062e9a21cc2ab02be10e47728ef11dfa018c29d8541148e041c82685bf2265150621c8ef10372057c77282ab222e3bdc3af8f030c6e3bea21cc2ab02be03b488b85411d1610e22a0d1170556057c076854107be43747c14541887201740dc808701a63cc42a0837d0e5643043a187651ec23d9c75e85390e523d7c1fc8559075e3ca27b0c1031f11150621d85411ec218dc7b44f61821a3e22798cf831ec23dac760853b1e6110e679583df08711e5e3cb8f729d17041452346a78a321e3a155c0ed0d4e0aac778806d20aa3e6a155c15f0d4e3b9474582ab01d93c060908ef285573e6c77e8f93055614ec20e8f031e020a1c28b911922051e5e0908f1a8d4f3dc403690551d16057c07686a7221a010c04481b301da405c3538121083e1e5a7ccc2d905593cc60458f309f0f04141c14f71a22e03b47cc915701da3a2c353841d1f0e057c886805d01a644947b8808b040a3cc40c783df0b7e3e0c3b290b0a2af14ec2a28f829f333d841cb8f669f0f3e641cb8f86a24b3b1c1cb8ec09e6308147c84e8b81da445c7454f298a260dca793cf310a720dfc892855e88733c9c02f8f2b08723ca28a9c47f09c14506271836a8e5300d429c84190e520e02243c48707a144fe3a18720a27b1b2423951338eca157e2af84e30ab9447606f80310116428a88bc06f20ed444626584e09b0335fc6c08490a21b3cc41cb8f2aa0770d0c81d51098d0a1b72880c3b306d543de1b584e306fd057e0af800d00d60452872d04521191f0e866908c8d4f1f0c7c1839d1ef1057e035808900d641dc0af80ed0d4e034c87281b31de63ddc7b983df1dfd43960dc82c3022d43767b08f6b219f14ec88690a0a173423428c8039216f1d9c859d04f22691a9e035907702be03b47458f9b202e3dc40d980d30d4e0f7c7c18f61214214ec2df86390eca3e1c858c5170aad1e9e1d783f88d4f3e6c7b886a7072e1a047b387a71d8d42a629c837ea143017c8cd509b8a76063a846c5190ab142062a49056a02f3ddc1cb8f729f373bf41cb8ef69ee33dac1cb8f709f273bf41ce8ef482bf057c0764f899ec644cc7bd4f65a02e0d4a479c3df0f4f081404585451f211a9e77b8ec101163d847b5820500be1a9c05f80e10d52046436c827b0315057e035808900d643c47c9806b20ee1e9c4798f8901a60abc0af83df1dfa3ae47718539006215743b3904f08323d9477a4419876642f20afc2af02be12ac20c89c904ea3bfc5b180f11e3d3e260698f1b1d8242040188f891f2743d408b4f899f060abc7c485370aba1d9c82790bd1ef23d9620e863c91e71e9c035907711e63e041ef8efa9b0f19142eb864291e741dc7c98f808f870e5c1c88f7c8f4f0abc035907703723a2c3e1839707223df420e87a7055e18f23e1c06b20ee3a2c1578f83073a3de420e863d0f4f0a8408b45418d023bec7b78f650873151410282098f4e3d8a0afceff06ae03fc7b88efd1b0e3e6c7638f1f00c21504045803106fe1cac39786a9017e0804104811501ba1a240af88f30872052c360867f05f204e40a287c29dff14e42ae87650ed243043a1837f07f201841d78eb907660ed477a902b1dfd42061d783b3076a3de47c2902b8a520dca810cbab0566) (ReplayFast.packedGroup 6 0x46c62fa91b0a36712041ea51b18642129433051af874a0ee28d6c7030d8546ae252917ca353152c0d351a78b620d1c1108073044946960d080c3043d468e26280bd029d46860f9919d8a5606128cdc16f04e146260748272a2fb162c828517b8b1a02ac0fc515fa0d60fa2892c54d070d402e262810d06ee41b40a7500981e204f27fbc57313ed1cf619f82248497092c0f346938d261cf27d7cfaf024d3fa61de8fd58e6a1ae2761c54d1d853f361d684909f5f1ad43574f9d885a10a47bec04d20553d760ca821e95072a0c2d28ad69e4b2b0461b809913c9297652e80bd142d3ade03c90768ef7149421c455d81c24222272c545031d091e869843882ff10d400d40d582fe139406a8eb7048e016c78b8ff6848f15747be8ff681c7038c123455d81aa3adc2ae802f00563fa47ae8f24823b01cc798401b80e2006c08e455d81aa3adc805839b0ef644543b6900b01aa3adc1cd85390ab93e0e01690d304bd3df6272854904f205fa7b8c53b0a36156251bca3702ae292278fc4cb0cdd3c5e03a86d49dc3016473bd1930db91b86347870e871701cc78f417f82fe3ebc77086e101aa3adc78b805507163fa401780830d2a16fc0bf8e771f5d1b861c58fe901aa3adc1d0900a841f146c016853b00aa1a5c34a907d0b7e1d540b687732136413411c8303041a083c38386e103c93d7620f90088717402420f838a9dc314ec8054e77a2723f321c5cf2520163f340bf8faf01aa3adc0158f1700aa139485086dd222a020c08f839b1eba40247c18ff6852700240c24291809614bc1368184843700bc0e7c083222a1db4846417f81aa3adc78b805502fe402c0e782911fee455c7ce81af1faa402406a8eb7083e086a148c4e50a960e2a12fc51b0871073e06a8eb71fd20e840178f2882ff3c5c80580d51d6e13942a5805502fe097c0e78f711f39073e06a8eb7039e012c10dc1251e49073e272854b0352086c0d582af01aa3adc0e782db054e0494792814304d2167a12fc0d51d6e01dc89241cf89ca152c06a8eb71cee39d410d821905ee048c7ae8077053606aa0bfc0d51d6e13942a580551cee39d47ea81cf034e45c40d5821b04323fdc00a800922ae3e740bf82f704be091c27c8184839f3f5406a8eb709ca152c02a8e771cea0a5414982911eba073c10c81a105ee3df4013915f1f3a011c027804b1dc23fa4792808b06aa0e8428c80df01061a5c88a90a30eda13bc2ac515f81aa3adc7b8d1571ee13df67ea817f1ee13ca60418263a22a3df20f6c6f3045d05fe06a8eb700aa455c7ce81ed04c63b840bf81d11e51455e29c839b22ad073e148829309ca152c06a8eb700aa06a4009800900f63fdc1cd8539039e3e748abc02d03d3146c7ff41cf9cee39d40e781d11e523b840f681e89e5314e406a8eb7073600a40458ef70d2e4454350876d013e42342ac83af1e523fa20e7c17f0306098c27b81cf05ed403628d85351f1210e277bc02900aa020a272d00d09c91a6e0d7869a89cb455c7ae80d51d6e1394029805900b63ebc7fb86d32011139677b80d51d6e13948af51798052020a8abcef701aa3adc2728ee10052015c041900da22a1db477b900d20f2402a7ffd0ef01053bde7ff8ef71eb93ffe80580d51d6e0e6c7fb878b20113bde80580d51d6e40241d08fe9023e107c79244e5a016035475b84e507460e6c1d08fff1fee40247f483c709ea107c3b791568f4f0ebc1b5477b81aa020c75b44e58f4e035475b80c91e2e015404180c91e2e403480585350d2a44543bd876d1f9a42342ac8fe909ca144c77b83c707c23ffa807c211213507a60f482f68f4f403406a8eb7005e3fa40168f9d0a620f1c7ff87a707c2032478b47a7a016035475b802d1f3a00bc7f4802b1e4a109c8078517201a14d42ac87a70ed145ce13280fca2d7146489a51658a620f1a894c53507ba44a28afc08300523b821e3c049078d45661de87350e1d448e29f9122a2af3d7408f8f24a2ab10d482b513f84ca0612899c53f0ee14436127910ca24b048c7ae50d18a7e00a4868510d8a4605b2880c525220123ce29e802911e5440e1d3856ca1ef08ec15350e5a26a4376392869d010543461088f8d810643540c748f387ba43223a4c551035107b613181ec81ab034c47980d51faa06cc7d78fcd1f1a3d74031900b0a7606d47ce8ee1006607643aa86cb0b7e44e478b8069031e081c806907d0ece1d2436a8ff71eee033c7ff4f77872e1562479cf771dc223cc0448ee11f9a010c0208fe91f3a07dc0ec90d091e73f34029806f00da01a47fb8faf11e63c5a7c6cee11f1a45f47f48fcd222601047ce81f703b23ddc868c3ef07660f4c5014f8d81aa3f548048fcd036a06cc7ce900b1f5e146c0ec853b08721b2c367907d0b7e1bcc3b390a11e2e033c7ff8559045e0e5c1038ff7201a3e0e2238f8a81ab035480544398066076485f419180c609f482640d59f9a03547d790090a7606447fb806f0e92155c3b285bf0872018c7ae8f79888e445a3a4d0090a32145c7f4841d201d10e629d818f040e10e20c8d0e5201206447f4841d201e145c06a8faf0a763f347c6855a832303547d780670a320e4c87d819104fa3d743a4806b06da038479240d59f0606c47ce80d52012093c807841d1fd2402c06c8fff073a157c3b3904f08323de206ad00b1f0606c47ce851b00da))) (q (q (ReplayFast.packedGroup 6 0x10c1eb82df05e207e42d380b50ac221d4342851f02d61b3c3bb86f3230615d490987ef019e342a3f7c20b045d1a160218d7d0ce70edc05cc087140502d643a8d8b0ce6056c6768027091e04c423e816b0fde27f44b186cf0da21a8c05a8d45009a0f5c70983b7140502d667680b501a2347c04580b901d61a1205acced091e11f405a46738a3e33b4013848f08fa05ac36786d10d4641fc3398043009a32cc6a28779016b0f5472183b501691de60998131024a047c6fc8e571ade137c08982bf02b102d6247848508fa122c09a8a7d013e02d406290848ce733b40138e13076e0dba2d3c4e905be0bc40fc848f026604c423e81352112012c1eb85a71c2633b46a283b703be2604501817501e22a322d3c47d091e04d4099908907ae13a4025804105be0bc40fc85610ef219cc63e8cc30b4e33340d48533240e339a339c13503be48241db8a7d0ce6031441e467394fa121417381a90a9e19cc55e85a5156948260ef8c9b0efa365c0d485511bfe382c1cd8a008efb081c4fe47798096010409a81332112009c3be81df0ef2326c69992091b2e432e103853f00b208bc865818ea41304d40999089035e04946f14779876e14748c1877920fe0dba3becce70a6a481a2d3c135040e14fc02c818f0db21df42d38ce5018a32fc1f18cdd023e1e2c663513781a208927c6c0d11a3921d643a920919d521d60ec81df1b1120f641e820b040a36ba41ec48f090a11f42458d01040e421241cc135018913a616f82f103f2123c099847d026a13a46e98cd110ea35e40f0883907ae0d7401281630a0a364483a816b1b861b2c2a280670b7e063c0fe80c5107a02f468248399af20784099813510720edc6df835d004a13f41b9487599a2374c247813308fa04d40b09089004a0f5c6df835f076e370c47683931b9d20ee6cb82051a1520de0998135107513a689b82df05e207e441b848f026611f409a84e903b6077c6658161211200941eb8cd906be337443a921319c20e44476487583be0d7c66e81350266076c665908919b211f424783d7199a0bc41738f8d043e32fc43a82050ae621827c6c0670a8a033c63e802f072a20fa43acccd05e20b7c173847d043e32fc102905110e920fe09a80c503fa3e3241dc18302c213ec01244e985be0bc40fc8837226e13a423e848f07ae20fc41c80d1242520e60998135107220ec0125213a4260ed41d88cd8a42733841db8e02907f0bc409982e7026a087c415883f004a20f49098838907f20fc41d9213817a342c1db8cbe89d30b7c17881f9026a04cc1ae802509fa422489b8837091e0b9c23e837307aa48543f684e9199a06ec06791f5242632fa90ac135026642246bb80d1026a04cc1ae802521120b9c8fa8cff2427081441544e9826a04cc1ae80250fda13f41b983af107a4224173851f02d61b3c83e87770ece06ec06791f5105602f42ba8d1909d2155a905c5bb01a2087a89bc2df05e207e441b8133026a33ac6d5920b004a05842828d8920ea38ac89b86d720fa097c72e5137826a15140339136a4170b7c17881f9106e36ac675813506ba0d7c7078e2b006a1514033920b1b12076429290bf24261b2a905c4fb0306061c9058e5ca42716fc89bd139031e44dc68e520b9b560d7c715835d1c1e00d41c985192416484c83f9134a427151436e876d21423ddc68e80cf1c81482e1ae8e0f06be38ac1c98dab00ce00d465781bd04ce020c7388697209e291a41bc133026a058c012835d06be13ec9058ceb1c1e38ac01a88371b12060c0d88caf1cba0e84908c05b0a72073a41bc1d91cba0d7c715835d1c1e0e4c41b520b88fa123c1ae83d706be482c0ed851f1076484466c8cdd0076339c29c83931f121d52908c35d00660edc70581db06be0d746ff851f0a721d54907d07d241b1d9c2ab520b89f60d7c1ae920b03be20ec1db8d7d1bfe060c0d88c9b1c160e6c41b520b99b23374665851d030606c463e8ce7005e0e8429c90b70ab120ae09981351056209c012520983b6332a8c9c1350266422466c853502c6481c012835f09f633740c183930362156463e876d005e016c8c95207826a04cc8448cd90082012c63e8cc3074242e2902c1050291480e2549201863a1d4a8ffc099027d47f62bc85850a2147ee1f98495013204fc7ea91c2a3f30c8c25891e720a217ac7ef51f78e061c5a2b5c6530ad612428fac16502c6087a8f9c499201147c625c864909321c228f7c26d23c947b60e58224a38712548e14fdf8b0615dc2884eaf9fbe3abc1ca8feca29b170c8a651eb895617d48f351e9883e0f428f3c3230cc1471e25891c683cb0bf411581e4a3cb14bc0c351e3868e089e30e84cd0cdd088e11382e5044507960e181e49fd30e947f451e18b120f3a8efc195055147762d891d4a3b706548ecc1fb0441475e26591d5868e419a8e9c54f034d474618b9050a39b131c19d8609239942be26690ae8d2714ac0c14215842a1a4c1f451cf83a6095a2eec29500ee417a071c5dd01c5473608686692032053a375c6eb0429472e30f866ea07b19fc38082888dd71b1c3754141a39240f40a051c98ae6126c32d51c78646414216ac2d503a609628e2c5b121f9470e1d283bca383149c8a651bf834243ca8dec5870af614428d5c321235546de05291b6a37707141a38224a37305bc13751b7814200928dac23b04e5) (ReplayFast.packedGroup 6 0x2ab46e780b5210636fc1c980d91926016c28c8cd1006a4392877c0b5155a420c6df8dcf21de0e8406c8c92a1df05840b180d90376201a841c52920ab0f141b94aad9b9e334409981351b8e2ab4012816102c635e46c880330a3614ec82a90830ab21d9c83e816d083e107469782551bb5420e2ee83971b86117c82b50559b8e33446df8e6d873a3c6a556cdc71b9e3344247847d06ba36fc1e8839d14fb0ecc4764a038bea19822eec133026a456a28fc4ff0b3913a66a985dd1b210606330859a82d704cc08a40b589d202d46e98cd1030236fc6e5804f009a34bc02180271b9e35e40b586d1222a324c28f836f1b86016c1cd808286df1dbc1b7451f9b9e35e40b5907d0ece147c841436f823e354a0c0c0b519a2374c27482df05e207e4247847d06ca14741db83d706de07846bc8dcb009601046498365004e11f42458a0314fa0dac38e85bf155a06042978430955b012c6978041192604cc08f81251aa636ec8838115035e09ec2238d911ef6370a501c0411926280c53ec3a11b9d280e0ba8a4286df11f4247836507ae02d46688dd3076e13a416f82f103f20dbc0208c932432373a1b7c0b519a2374c27480271af20edc28e836f0e4a1a2c0b540b589d20b7c17881f9091e11f405a8ceb14060f5c7078a7d195e010443a8e6d1c562ab468e80cf1c820ecc1c88aaa955b03647158e4107220f7c5564e6d8daa02d42748a7d195e01046c488751406383c67580271cda1dec82a86cf0de639741ce8e410fde033c68e50558ef61b4483f91011ceb03647204a7d816a13a45018e0f004e39741d08e7520aa38ac8778e6d232e09e43b285510b7e29f46d550ef907208748c98daaa0ab0e8409a805b0a72020c88a80c5107e1db46d59197043a39b273ac0b509d2280c7078ceb1cba0e8428c8d1d1dee1a5488a8e530b7e1db48508dab0ab214dc29c8e751c56111482a4a03804e013c021804d10ea36246578d431ca6047c6b58e5d0eaa1b2c2df8133024a441c08a8df504f6111c14a8e2b1ef636aa05cc08b013d02d616f82f103f213a405a90ef242e077c247847d0172280c1ea8ca3076a036c5558f17193e0e5c6554a03a1de0b7c17881f909d202d405c921703be009c501851d076e0344640808b013e1a8c390836e94070b7c17881f909d202d487780b9242e077c0138a031936056c026816b0daa327c1ab921b01a232040459212a43701845415213a43a321205cd217091e11f402183d701b2010c0ef921301712606021803f243604c44c080f10bfa2a3290dc47d091610c290bc02718fa010c0208cd910ea332c673851d0eaa41f43b386d519ba0e4c87d50ef816a43bc90b86d519b9485e87784e9004e3ffc67350ef816a13a401382df05e207e490b805b21de3ffc68c883903fa08746d38545031e20fc36b839520fa382c0b5804f1b093ffe02d8515073614e47ff50ef80b60d5c0ef8027011643bc90d8e0b009e01346c28d3f02b605ac90ec6cb0d9e001c35180eb0135486e1ca8684a1df14541cd853921de3bda90bc0270daa077c71392170dae1bc411781fd2436013469b88391a1e42846cd811f024a152c8308d5d052a379a90dc48f08fa0f5c6ff83b724330e8455552178a2a123c099848508fa122c09a904f20fa05ac6c090891bfe0edc1d0836aa42b382c8c98d96a413435477b520784c63bda8c9c0590a7620fa8c1c3a31e2e389a86ec5cf15713b9686e836a9af704d455ec21d01891a161db8ee48ce7033411240b585e202d40fe84e905be07e434280270ce635ec63e80430082336443a8ccb0a3a2af2792d07d0de135ee0ef822f0de21dd483e918302d6280e501804f00863232501cc9b008235f2339c48f08fa33b465981df00860f5c3398e128d0b0bc417380b5044207f42748027140621d4342851f157b42fc0f6c1ed0d9d280e17882e7016a088411284e905be07e40258135026642240fe802714062af47928d7b03be08bc3788775230634cc08f81251bc735646f190cb852a441a6bdccd9072a35ea792c1350266422404186990de608bc0ef8cd90a3a464c6734abd83fa33b470981df1cc20e848294a03826a04cc844805b1af62af45018e2e9af7280c66e4abd83be08bc3788775230637fc501c55104f11a1643a8ccb1b1608bc3788775230635f42d3c04d1a5604cc092811f1af6353414a8112816b13a416f82f103f2169c43a80b50d0a280c6468abd219635da55ec5a70d0a280c64682df05e207e427480b510ea009c55e8f2520c2009c6468f25037e361414a8d4d00ae481c04183a1023e35f40268d2aa40f14d428a848f090a11f42458699222a1bcc3b687ef0ab233fc1cd82791b013c9629985511afe361402d851507363ffa55ec13513fa082c0628cfe950703446404a0394060b7c17881f909d2169c05a856110ea147c0b586cf0eee15d41da86f30fde08d41d78875026a2a0c0628d1295070b7c17881f915060d240988ab588060562541c131090a0b9c79290671505280e34282df05e207e427485a7016a21d40138ccb18fa147c85f86cb0b7e280c6668a7d80b2448a501cccb0a3e009c85f907d0ece339c29a855907420e6c66c8cdd19ca01343698cc3023e331a342c2df05e207e427485a7016a21d43428ccb0a3e010c2b08027217e1b3c3bb86f30aea484c06787ef197d1a1623e848f09d2)) (q (ReplayFast.packedGroup 6 0x155629a851b241e097a278c171026604d4844855518fa32cc64d85350726327c6538295190204d4099816106be00940258c850116422464d80350a320d54819878b20ee41d465d8c89086a154402e80df191e155c14384f08aab04d4099908902c20e841cd8e071bfe0d7c012804b1a661e2c08f8d58852b0bc41738135018a41cc13c4171826604d42aa8171052a422447b8029162229ec697853900b6020c34a911521821db40688ddf21f7465c7bf8d0a9bbf42347094a7b962229ec02882f105ce04d483a85510442031441e8b169b1f015402b8d170ede33ea697c029026a04cc8448e2f1bfe465c28c90b6962305c414a8d2f0aaa014447b80b514f604d409990891b1a14642b280290a561b5458885330a7616ec6cd81fd043a343c77b86970d32413c379836b045e0ebc8a34d8d8daa37fa697c555052a23dc014805b1e5123de90c8ce48b4f14a46c7429594f601442aa85a7005223dc14a8a4b1487418c0dd48f78a72016c88680831b0644543b68559211a145c6be841d1b19169e6728ccb0a3600b48ab86d519da14d42ac918f242505c6028855502e233946ef92191996146c0169213222a1db42ac85330a6e43ec69741718aaa169c521848f08fa04d409985a721120f4405a852b02c229ec1af802511ee15942cc8171149548460fe883891ef123c23e81350266169c84483d10aaa29ec47b92111c0e0ecc60a52118aaa169c09a813302c20d7c012804b211205a49118d331c26488483c4f319b76356247bc1350266422471c92231c05169e02885551e620a542d3921d244d169e02885551e620a541af8a7b026604d407692111b1614d478d8d7d11ee292c01285a70375484602885551e620a54806cf1701b53cc601481350a72016c8648f8301da23cc7984a7b80a2155409a8a7b243600a490f8a43052a14e402d910d219203b41ee8f3187be362c67f883f018a08746bb4295891e121423e848b1b023e0c806805900aa015c7178d9b1a1e35741c58f31052a06fa55ecdff221a35f2521c029091e04cc23e813521120f445218dff1c0614e486488f307be384c6858abd2429290e0148a432422387a521c161026604c409a83b31e3623b452189c70a7200940ba804b16c203c469b521f8aaa014490d813308fa122c09a835f243e489c6c1816121120094025842aa44f3e0c806805900aa395c6d18d7b1a2d487e2aa8a7b2436487c2e652258a0e1672910c767209e047c6dd9220a4470d7c9128767209e488c20c811f1b763582912d197211a14cc29b90fb1cf9487e131921ea44704cc09a8161211200940258d3b083234ca910c133026a35346b090890832356290fc0291dee020c02c80571b76353c6bd8cfaa43b076412f8f830d9e015402b86f3045e07f46dd883919f5486e6728ddf2432332c01682632427020c02b9212a433377c1af8133026a0584012804b242f330c08f92139b76331a6efc133026a33748ab853900b6422410d8cd894f7155453d80b50b860144247848508fa122c6ef9157242636048068e2ea42700a402d910d0106362c88a876d20f1455e6658cdd221b016c8ab4ddf816a170c0288133026a42246ef8cd919da3374017919700b646526efc135026642246ef8e131c5e14e45884ddf826a04cc8448535162237fc78180d11a152c46014908d0eda445477b808300b603446874a7b816a170c028856f05e204c417381350806100483a85dd0aa20884062883d1322283c58a8b11162606ec0ba817115be29ec18291fa8aab0144178848505ce329c8868cb324260d7c2aa80d119020894833820b1636199c8198cba8aab155488685cc8aab44340288ddf1936329c63e92170aaa328a90bc0d119660bc41738c81044a082c58b521380a244346598ddf18fa327c7818c8101a2327c6598c9b18fa123c23e8ca307a20ecc1ee8c10a3270344651515b80ce1e3a781c08b07c63c0a886c0b50aca31f46ef8c9b006a1464653805105be11f42aa8ca30daa170c64f8539211a1d9c3b2904f20fa16fc1b5825f075e323429585950cc218cc29c848505ce19bc2db85bd0a9607f46478067031d155628c8419209e1d9c2aa85330a6e14e465d8c9f21f7111482b4ddf98fa014409981352112323412f900d20fa32cc3b3813502664224646851b21f61b5464f4ddb809a167a6c7c3c5229934be67a8d8f1f06403402c80551cfa36dc6bd8d24955b2ab42a585471b6d2ab673e854f1b5d29f602d838089d3159486b436f87a229f2028cdcf155a01446e580b505e20b7c23e84e91bb6324c1d083a3073636fc6e38dc3009e01341e281f31a5e10741b784ff0cc216726edc0431b7e0e7406c8dc69b7704cc223811489d3373c556910d004e3344247813108fa13a40218041007e03646df8d791a5e371c1e8841907661c94345816d01e2271a274cdcf155a44340138dcb192613a40418ddb1bbe36ea886c5190a3636fc0278d789bbf443431b8ddea21b44543b690ef8a6e156a872c17903e5376e88a876d0d2e41f46ed8dbf0a32156c29a85391bae1b546e14ddb809e01346bc80371a5d13a602d805900ae370c6c88d530aa21dba028caad004e373c05a85130a5214ac2938dbf1af2376c8728c9300a20e8489a87250d3a1a2c8868dbb0106016402b84e8a1cb11f4245803f08612ab609a81331b9643bc012835f1b86) (q (ReplayFast.packedGroup 6 0x144178813305ce04d439f8ddf043e1a046668cbf07be08145098863105b021c012468185ce0bc46ef821f091e1cfc16f886103e60da404a805108fa20b441a83d11cf20ecc5218d770d0233fc2a283df011608148b6483585ce0bc410f882d026604d40218025106a23bc0ec8ee587be33fa416c133026a0e4473c8043105a009273ccd7d1a16365c0ec83df040a29fa416c2df05da0e5c6c28e4f083a107c0ec8e651a7e09dc12a882c8e7f377c39f486583b235f239fc2f1091e11f41ae83d106d20144173873e90c30da404a8051091e0bc409982e708fa04d40b0908900820f44012882b1bbe1cfe10f8e7910c221946d38d011b2e0e5c1ef80610e7d21962a282051a160e4478d8d1890c3218443283b307be342a73ccccd197e37ae1ef820510c9377e066809490570d7c04a805119ba37fc1d980cd06be366c17882e7043e343c102886086d30254099813506d2387c1af882b1a8b058402080249057367c670809500a20bc416f82e703e603b40ec80cd043e344c10289fd010e20aa1b4cd9f012a0da46a24d83819a344a6a2cce1012a01442a28067026a0314689820522721b64546c6f3045e08cc0e881d9069a03b46f58041036a20da1b4c2f105ce05ae066821e81df2a3466e409580a203bc04a816b06d12a361ee8cec8da7384c685838b1b2d1a6e1ee83f886d304cc09a8ce7195638f471380290732016c34d86d303b236148448e0b06d21a5c0414369a09e0da2369cce7195638f4713869b0732123c099813108fa04d43698d8502c242241e889c7155623b4012804b02f234fc0788b608da71a6c02d8399005204d44798083048e398434b84e30d4202e468c883f018a08746d3469b80b60e640148133026a0ecc70590891b0a076404182470d32138c37990c907be45fc68c416b81de05ac655869b026a04cc1af8163004a013469f811f1ace1b4c727469b80a203bc04a8e3d1956339c09a813306be05ac0b18025004e382c5468d85009634fc34d811f1acd1a6e09a813306be058c012802719ce38f45468d85009634fc34d81251be12a361cf8a8d0ef534be2f585de9a57020c86a912299f317ac3304a8da0964402521c1d9155505ae1ba809501de0144099813519ce32ac71e8da7005201640b58e611486382c8448d8501b6460c12384e3107d290e02c802907660e7c04186970d2a413c2df836b09c61dc40c792111a3105ae02c8029026604d410391230db21b743799115045e020c0ec839f1b0a4224705409581de01440b58ce71cc232ac04a8a4320c6369c02c91230dae41f483a85dd009a012c705877b1b09290e04a80ef00a2339c0b58e6105e204cc16f82e7026a0a541128d1904162a3484481f31b0a076452189fc951b01440778cab012a05ac14a8ce71a32398469f8e0b151a418c6d34a8d86aa022c02a802902ba448c36b8e4f21461e2c06f8d66812b03bc0b582f105ce389c89b80948efb04cc098804b22e502560778cab02d6398467380510efa058c04a8e0b072a3c0c0688d18812b014467380b505e204cc16f813506ba42241e2802503e6013404a841d1c9d025669f8d8503b2056c02d835700520b7c09882ed1cca09dc291825508722a344bc80eb0d960254003477d82d603bc730853d1956016c0288ce700520bc409982df026a369c103818f0dba445404183951c1642240f98d85037607643be4b11999a36bc6cd8f031a0129ee014802f19b129de08a82a691ef42ec04f44f1857a09ca0b8c02d0052332a0b5c0b502d6169c077805119ce32ac705802902e236143bd85250da2445427882471dee016468c8d7b1b4d13c61ca86d51c4d05c6655817109e214cc2a4854b1f4a369c0418695107e08b2278c4f111ee01546bd8d1891ef14ac2b285c30b4e382c24282e71c9e16dc47b866e93ff012c8f744f19b4e016436a80831c4e1a540688545045b16fc3b88d1882d702d4077805105e20b7c0f984f119ce07440b88e4f00521b54713805b045a14cc2ee804b1a7e047c0418d670d2a05ac860843514f908b636a8e2714ee016c014808313fe1a640fe86f3045929de098834909be05624ffc5c3229123de16f847d0c66399433085210b2a0ebc77244f181de32aa0b8c1350266422436a8cab1c160e5471340ef816a0bc409982df026a05c407784f111ee42240f985a691ef1b5441483a107363632414cc9f0726326a278c0ef02e213c46518397201a327a278c17101de0e8c1cd900d1c3d03be0b88133026a03bc27890890ef31de41d083a31c051de6651839d193513c6077817100a223dc099813507420e8c1cd8e031c72338472180ed1c3e0d740ec825f0d9e1bcc11782071b3e058c36980251ac2013408f8d3a81df05c402880b505e20b7c27881f314f60e841cd80ef19ca336466e83c51efa485a077c2df05da15540778d8b1cae384c0ec83c51efa351420e8e7904ee1de43f7c25513fd03be14a882901de360c3f78d16905335f43f78d0a81df0a5416f82ed21060f14026841d04ee03bc6958cf90fdf076412f8f250fdd03be17882e7052a089409880ef03b233fc1058829013203c4570482994862592077c02916221a8483e825f19fe022c02a820b013620944148a7701de428a588c6f1023e1fbc1178cfb0da620f22aac48f090a11f42458d810aaa38ba53dc4f100a223de63e8cb3191a) (ReplayFast.packedGroup 6 0x328a04ecc89191e327c24282e705da122c65d82ad08b610ec1438af6806331f46498095001200c464f807b191e081404e8cab21421b64379809b195e08c4117409d812a00c464f8c9300f6323c1028c7d00a6002416f813108fa32ac0dd81bd0a76428436c86f301d6026c657852b22c608bc1a481d102b2061c1ff840304ce060204dc1df045d00c605980db013a026c6498031041632cc2a581fd194e0dd41ab8c7d0116025400482f105be0bb406f81af1956027c2989083083a07e420f8273030d027e1ba8c9b013e20a434d40df812a01dc6448c7d1926014c64681d90066037c6428cab083e20a47b48c9a81bf00cc0ad80df000e1b2c12f8caa813b324c0188c7d05e20b7c04e81f3191a076405cc0bd1409027605980db0136324c018820b196607f48d48cab04f6152c04a80771912329c1ba8c7d003202e464d8829013e1a1465785650a5616e486b86650ba218a43098cba806303ac01880950136065c6538c7d0172326c01a809c817331f4649809500120bc416f82ed2106107c20e81f9195e321465b81df1ebe323413b87ee813b324c63e8ca700620bc405982e7044a03ac04e8375013e137c202409f9936170c6578cab10521a1204ecc9b012a324c63e8375013601dc6448031032e014c080835701160024247847d075e0f5c04f823101721a7c00384e7013a0daa118c1d10d9d027e38e8721000e1a8c0ad809f191a074434940eb8166036a018c0b301b6329c26f8095013601dc6448c7d0116014c0988159069200c405f86a90e5603ac659853d1f0d03ae04a805318fa022c05f86ab0dea026c649854b046245246498c7d05e20b7c0fc8caf03be29fa018cca709be04c40ac8349012a026c03b8c8906ea0d5c63e808b1926014c17882df07c632cc2a580eb190a14842e1823103f232bc37881df104a00c2290cc7d19260bc416f914903f232bc0ef8103024229e41608c9681d7107c2108c9b196e00d429080eb0e421a8c3798231229232bc0ef83b7017108c62e1823103be32ba075cc9b226a02764148caa8137329c0598c93012a014c0988c8f0a8a081406d84df02b20d248b140318d4200c485180eb013602740e881df03b20ebc6578c8d0a564532367c1d90d26323234dd1490d0a32ba345c133026200ac0b8917319850da622a9116849b0d3446240ef8a52010c82a409580a2036404a4051849a38f404a836902c628441268e03026604d43458051008200941af8e1f07262022028c24d19c201441b480ef0d16152c0d481fd012a03b412f8a8d0d9d1a2e04a836902c628441268e030a3233840288133026a06c4076843920fa1d9c043802506be387c2eec39306df14e4846424d812a0da40b18a1100a204cc09a824d06de06c42ee835f105917762ee8e0b1b0a389c1d9803503b2149485f839120960daa2eec48f090a11f4245838b0bba106478d87250a721a2c12f8d808bbb37fc6be853904be146c7c4436f812a0da40b18a110bba1d241b7838b872e0e746ff436f8e9217741b480ef0a9606a40fe824d0b4202540b18a1103120dbc6ff86d30a72018404583df22d90dbe09a813306d2058c1c58025049a123c23e809514220dba1c5c74900a217741b4809502c62844077838b049a0bc416f804103e61a6c1d984190e421c943a1868b07f2097c67f83df1afd1d261b480ef0a9641d234dc041106a28022eec369091e11f404a816314220f44077838b00a20934178813305be04d470583b30bba0d7c0128041007e07cc6c28d3f03b226022eecd191422382c713839107be3042126cce706d203bc2ee838b197e02540b18a1119b204cc09a839d049a0104012835f19ba0a5e1ef88f0849b058c5088cd9073a32fc0998135049a00941af8cdd07be203a126c1631422336401f8cc3049a0a5c67a85372171093601f8cc319960b7c1768cd504de093450f45dd812a0da40b18a1119b206c46738ccb010e00ec28c839d026604d4012835f19ba14e485b8f7681df123c04a836908fa058c50883d101de0b7c17881b103e602d4043883681df02541b4816300a204cc09a869b01de338471e85dd06be1d2401281fd008203b4339c1ed04bd17760778e3d1c8602541b481631422380c67080511c3e0e4c7818d8281df02541b482f105ce03bc02085dd0ce503be028809506d21a6c0b18a1105e20b7c0f99063091e11f41e88a0501de20ec1d98aab07220e74713483b9bfe0f747094837826604d401284fb0a1217342cc469b83a220dc34d883a906f010441b469b82c6284441a869b073a218667381d91b091a6e0b1869b20c61a0234dca11106a0dd434d80ef14891a6e0ec83b31b0a362c779869a8ce719cc0d4483b99c20764076483590ca336239fc625054d0da66ef83688d03123c242847d091633740ec8d8086d31a044308369012a014405a88630e7e209c01981d91056097c36786d10d4641fc41a8419107520d6294804306e60ebc05c8d0f008620d2415cd19040a369a413cd77040a33fa39fc05110c60b9c178821f0d020b7c43081f30e7e141441381d920ea35fa39fc36905ce0bc410f8681012a123c099847d026a28441e8882b0e7e0092508c133026a0d74021802490c70b9c178821f0d020da404a805119ba333465f82050e7e20d62ee90748e7f123c23e804307a2021c5098a0f07e22842340c369012a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec10f807900a6002403f803b01d606f42768563078a10646eb8dbf1b2234146e78cd10742434220cc4190ba2347c68c8d010d4e342a2e8c3f90d2a44542df876d0b721dcc8998e608b73369c6d791971b2d158e2b285490b8616ea20cc03b078a10641d08d590efa047c69944198832359a277cd190742342a276c07f012a01d406d44198efa047c69f43fb8a2e175c69143f981063bdc34540eb812a01d403f80eb1b9e036c668809500ea341403d8d9100a601fc01d83fb21a20fe46eb43fb87420f146df40eb812a002401d852b03060b9c03a82f100f6087c03f83f9107a036c0758a16878b0f1436f43f985ce025403a82f100f6087c01d85650a9216ec1dac5c301b508ce023823286fb1a1c8c242338a5607c40c140c7818e02520cdc009007a0252028c0d901a60142084c5bd0cde02d62a385ba807702d4084803b1a3a01d4034819a8077042405a803b1ad601ac03c819a807700ec1da8e0f016a0214657811f1a86107c729403b816608cc6d583b51c1e02d4004803b1c820bc416f82e71ba6087c10280d703f23d7c43a89fc8467042405a807b00da066e7158caf07363972084c3b51c1e02d4004803b1c820bc416f8233195e0fe4039807b00ee34747158d6b01ae374c0fc8ceb00523bdc04586970d2a43040848a011ebe21d2084c35700a6066c0cb8109214613bc8bb885e821304240858af1017a0df21fcc03b1c823e346d58233195e02d41fc8d6b00f238ac2a2803b1c82035c6e98ceb24121dc21fccdab046632bc05a80530076390406b8dd319d608140148ef70116106434a43b5816a0fe403d8e2b076a14e472e43b5816a0fe41da806d195e00bc0298083222a1db48468e5c87f3374c1da80b500a636ac1198caf005e0fec715854507f200ec72080ff01a201f21fdcdd31b5608cc657802f076a02d4029803b1c8201d403c8d1d1ad60814041869501ae10640458cea87f335ac0388d1d1cee1dc21dac233195e0e8472e4233807639d205ac03b1c82027606b8094807700ec05a80d319d500ee65784ed026a02d4675803b009204c4178809d05be07d405883af1b12374c1da8d1d00aa00b41ae8c7b05ce020c34b86950d3241f42df86f30e860fe471583fb0a4236ac10f9139040a138c0c58233045e05b411c82fd0652074c4c8870709321acc09f4521826604d40b1807b00490fe604e8d89005a0ed468e805501061a643a18135016a33ac01d804902620bc416f81f501620ebc1ef83f8807702746c48e0f00760fbc23e848f079e0ed468e80b519d604c409a8521195e0e7c02a8083052e1a5c0e8904f016201146a18125148e37d472986391ce1148617882df026204d401e81f501610a5e292803b21a642fa04ec0b519d604cc09a8161008e02746d582970a4242240128e0f06be38ac03385450ac6031c657802f107d158e05a8ceb026a011c09985211ba60584012835f1c5602746d582f105ce347410f8dea8a4314847158297013a36ac1da8d1d1ba60bc417380b307be081410f8b128a430a5c04e8dab00ea34742908e0f1ba60f6472e452180f201d40378caf00a634746b58297013a36ac05a8ceb008e39740918df51ba608143b986d90dba1bcc88a822f010607440158f7504ca350a14bc5b9052e01bc71583971cb90a5e05a8ceb008e0584099813521121484012409d826604d404e8297195e01b42b190890a430d7c70783911c550a5e04e8133026a0e641cf8e2b1c1e01ec844409d852e01cc036807b00ee34746578d6b013a3af4715409d835e027214bc0b519d6011c0b08133026a00941af8e2b076a0a5c68e43b5816a032467540b58126148468e85d10c260ed465785211a3a024c05a802900b2020c34a90c10b7e01d40388e2b1ad6151432ccf7b021a0e02309cdab00e602522e8c3b50b7313b465743b58a42347404983b48ac704cc09a8d448a43024c2908caf0ac60f7c715806f0169158e2b18dab01660fbc247847d01260f5417882df02620b9c0fc8dd3043e08144c98b1d013229fa2b1c521195e024c03680b48a4302cc1f7809300fe036a276c3a31cb9139e108853f07c23e4220cc15d0b7e063c0c584ed0212001a0f4c3a30a7607a2202c0c301290f6e263814c876b01a405a434b80ea20e2187c3992305073e3bc81cf1c050a0e173906684ef371c1ee8dc284bf373c1cd8dc284a70e847034231948a02f450742039a320e5c68741dd87c20f7c71741818e2a0d3a09cc48f090a11f42458d13210a0f74687410187be284a075c2df05e207e42c582e7012a01ec03a821f090a170c41e90671432286c20186751429037e8ab8ce6813f00a47ff409d824637d204dc2072302448a018c0950062320403a8c9f00e6323c2a2815d06ae01c46448c7718fa324c00b80191956026c101820703fe32cc04e8ca3072e1d7c78d8cbb1936151c04f856f0aca14a43b18511196e174428b8f770ece1d943b4907d0e4616fc860825f0eae3dec7b18c8d192e0a0c1ed877d0ac6321438681dd0272094c1a58659061d027e04e8ca3192631f424782f105be11f40fc8caf07aa077c1da90dc813b00c4541409b990201cc6478c93195601d464f854500e2014c00b8009031e1b5c36c85bf209e1bcc3b2809b195e030c04e809f232615147bb82090832145c6598c9b196e15942a38762813f327c1cb88292106) (ReplayFast.packedGroup 6 0x2e429c8171048e0f3455e8d3303e247bc70b80c91a163cac1ef9126848f04c409a80b103e20a646be417180fe00ec0988135021202c40f8825f071904e60b881390076091c02d80830d2e413c13b83af02b6042213bc05b01061a5c83e904f007604c409a80b103a207c43aa916b01da097e8418d7c848f00ec09881351c3e0f2406580b11a1e07440f880551afe020c366875482e304e40b886970106016c02a80c91a1d05c682781dd22d605c20eec299007505c601d8abd1bfe05a429c90c901920f7c0754139808e011402481390d2e020c02d805900ae34dc6cd8d5d024a432c6f34139957a413c8b5410b875e0f241e68dc7217a36fa06fc131026a037a084c3c9079a380a05cc48f0262121423e848b026a360405c8dfe81d704c409a8d0b017233fa06fc027005e00b46df8d7901730f340f880b0816b01640048027107d001e01d80950012014c075800700e602d405c80df199a366c6d7802911e6020c6cf91150eda420c2dc40df812a001c03980b5007603ac05c80df00e204240148cd119ba331c09c8ced22b6048c28b8cd50c6a33c2084c53b012a014c004803b01061a5488a85bf0eda426c08482071b86432413b9083211a36fa084c09500e238bc6b78e570ebe048c73e86371bf1037e04a80531b9e339c6d38e61005234aa05cc0950012037c05c84ed1c4d02e61cd8108816b001c06880b90076159404a800700e201cc0758171080a042c7138da71ace1d7c05a8e68821703ac0038171012a014c08586dd222a020c53d80290056330c20f8ce4821703ac00380b9080a00ec2b2809500e201cc05a810b1b36357488d8e3482170254003807100e6014c004810a82e30c3c71e839b1c3d042e01d81390052042c2768da71ace1d7c734413999ce331c6668cf507361d7a05cc095000e01c400480b90052331c091868b19a902e604a805301d6001c03980710076170c05c8009027213b46d38d670106151434a85bf2182196209cc09500a6042e1cd8f288173389c66e8e1f00520e8c794400781d60254029807f0076001c05c8e271b86343c66e808b02123bdc34a85bf0d4a42846cd8139017e07f41058e2f0a96042a09ccd0f1b86337401d81091dee1a542df90a11b361a64379852b012a002403f81390aca152c12f80da82130e8c0848e1e82733374687803b03ba387c903810987420f146ff40b98076001c075809500a6002405c839b0a72042403b81710052020c86486950d32445486086f30eda0aac12381391a3e420c87d424780a601dc67d875d1a4a14e401d852b003216842b2824721ae0fec7bb42ab812a01dc01d852b00120f7c1f182471aa635846b785650a96097e2e185bb03fa065c0c181d1045d091e029803b0a56005c3ae836f048e0624556803b1c06390c72585650ec6467c723424783122ab400480190076420c7098e1b0aca170c2db861521ad05c629c839b007632fc0b886970d2a413c860837f07be33848418a7b22d633620b8ccc707f2048c66a410987360254004803b021229ec0148cd1197e3334394908319c1042603f809500fa14e41cd805301061a542df90c1070210d408481711a0104261cd8539012a014c041869521820e0421a85bf05ce0bc410f807f00fa04246c881718f323dea084c539073643241ef803b090a0b9c8508b111b3e15942e1810882b714641b540b9812a014c004803b1b9e339c68c802909da020c34a85bf0172359c03b8da70a8a1dc205cc03b1b9e34646738095001213b47818e61000e03ac03f80ff00fa152c05c81fd02170ed48a440b9807600242768f031cc2152c2b280530052020c34a86a5011614ac05f80b907be074471e81830b86065c2dd40b980524634041400781d60254029803b05e20b9c0b880df01061a5c34a907d2182097c1ab80b9043e068403b8197000e373c6c28ce71a32359c0ad82470116428c271810b0701001e1ab809500a605c40418695218214e41c0910d19fe332c6a6808b021604343fc800684bf389c6e186810eaa35fa05cc095017201fc0dd819f00a605c401d80eb01be020c34a90c104be14e486482ab221a1742155c07f007615942dd85c3221a3b941c6425f812a01fc0dd819f00ee014c0b8803b01d6037c041869521821a5c83e80171b9e36146738d191ace1dec1238f030eba382c2918e611cd20aac73240dfa1b20254004825f01be0e6c276c613073238f206fce2719ba0e8c1d08e1f1bfe169c2aa40b982e243640758095001201fc01d80db09da13bc06f86130d02343c05c89fc8c270e6c1ca90831c15037e075817109da123c242809500a611f424580830d2a430450780df0ba2360206fc17109de436404a805301be3e0c0ec80b91a31174667f8f7f1b1513be12f8dc31a0a373c6eb853507c64322276c07f01d6036c0b890d9012a014c01d85650b86169c276825f1b9e36fc04185190d2e413c1b585bb075e13d48a644ed80fe03ac06d803b0b86436406f8a0903b2297467f40eb812a01fc03a80db00fe025403d80eb03760b9c03a82f1043e014c004803b0ac6420c2768da71aee364466684ef1b2d13b604a805309da375c7308d8b19da384c277c3a11f0513b60b890d9012a014c27686dd222a020c277821113fa14fc41a83a110c114fe6e783a11b7d13b629f9123031e10661088d0481d70b9c04a807505e2)) (q (ReplayFast.packedGroup 6 0xc6013805105e21214173848b00de01b40358085043e114c5078e8b1aa6353c1028cfa804f009c02a806f00a1009e0038cab000e00c401d8299004e035c3bc4027800e32ac003803b00620a6464d8c9300aa0d7c0138521191e03241ec8c80804f146400480270ece465c2ac8cb30a6e42042228cba80ab001c05c803101ae02e400380b5007600c414c88291936146464f853919463ddc3b3876521820154013d04f0a32009c89a4055800e00c406f805300aa0dfa06fc0df00ab0f7c02a40b98172014206fc133026a23bc4788024817303640cd80b500760bc416f82e705da01b4034821f01be03ac6cd8e1f1a1e428410286d901721bcc1c5822f0a52107414c81d10d02107c0c18187036a09ca075c0b501b2037c173806d05e201a410f8485091e01ac00b8019007611f4176848b0a7203ac6898d0119f60e5c104875f210a34942b285470b82034c65f8f1b1a1614a420e909f0a2103ae05a80d901be0b9c03682f100d2087c035805301720d5c01d8393072e380c6cf8d6105320574850841f19c21b5c88e8d3a81bf0b9c03682f100d2087c6e18dc71a0a0e5c05cc085046102d60038cab01b2389c0038cab1b9e0bc41738e3d00a201b403480b50406087c41583df010a284a05ac06d00d2369c3948d1880af019c3c0405581923202024c133026a1fc43f98024806f199c57f402d81920252003c07f0076001c01b82990a7e01241cd83a307421de412981091bfe00b400480451a66047c798402d86be00ec09881350a4202c46cb80cb03a207c429d8d0b1afa1dc401686ed0ea9012601b800700760a64705839f01ae38f201bc007006e373c0ee8e0b005e01546d380571c4e01242a28059010602d41168694809300dc02a8da700b2001c0ee8e0b005e01fc01d80490106361434b852b046607c40c3904f037a099c5238e6480af00dc02a8da700b2001c6e781dd1c1600bc01d8131026a015c0048075009234640418d850d2e1a540f8904f0b7e02c489c83af2281015e1af8037000e04cc09a80571b0a0584023802480af001c02a80371b4e01640ee8e0b005e020c34b904f0a4a44d202ac037000e02e41af8521008a34fc09280551be2015c8658d6680ab00dc00381dd1c1602e41af8521008a015469f40b983ba382c017803b026204d4713805b017236140f8804701620ebc1e480831c7a1a5c827836b0192138c68c83df219102e602d81dd1c1601240228d3f00b601560178083024a1a5c6f8904f148e399431c8e4e809307747058525005e04c409a8083052e1a5c0e8904f0f4e02c201bc00700fe00ec098813501720d7c06f8037004e00bc016802b0a42042409c80b1041e07c41c6403781be02e4003803b00aa05b401b80eb02da0d7c1ba85210092363201bc007017201541af81710a4201240228047006d05c600380b901be01540b6803b026604d40b89089041e03b47218dc71b3e146c0e741719b2e05c402c81e90105083e29483c683d336fc41e81e882db00ec0848093026204d4004805300f601d4058824703e2420c6be808318f2365c1078d0a80ab037c05c800700760bc409882e7026a0d940b680550012014c03a821f048e0f242b180b103a207c404182971af2209c0f442479b8e09546cf405582da037c05c800700760154075c2471b3e0164075424785e20b9c2b180cb043d03ae123853b01d620fc12acd131cee1dca075c03b05e20b9c075424780760bc41738d911b8e016429d80eb8ac620fc10f405582da14641b280df01720d7c003807f05e20b9c11080551b22371c6eb805901d6011c0dd82950832283a075c03b079204cc0988135004a02c40b081d1052e35e202ac171107a03ac02a808303d31a5488a85bf0eda426c2dc40eb9a0203ac0e7c0590f1d05c603f80b301d6032c29a8d9f00b2073a0b6c0b9000e146406f816d21661a5a0b6c519216e154403d808300aa363c6bd919701d7123c242847d091642140658e4281bf02e400380df01d600240248045008e05c40b68d7b006e146485b855e806f35f4699851b1c2614d42ac876720fa00dc08f8de282db0124023804506be00ec1238d7d1a66342c28d805501061a5c88a907d0eda05b42ac82550a6e14d470b8e1b03d2384a123d16b0e4a413c34e87670106423402a80570a6e33ec69282a1220d07a62b285d70a4e435a0b8c0eb0012037c05c81710106016402b8d4f1b76368a0b8c00701d6011c024800f01be02e488a876d02e2091c02c81e8848f44543b68697209e0d7c01d8d970b7215942a48a47211a36cc29b85271b6e175c28841719afa35dc28c810b8a761562075c0df01720d7c003803b026604d42908171075e0f34123825f01061a5c34a904f0b7e042c85e8d7d1b2e05843b9802500ea03aa12fc133026a014c02c802502c235da123c00701be05c405c835f0a42091c01d83cd075e1a5c88a904f0eda42f47b88d9682e302e41af852101be001c0988135016207440b887550da24454123c08300b201540648d0082e300ec09a8131016207c41af85211af235dc02c853b01061a5488a85bf0eda1dcc84d908d02e1037e05c835f000e01fc01d8131026a009c017802d0056037c2908139079a02c40e881f11aee433c829817181d607f41a541399afa34cc295823303e2061c13281bc8173001c01d81390002009c017802d0056) (ReplayFast.packedGroup 6 0x10a2118c31f0ba102b6255831f015a08c2507c335141d218e431814a9a2f189408a4d13862e343e19e8c929a170c5c5014d0585f6096a680c16904ad33fe0ae918b031933ee301863a99e3185c6784cf98c2e103c2284cf58c2e18848de4cf18c4247f20ffc1ff051133b62a690c299d71b0c381877a99cf0ccc19d8bd099cb070c181867e89e31634278477b84720acc3bd4ce1860e196a66ec4f50a5620ea66cc50122593356161820e99a30acc12d4ccd899e1242665c62508be18fa663c32119f1330e1588554997f0c8417b4cbb85860a9265bc17303ed2a0e1588a82991f07cc2b2852b0b291bf630e8c8e85170acc145446b860a1bdc37e87070d2211ac1c54cb3871632be19886bb84721aea655c3411909329e12182a484b308e412c44118822177a3d4c335141e182408387a899470acc12b4a0f897e283a64fc56f1937178432d477785622f3a2bac7770ae9325e0b081630371324e1608352940712a45014c8f88be447a2c7c4ad0b1d2c760dc8b1d037932362608c6699130cfc642c2cb06a5163e2c78c818be619722f8c4ad1e3a19842be858f0be131f619e82bf06a531ee16d82a698f317d432e47438676131c19f8195057e31e436387ab06a60b6c16e82a50e86088263cc2bf0676131c1ed814b016603fc608cc1102e131de19e861f1ec93046175820e9303260435b4b1d80824792589c32d069d2c462f0863c830b07cc2958184957b068410f429b8536087a556c24105ed2aae1218a8d8bda3db20c2c04103091e66078879895072a0c38d45f98bf217b42924a83a3ee0d3a01fc03f01f913b619984ec94ff013c7b34a7b821a130414591ad029529e637d86c28fe717e4288426f893e0c343f98108808f0d8c1ae8428808b011c022826e8a4b16cc2924a5d898e0cec0a543db86760f6a0c1c183008209ba523c5fd2311291607f873e8ee71dcc51d4a439972195c658417d86520d3a07bc0f702fa09d2508c8d90cee253a0c1c26f11e6060a507c6090cd117be11d85fb0bde123a308c6530c212826188906e940b129c41c4a01894e421a4fec6c313031ac40954907920e242c012469f8bfa1a7a432c5fd09562192378c5e10de124fe1a291ca91e709bc297827291df01e408c487595a219dc569486581f620e216bc6c705ad218e36186b1024d21862d0885f8f5619a241fc7430c7920ee0dc81bf00da418241cc45f203d20de30f82a687d312f439b874507d211c421f48358d6e1ac4094482d86620ce45e847f38d7a1fca415c34106a520a62d6866c8af316a42bc47778eee1da22dbc5030a1216da413c58b0b8d209618690248d27103c30b85ef0d25203e1c98ea68ff308ec15147f38f4a196a3f7c2eb03e5139e25584e68f4f153c03981a88f330c347d7902484c3098417b47918476187c152478fa352474c3364781837e06e403690e88efb01b4793477b82060a2a29fc4ab0a7d1de626390b48e9f08ec0bd87850ca21d3a3b9c2b514611d7607f814a8eab0c74376474f84761e141a18653091d15e62bc91028e93151c31847438c061684334472b82de07da392c5a121f91c862fb82768e3b17ec0bb82748e1b16340fb46f182d209c2376c5891e391bae0b3862c8db307141a385b1020206ac2a790408da7068c82046d18ade3e6a367c47523651b3632981c905ed05ee18c817b0d9717ec13845d1815e174235fc17b0bf609d2354c6bf0cb51a9e0b781b8847b04cc11e902683cb079437286b88d4b01dc0d446a381e603dc01246a1898a42d234fc31b21d51a6e0828bc48d2708fc2ef437d86fa00e2345c27104e6012c0c14687908221142884685928624fc2884681847e17bc84f46598936127c4ec464b8c3a4272316c23d004918a62fd863c8c273be419b86ea8ba312bc0a245b98b621732290c62d0a4106ae11081ab0449158e81c8eff05ed06ae03981aa8aab40741a7453f81f60512292c5b50a211486314851089e30c7c05781f889df16c42e344ed821a13040a544e7863203ec057814489cb05dc0df448f8a22122c0d182a4891718643118510883305dc0dc440582de06fa1fec5ab0b5e14421fdc33320150fe602f84e687b314ec89843cd861247ea16ac30305a90f2e1cb9128879314e47bb422d8bfa08b21e0c51721dd0ed61f991c2871b1304902438b860a40221b7c31923350d2e02c900e861f017c89c42ed8c961d3a167c30904a505b618e816c82130c3408442ab80ce139201cc039148d0a5e03590f0852b0c2c8e4428f80ca1d72063c52b018d0a360278f5e84ef12c48f3425f809e3dd212ac3470b6a06648204253893a47fa123c49d084a47fa119c6df053207ca118c0f9028908b611d80fb09e1083e0ca90f28413186431191fc8407132c1a2866e83d3128c1fe84e083bb17f421641cf820640420cdc4c1020a052a0b8c3431eb905b62fb865e82730bac16d816f03e9042624f813e82030d1c2d8866c81d7186c3c840df814e0c7c0b782c9206206fc1758085010e09bc07990e0818f011c0f8818681730f041e58490816b149c2744055851e0b3c146403b898a41b40a4403180b2426a013c06b2115001e0038027194e00c403480c68063009c018805100de00ec1b280d900a900ee17382f10076009c028806d043e02140378e231b96345c7038da301de08140808e3880ab388c70383911c71))) (q (q (ReplayFast.packedGroup 6 0x7f413d8d09086a44bc731418b80ae39420b5c6530c9e018c0c8827d224614cc0c58e7d1cc5015e2ad90c10b7e06d40d8865305d2193c177805702d60a8c377853b19fa2bc46b24cfda14214ec72b8d5719fa39dc6ba827f1ef606346af82071e2e35c273bc64f0d06357c03382ab1c56448c0fe8435225e35c272bc53b0ca6193c578c0630322446c0c791231bf637f40fe8e788ddf06c417782e9036a05ac151855b00ae4304328864f1aa21bbc7328d9d00ca0a3c1c0837f1b7210d431885471cae36c468183dd019e3682377c16b036235440da8d9505de0ba4151855b00ae454417986ef0a9a15246dc82211b620a04578820b1d451bbe74c806f06be194c32881610a2214bc6da86ef1b720a042e98e769d3314dc6dc86ef8d0636920b5c1b10abe1d9c827816b0a6614ec74c8e6482d706c40da855b00ae16fc328864f0dde05ac850904d04f63424753854d089e18c2753d0c10b7e448c826827b21421234328848308f6193c2448ea70c62151c06690849d4f10d41c080cd1a2134260da8ea7019a3422753c55b0b7e437c0668d2682d71bbc0d881b50ab6015c86082e905de3a9c6ce8381086a3af40b582a5022d05ae32982f305d2193c2a3816b0b813af672b8ea29d4f06c475b84471b493a6617782e9036206d41c782a506be194c328847b0912058473a85111b3214bc6da80391a5a009c22384288ddf1bbc1c781b1036a156c02b85bf1d4e033474c4ea7836236740308ea3819a340a377c1b1036a156c02b85bf0dde033474c8d9d00c2340a74cd0a100ce344274acde900ce3652748cda100ce38826c9c5490b811bbe0da8f790c85015e2df82e905de364c6de853b00ae0a946f0827f21be3dec0c6805f1b8a341c3278f17175e37642d28ba480af16fc6de88051aaa430402b838f1b89015e32782ab1ef638ac0fe827b086a44bc6ec8057019a341a2adc1b10eca1bbc6e88d930a763cac6ee855b0a32370467fc41d1b991bbe3b281b503620ba4177855f1be636a467f8e2900ce1bbc301875f21be0a946b486dd0e5a3a3e89d8e2a9d17036471f46ef836a1d942af8e8b0dde37ca745ce6b036236a4329864f03fa081c7318e798a8e170273ac6530ca205841ae85310a2133fe67f8e6b0d06394267fc1b1036a39d4706835506be36a46f986530ca20ba432782ef02c2180c2a1827f054a39c428885130a5614bc72f8e670ba633fc7318e791cfb07f42e04e799b5209fc2a1806f031a1b6c3a88e77a2aa183a67fc2070ac233fa738cda904fe0bcc17485491ce139d61af8da91be6194c179848d0ca20bd424182e908f60bbc0b0853119da144473582a50a9209fc738c2211cc6081c5784e69a2623cac7394e658a7214ec6ce4e619bee03bc6f64e5d9caa03bc71d4e57a18216fc8508db11efe3672729ce291c1a0e546564e4f8a32145c70c4e4b83b63b12723c2c720dd14761c883b10a3a0dfc000836a890f129c24384309c870cb417d8239069e1bfc389485f898e0ce477c85a50d8e217a14dc2eb05351d4e18e84a50ea539061a0866e9c7b040c85a82b313f91b3618c90270d9a16ea226c44d224938e605483d29c6b1fec3ff82b10fe938be02c80829c57151486d4e27a242087a711c6771861387e33c8b909c3712848a98428835301b40d44e1786820c441a94e138e761352707c3111b560d4a32fc3170cbd382e250845d203d381e41291450295380e1c59145033537fe2c48c789bf30c5c3764df5868e19b22bec57d220537c605e915e9b770c1409e414f8676053a149cdbb07420e6c7d841a7834e069427a82928f230af43c846a785921a9a6cfc2ff1b3d164619085908cb3125c32c422d863608b2208c30523e5091612284109bd70bc4003856f05be07e21b6c06706d9091e18482469bcf0cd45774de39ac21d626efc32f06560ca457f4d5d9d460e747584d599ab23c1478a82071e1535666ae8d591f3d375e29f81589ba70c2409f4dcf85b20a9a6cfc3091b3d371e196819a9b8715442884dbf9d2e0e4c74c4dbb9f6e0e547de4db79fa20e547e94db39b1636367518d8d1d6136be74a8e8f07263a426d5c2e305b209c26d3c5fd0861363e0b08d8e9b47125c24a8a549b3f0c34553453f863614fa50dc33b1435366e11f8f8e9b2f0e847ee4d9185fe04fa6c5cd8b1fc60e547f84d8f82ca07d26c6c3931d51362e1cd83a11fb1362619b8afe9b0b13e49124d8386e6003c2884d8189da233a6bfc497093225d26bec4fd0a16167228fc4f50a3d35ae1328d6a9af7125c24c849513b9094e18582529af32e842768c009aef0cdc5814d6f9fd63fe41cd8eac8ff341740a5407380e201cc3fc4d6b8dbe099c2174d67892e12545f74d61a03642d2316d0390c5a0bda6aec20b040a3eaa6acc2111f91354e19b833315dd353e76581e11edd35367a08e93023e3c8237fc3370dfd1fce2f687f298f312a463c4d4586a23cea6a1c337033534fe13b91c1238d34ee293859894f308e418280f10ef229e412b4d37820a27f40cd46ffa0361bfc3838147041a0a22699c23919c934ae2d0866a9a4b149c31e4d23833a06f234dc1030d3533ae1998cea83f70b0c0ca81fb02e1347e29581868eef1ddc5c5471d85921c7268ec4ab08552a0e1948a828be7059c0108017022a0ab22c8c5910be6197a68cc23914f70ccc53d45d18952) (ReplayFast.packedGroup 6 0x15248508d111c6e446c6af826300e201648bc808319be00ac046855d1a71032e0c790a100b2448c13e876d222a45e4065803103fa08d417982e10c9e16f42e1916506d307e4164825e819734840658cee84fb157c0c742518ca60bcc174864f0a923c5c10f85c0831f08d46d48027195a0bcc17082c9031e35a4128827d1c1a013c12f824d1c520e6471f830fa2ca420c0fc427d995a01641b28e531ca218dc31c8e6b1cce0a1c2a185d3209a1b6c3a8860f0c1610d43338f8b1cc509461648027195a01646e886530ca205841288e0d005e020c34b8695209e16fc8918e6304fa38a41af85490a22144c8a5427d8ebe39ac31b8e5084a301646e88e7504be09340e88e290ebe0944735418f846a0b0c1648027195a063c187827d1ca2111c3b788ef09ea00340c3427d804e08d41618cad0592063c187835f1b5201646e886530ca205840e8817304fa1442187ccad1c1a00bc6d48dd11c52394c2a283691a363b841874369805e01c471786970d2a413c8608e2b086a422c6a080391ca218e4733418f9b5201646e88e7504be07440c782518a8e09420c7cda9049a38a473a804f00b20bcc1708553031e33a40fc90831c7e0e648bc869505034304747418f849a38a473a8533009e0d740b081f101ae01646e8864f1c7e0e643948d1b00e2023401280e11a8200ac04186950b7e173c887818e84fb1524128c09b1cc5093673a85491cc6074402c809b1ba108d601381bc8323009c0418e53024a00de01b8e5083170d4c126416b8ca6123417a848308f63874700835f19d903be88c914e81cf36846cc83c51b5903767128e091cb2152473a4057888a18c201bc41f1a8100d628a8556804f06c40da805702d6009c01a8ec3006e0bbc17482a30ca2120c32784891cca114c11a86310a8e37bc71283971b4a39741c180e6806f1a0c01b8e75083e03bc6f480dd1abd03be3418037083e10741cb818b0a8e39942ab87650b7e03bc6de8d951bf63a5489140ef81ce35440908d2c81cf019c3ab8d55224635c201bce65006e0e4c6ad8d991bca20142df87650c66033e7278556806f39940c84035804e05ac02b81b5036200d47328037019e039c07781919bd236746af8e01100a146488c40ef8726356c6cc8de5100a09f421d86db02421d4469a860f0842174c70c40e79c6e0e4c70e40cf8906122422d804105c20bbc2988373083a107c13981870462033c6fe8d750242352a067c2e105de09cc17482a3019e36546ab8de91a620a1c21d8b4701e226b2067ce65019e35446ce8d2d1b6a0a0421d8251168d033e13f80cf1ae634a46af851704a2174c3c48f7a819f201436d8751019e10ec06ec1211a71033e13f864d02422f245a3860f0bc6352201bce65046a1bbc6f48d5f024234e42138640806b009c241848906d2009c0b58057036a06c406c806f06be010432982f3091a0ba432782ef0912058406980cd043e024401280dd01ce107c01a8d93006d00d61aa839d1ac636846f68ce31a2a018c402815d006a022c88440379b32336c7028d0d1c2a022c1fc4027804e1e2c01b8027071e0d7c0b581b50362194c32881610c8214bc28885330a9236946e68def1cb63964704827f040e146488c818c806f0bbc17481b1036a009c1c782a505e6193c73a8549044236946e68def1cb6396413f8207006d009e0b58057036a06c40c8802715e2112420f80ee804f0ba417780cf054a009c39680ef15e303643b4c769072e0e7470047699c420e4c70240ef9cca010417982e105de14c41b9841d04e6061c8bd80ab03f215bc0778769072e39340c58e611d22368469e8e4904fe174c82682510f111da617082ef04e60ba41528de91b3a38dc69c8e3304fe09445a5472d9cca08d471286ef872e36946f78e5b1cba019c86f83838a2a4462067c0cf032108d671283931c110646712839701b238ea067c2f305d206446f48dc51b3a033c2a382211c62081c6e28de905c20ba417786330c460d4c7198027069a34e41398af0819f39d4700839d1c420d340678f731a21064673286510c9e0e4c1cb81911cea18c46cc827b0c663dec0c591188323188c2a384f500820bcc17082ef004e18cc139818703a2062c0c88dc11b9203bc1e381f8832339942ab87690de608d41a68d951bf63a5404d418b8a2a145c7278e4901de39ca0b5c057036a06c417982e105d20bbc6f98da91ba205ac71480670a8a062c0c8827b04fe39ac37785470442398c10391230dba1cb41c180271a82394431983531cce09cc1a68af184a22b721c1c43507060f7474546ef8ca2193c31884491ca1064671482e905de064415286231cea38341c88e8a832338a46e88da905e60ba406c8e3f019a087c68d820507be2bd20c5cdd1036a37cc1a681b11b5206d46f98d6904fa0ba417982ef0546033410f8dd11a360814170835315dd05ae6e881b11b5206d40c5816b019a36a46f98d6904fa0bbc17482a305e6087c2ad80d90321156e329864f1b25062e0d88da9036a37cc32982f305d2193c177838f1cd60a9413f818b019a087c06c8d93032338fc68d8e6307c22bd20c5cdd1036236a40b5c207040a398c78b8d1a80af06d40d882e905de156c2df80571be636a46e8816b1ad20644714818b0d0639ac1528e710edd064602b855b0b7e06c46d48dd12182193c033854505563dec7159123061e)) (q (ReplayFast.packedGroup 6 0xd2c65a405b8a9632d47bf805a80c314e421a838100c2016e0688c82809f112406e4005800600a40188027003632b429c8c95035e3264329865105c20ba4327816100ca0a3c8548381197a10d42a786310a220d4c0ca834d069623ac42e85a51969000e0188027003632b401b8c9d0a3200a429c8c95035e32641ab865105c20ba4326864f09ea14ac2978cb1197239a43b38005070210d40018c8b051e32f43188353032a0d34521834b0b8e302a001d04f21c6037465e85d30bce0d9c89a857100061c8a002c539000900060188027003632b428c80290a720f2473687670eca31fc82790c100b632d4027851d000214ac658404f8a96194c32783df0b82087464140018a72194c32690a90a3a0004658804f02b5016e013801b195a14641e4876521821d9c82785391cda31fc01486530c9a0f741e5851d000232c4133815a809f07c40274037805200c4013801b195a14e4329865106ba14c473a90d7033206742a78cb5197a157c3b290c11efe0a3c6418c8b005632941ee817f06f500ae01881af05c20bbc01540298062009c00d8cad06ea06bc17082ef0726431c64e8ca5005632a200dc375006206bc01382e105de00a400d83991ca6394471f802b883a107c1398262803700a402d837500ce006c397869d010600ac01b401b805200c40338e750a9e39ac329865106ba14c486b8e63033a06642998a7d1efe0a3c21a8d1b003635a2033c031005237440d78df300b60dd4706802f01061a5434c90c10de6019c731853d1efe0dfc68d83dd01a238fa041c031035e06446f940678ca6193c2a5916f0b81013e1d7859c80530e6c2af804f0062019c73a854f033e06740cc86530ca214c41ae90d7073614e43b290c114fa10d43b6911500520e6c29c805b0eca43041bf8a7d086a0f741ef81231a42006c6b8402980b6020c014802b031a03fc08c809f01c2459469e418d831a33dc1478cc8831b063414791651c9906368b28d62813f33148458cc8809f00c403386530ca214c41ae90d7009e0e6c29c805b035e37ec2af876521820dfc1ee8ded22ca420c66b809f1bed019e1cd853900b600c40d7806704363792033c06700e21772033c0671c32049470484211a690376328864f0a9e0a843184067873614e401881af00ce3cac3b290c114fa10d46f28125024634d46ad807721e1019e1cd805b005e46548cf4031804e08d40c780311922019c6cc83a11b4a18e46da86371b720f04038c767209e0c3a033c0270062324411a818f05e60b8429880671b3a01c46d083c5078e0da2038c48306ba0584298847b0ca6123417a8ced1b720e8c6d28639083e36d469683c100561db488a811f01063544029907a80cf009c0188c91046a063c6d2853100ce36841e383c5199e027c6d640678c7236d428b839b00b60f243b69115010600ac20f8d2c8063063c11a802700620b241408071193a019c86382631949019e0188027031e03743b285bf192a0a046508067224632d415581fd0696151c65e911b191614ec8508c83031a09ec860817f1c5501c60188027046a32540c780dd0eca16fc8508c83050232840339123196a0aac0fe834b0a8e32f488d8c8b00e21d9c827851907260db465480e10c72321c13e8cb88697194c32785c0850300c40138c95031e03743b285bf2142320c03a8f17196a448c0318c8b20f632a213ec393007106360c68f7b03fa081c650855b196903760188027046a063c29d85570a2e32e431c8ca8819f14ec28c85568063063c01885bf0eca033c1cd827c819f00c42df87650dae413c0c780cf05020d2c1b28e3b01ba0e8c83c428185020d2e704830f8a320e848a54281850214541e28e54850314ec2ab40cf806216fc3b286dd222a063c29d82350c72033c2ab80590a2a145c0468e73074645e414c8cf2819f08d431c80310b7e1d940c7853b019d099e1d7852b04cb07c42ce403180b2063c11a803107460e841cd82c904c9042e6e490a12246042a132c2651b82098c6e44265a142448c08582631c02094470a42638196097a085ce451c423c5c68a40cb809e0bcc170830e811b145428b8e73078a3922018c18f011a00c43c6408d805e032a018c059031e0234085876d222a1d948609123214214ec826827b006207f470a8d0d04c6446c6ad80710ab6380471584352116020c0158d3484c73854329864f1cf23872085c53b00b2086c6e040cb8a3244d4822810a811b063c73a808d0196098c2a490791bb1098e0658dc5233e33fc6ee40cb9cea14ec02c904d04f61d940658dd90a92151c6e28de122360a046aa40cb8696341c3b6911500b2020c01480c919a5023602c818f0a7608d489180cb011a099c1328e7b1a8e145c0158559231e38ba046c05922464284690853106ba14ec8268653091a0bd4241847b02c20e0c73f8ced1c62098c8bc8cef018e39bc1ec8765218238ac0838d7100e202321c1c059224642846908e750c06446c2a98d7100ea0234677826322f1023602c80c7011a39bc84483d901c21db46a391152331032e0c7855f031e08d429d8059209a42840658e750a8e0e0c01881fd04c60e3c88d917904f6193c3b290c11c5610d42de82c90a8a006c2238cc08a8b3324223c0c70b9d0e3e02c917904f6349c67b80830056352c13280c701aa0f643b290c11c5610d40838d7500e2422a1c1ce750a8e) (q (ReplayFast.packedGroup 6 0x17d404140e1862641ba06ec2c51c2d032e27d801100e232ac1888186813f256c33a895481370d741af8d8c811b142428184fb0a1a1a12041c35d06c6174203dc36106c6137426c849080ef0e844074071862632aa034c3111c8d019e25b84b51231019649083f3121d018632784cb205d017e2f0843080b742d44534059899607a202bcfcb08763d02029c0d901a63b6407681d91f81013e2b285690449012e27a84ff0b3100e61498dae806f148c0ec81ed087100d682891c7094a0562018ca730cea29c2015c5fd04e500a609b8158800b00148c340038a3200e41be904f09d63bea000c003000219343278a4d149e19d433b8a36804f43fc520801b947619d451f4005809644fa001c01b000a000c7298cad1c520e640138e3e8037000c00290c700360e6c1c980371939006e0018005218e328471083a1004e3802002c00301b2006c3b48e290006036400d87690009006e06c80310006000414686df03a20ba4179806900da087c170864f22f616f400d8e211a2236746e28e3107c200aa00dc2e905e6087c32785bd003600a2015c205165900a617482f3043e374432785bd005236846818db107be082c59640298c9e16f40148d151a42081c1ee8b2c8053193c2de8e63040a0f8c509401b872e372468a8da1005e3912002ce0d072238fa001c0030056000400d4003800a000c70681610a6200a46d48001049a0a32001c0050746013c1af80010ca6123417a848308f60584001828d0a6229fc73a86df03a200a467682490a6615241d7803500a6396473f841d1cf6174c2f487830b7e446c3c58d7080a739d4299855700b21b7c1d78001051a07443b387650eea16fc8ae83750216120c1af816108f6194c24682f50a6233b41e280d51caa446c3c58d6c806b039c6d885610aea00d2001c0011c12014c70c80031b3245c403d919104f61b5421a84451c2a387429a85570ba61daa001c53b00b2155c3b285bf209a09ec3c580031ab60a1c70e405386be0dd4329865102c214bc31c80290a2205ac6f28d990a6603ba027c00506be0dd40008653091a0bd4170848305d211ec17781610a2614540148ced01ce013c7048e4f02d618e41528de506a6370413f834d1459013e0008a7f0bfa0232015c005000232b464e8a7f0056145c2fe8cb8805705840028c9d0a62120c1af847b0ca6123417a8ced197a00ac6564037804e3292015ce750a66000453f82491952107465c85d30bd2438c90640278002032c146400586be194c179848d0ca20bd424182e908f6193c177816106aa001428c83a1005600a467685110a661524013805300f201d4037838519160ab41148c83192232f465a82870422057457b8af515fe064c2d186052315009e00283a102c200ac014803119221944329835f0a221524241847b091a0bd46768cbd1952000417482ef0f16322c1568287196a324417982e90442009c64a403180023e4a017c05f013500ae00283a10a5e14ac27a851906aa0ba41778279202e014c03c807b00de322c6488ca9196232e4641853b04a232d42b08211005632f431b82a3000500ae0ae85d3050e13cc3938192800b00040028cad003701bc7c9400580020bcc1748e51000a18dc735878b1ad2006c8b88da9050e09447318dd10442009e1038a0c803718dc17482ef22420ab2002c78b009d000e328864f0a9a015a000c0312242000c0008027194238a41d183a11c4238940158e00800700040028e290006006c0388001000a157c71440058036000c01b8031035e000c0b080290a5e00142a8802f009f37cc0918d68806f01c42af402f88f612243b78428803700140018001006206bc7008de50aa2048c6ad876f1c11001600280010062058429880291c4200ac7124005800200c40b080050a5e00a4017801b1c0100be0b08031000a14bc0148001006e38b471480030ca6193401783af076616740f88cde805f14640178efd06d500de018800102c20014297802907de194c246865108f615bc01b83cf1c020ec44768c1521ae172201bc03100020584002852f0052006e20e8e24800b00c4890801b0ade00140018001006206bc6f48e291cd21d9c82781251c4a34e420f8e01005e3b1a00dc003000200c40d78161003614c473a8029033a067c6f481231abe049482f8d388037006c0028003006e14ac70880711cd100de00d80050006000401886530c9a05840148e331c023cac0178e6d0ece337c82790bd075e099471640298ca619441af8dc28037000401886530ca205847148e5f06be154401440058006000401881af0ca619440b085331cea001400d8e291cbe0d7c014c52b0a21006e01881af0002000c2998e7502c20014329865105c20ba429b801b005214ac288835f031637a2014cdf701aa048c72a804f1ad9006e0008653091a0bd4241847b02c237146f08dd506be14ac6764005800a37947068e010a6e38740918d5b089e0372002c53309c600bc1d8836b209e1d9c2af8df31c5201ec0918e51213235a2001c0010062009c8908ca0800300c400081af000614bc3224003804e006c0188001035e00a40b08c99192a194c32882e105d20d4c1a688c5212a1442000c029004e006c6568539006e327428c912b02c219443298003004e00c400d8cad005200dc64e8001194a0014645806100b61444011807701a2046464181951efe) (ReplayFast.packedGroup 6 0xe0e469835f0046006408a81051e8e00ec15980b3017a200c4518c1110b9032e04e802300320d0406c8d0b044e05441c180cb01360f2c4158311022a0e141e443cb804600441ae8363058e18e431b80fd0795032e065809c87b30d041a28347119a232446288d3114621741d280bd07f5032e46280d90706202204ec09d06fe027401180190682089c08a83850196342c0a883c8879710c423a8e408197140c06582cb0b9a16c441d43c99afe1ecc3fe88110666380c3fb43c5910620bc16787b8813b0274466805b078904be24b849511ca04bc46443c7871e3be21e2c35f0046006422f88c5022a234c1bb81051ea90f0616e882a8767125c24a89128763135439d8410871f417426a43838596032c0df405b8046006402d83830c5e04541c2c3450582187c1c0cc7b1a1d019e19b8e0280b70a4c1c08383061e016c3e683f50f89016e02d88ab0682089c03380f11c79016e25b83f508221acc80d805a87030e041c1c8cd07ea23121c0c37f110a0fd4440437f86220df61a082ee85270a4c48183f511d90dee18882ee86970ae470b42ef858e0d4a149c3f707e623c213dc0f10255064e0c988c884eb024c6e942519df20e9405e83f322bd083e24c84950f9106c6255845f085102362c491c6808f02340d880110046011c1ae8363095204de90180fd086102360d88047011a12a409b408d8fae023446c8047055e17dc1a5820e826f06c43eb808d11b20cb409b82ff0022008c00f80191286011c0978907093a04f435a87150a12140c27d850d069e0944435822b0d0e0976190917c84a306c43eb8137011a236417f80110046007c00c8943008e04bc483849d027a178435b86fb0bee223412e8d0502d208e440b88b3032a0b0c0dc41b1a3d6011a097c401010712b40414047902e04bc13d88d9008e223416488f504a2252409b85fd05de1f5c41286b714221ac431e81b10c3e09d2097c27b11b2011c44682c911ea09441a6807f129204dc09786af0d6a209417787d684a30d7c1ae8405007206f4422822b10d6065445982b504a236dc74e41b1826e0d7c1ae812f052623d2057c35f004600641b1862f099a1874089845a808f09ec0ac837b014e09ec46c8137036215bc05785e10956011c22f82b7125e096e6e3810513f902be4a1837b063e25240578ce10f421bec1bd894904f6236418081370046006415b825d04b605a411b8239142207cc459861f05ca0b0c3178a7683630dec18f81f703f20bac17284ab04f6236415b800102d20dec18f813112920c0409b835f00320d740a2902f09660df412e82570bc208e402388b308be0b0c47a892f21e20a8c08281b104a23d2a1bec94904f6236437b901b1b8e42d449788b30c5e2842057c36106ba124c24d849f12161f5c2c680ae86f709ec0ac884504f623644a489430a1213ec508830f0b3a171c2d085b110d624741b5c22b06d3070c05e8612861f0d841ae84af080202a41e8427b811a09ea132c0a90a7d083e15a82b71166223411d8264811b0da41b58949062e0c3c4468305026e083c046858b23a2124c1bd813c841f2114046820f10d6070c1b58949062e0c3c44683051bf220ac1a9890b129e0c9c19e82cf0c921aec459437b8d66406c4158d0f129e1de4459436b923a083c4358137104a0d9e359901b1df1083e1b3894f123a0cfc09b8023003213141b5835305b60c5c4a488250d66406c85a88b30c5e0454107881686db16c4112436b861e0d9c4a7891d067e223409b8227058224bc45984bd1c790d9e19f84c706760d9c1b4c2cb102d0d9e187888d026e0d4c16d83171292127c7038e0301fe040c497873f11650d2e011801101f90c3e1888817058a41bc187894f102e0c4409b886b066e31f445984c70206381c9018948861f037440b42ab8682089a09bc30f0fae03c44468817026e2364074830f0fae03c4155888c861f12ac074815111b2142428184fb00460064286835d06c6007c1478431061e25240f6845f0c7218cc446892f056e284434281150202041443580c5123a02f4775430f81d20d8c1ae85f508610bbe069853e84eb0ad445941ed86ba0d8c2558da6826f0d24074850909f600441ae8363003e04dc1268949059217f42188275142211d4253816f127e242c058859d108a22cc0f68099056a3b32155c311058a00ae1a982e300550a8625780a902890a3e1ae83631a390a3619181448503035c29f427f85721d0213ec4ab086109ee0a887d684370c4410d4267895a4802132c5f7063a09ca131c23b068a20da128cdbf07360e847e7424d86ba0d8c30084a9086108d61b0835d0b2602ac82442298c9a04c4258902e843708ec15c827283e30cf415141ed929215cc42241e1816605220e8c313062220bc4418885033f15cc1e640af815e0f5a0ccc3450f21064e1f988cc813b026c462408386c20d748f0407b813601ec0ab88c480f7026c0418019013a137403d80610c9a240433b88fc8107026c0c889010cee020c47e41918996063e25084e0831b1294888418b921e15cc425405780ae3eea0bfcfbf1ed60784764415b8cea2392077c33f2189026e1ae815b013603ba0b5c0cd1e21057635586f48137036404d415b86be0d747ec809b1fe20e7406c8fea8217076476f40ef81de3f741c98ff881df0e5c1c88fe281370d7c1ae8d8b0135039e26684908107)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x427c33685ad04990e262648388888b12ec3fc84d4811f159c04783ac8007000c6c1443980061baa20fc0030c59107600186a287fb000c3f943e1800633c21eec00319e90f5e00185f08797000c2f743c5800614921d9c0030bf10ec6001856286c7000c3a7436180061482075c00301d50826001820886bf000c27440b5800602d206fc00301bd0d7600191bc861f000c247429380060ff2147c00309150a0e00191f8849b000c7ef4235800647f2114c00320b5083e00191b683a3000c87041ab8006435a0cfc0030bfd064e00186628317000c853415b80061442012c0030049050e266861d0cd505066728714813f314459985a518d501ce205845d085101160018343038a08ec3c2823d026a37ac022802500e62af203dc30d01320502032c1d90ce501862cd852907a1011e001852b09d100460069104800700440e8804700f6136c26b80028023018422f801100f6011c0ac828f0286280c0ad406180220194231806080cb004403d8061808e0564267822902b5000e001828300c10066265866a8023004400c8157008e12ec032809f083a256c68988b5071e1de2032c01902ae011c24c81510fb9004600c801102ae011c0328235013d016e19e818a80330064001801102ae011c02d882707b904be05381f28033006428180110626343c097906100060b2c2e680d9037904be00883131a1e000c281833f038a32240d540ed81d204f2008c15100220fbc0ab80470692067c02d8401025e03b410784d50eb61ad40c986750765083e1078157008e00440cf805b01da0d24200812f02a20fbc26a875b0d6a09341d89203105d0936184813d01d203c412683c4841f055c0238011033e016c0768349080204bc0a883ef0fd613543ac901b216a1eec33a8d130fc5067e0ab80471a16027a0c5c2b921ed027e0e8809e815f0cec0cd409d868219b2008c0af11f202bc008818b0139004600880af01a60d841ae83d107ae0f4a0c5c157061e011a076c4b906c500460ab80470526142427d8011015e1662008c01106be0d747f78fe11ffa0e4c05788f88023000c2b7818b0b8a23e40ab804709f6004448780ed07c1062e057818a81db212c0ed80ed02da061a0c9c7eb122e0b3c42b40af80061732041c39707463a7a001c003008e118c03d40038796020c00184b9015e19e421c812f0cea064c0a887e309aa0ec43ac8897203609fc85a88ba83270f2c6858438825f083c0a8812e815f000c33c8083015e05440c940af800619d433c8083032602bc6858912815f0f2c1fb805b015e107a001c19f0796173c1e580030873016c0ad83c989a2008e8f58158803f15546e340038796016c041891707920f2c02d808302a21fac2b78917092a067c1af802300320d7400f809910ae0c4c2c5896109760c346878113118242d408183330d823d547038f531eb21e7407883930006196a00fc3cb0106016c008801f0fd610e405883130b16258425d81091a1e1acc6b088c088730f2c0cf805b06be0d747698ecf1db60e4c48043e186be0d741fb8fc31f660e4c7dc43c987e624a21b1c4b7125109fe188827e833f0f2c2e183ef0106016c0cf815b238e083c0b68363097219e43e083b110fd0d8e49487eb113a12dc1d8419f8796016c28485030b82067c1e585c323a211d418b865f02a20d7c1b1833f20de0b2c649816d0c6a18e422883c8833f0f2c02d85c307de020c28485030b8205441f083b30cea24a448b87eb033e215a1d9c3b3122625843f188510972384c16743dd904619d440f4083879610041e5805b01060f741b0835d083e027406984a707a1107e47e86751201056e0ad89610cf623aa0adc67902b50f761e5805b07ba19d448083f512510f761f7808311fa0fd449243cb8b6e0f2c23183dc883b055c1e543d78a1213ec1eb85988317062c4aa43e1838a0c4c06b81f887bb01ec02381d10b6d0f5e2568596879707440234125824a3c620e8c3e107ae074402d83cb097622d44488e3d01e20f721f0c05b0a12140c0118019068a187c113866d022a16ec1ec881a87bf12641d843dda3d61f721ecc2c323bd0f5e0e8805b09a20f2c1e7c72102b10f2e46f867b12a907461a0837b00b605443ee834107960d4c18b850900b613ec189859705f212ec1b0835d09320f641e784d50eb61ad409f809307ae0e2c0e843d989320d041e5835300b612ec25380650762074618b81d1112d0f3e1b0835d07de0f3c03243cb8682008c00c8227022a0e140a882cb079320443fe87b30fee0e0e19984991c050e061608380861f0fd4490409d86be0d7404e8eaf072604de1cd8ea0813b0d7c1ae8fd700ee3fb202dc05b013a032e1a48ee2815f008c008835d06c612a42fa8136813b0c3c057809d0646032a04ec30f013a08a4065c05b0976032c33d8924813b0c3c02d84b3013a240c48c849503da0fdc478409d813a016a1b6c37707c9032e1d9805b01960fcc02d81ed0cf624e20f6c38f1b8d0276187809d1406032e33d8912813b12cc24a83f309aa1d6480d867b1406371c49c409b868e0db202dc09d0802016c1af80230032007c06588cd025e232446283a50136117c1ec88d306ee07b443f83830c6e040408a885d018a041405e8eec83db12dc1ae8363240617f447281ed0f820c3426a87590eb61cdc35a83e5027a1684074906708ea10c20f6c0fb03d9) (ReplayFast.packedGroup 6 0x4ba019c03311ee42fa0f4c32d198613b20c8c2b1047234120c7c58b1b1d005e0b18165002d04660b3816122e9044e33c88208093170c11140398ea6157a010c2ff093a04f200ec0f10a49005e1a38220801f17942f184f28007000c2308017000613240c8800f02c200742af855905b20c64010832d109a25440f48911016235f404c8039116e0ad4766824703b63afa01cc16302ce189415240218abe005c2ac82d9000619dc11382a2802f00e4001855f057a005c01081130ac6115a01cc0030abe0b2430e854480070464265853708c6000c833850b0a0a058c0b284a124161382001c34705b20d2423184cb0a16141427e8165002e143c0b0818f01b20ffc06b905703e6000c02480388a6f0464258c4030b2d046608c82af0962325c40e44b18cee046415782a3992e208208cc55f0a0a058c00b80210a1e059c08c8631057a156416c8115054504662af81190592151208cc021002e157c25881190ab20c6429b89350cee24ea29bc537062a208229bc677116e18240838f508963058c15e853705510d4680c8a5c83231f7c3ec83510806118c33b81910fcd0d4633d87d2862b058c0b08c97055e12c418a8153058618d431c81bb01a617d429c83510042005c089802d02c220c444f81031d763cbc0ec8f408a73008400b8113005a142c28284fd0a1e235429c894b0d0a156c080892b20ae168c02b45c5897642d22dbc22b069d0c5664b82c90629168e420822b10cd15d61158246844316c411044b1992e00b416482c30abe12c4418887b113e08e446a83330976056485a86c10d861c0c3bd860304ee2384323867519ca236c473810110b112c60168c970592157c0ac82c3055e142c28284fd02c6143c0b082770a720d4444488af128a21044a5864702061a140dd80d90b9a16c4433822b1c850d460b181610cf622dc0e781030d8606ec358807f02590a36258828c862b00b42af8158809321b4423822b11b500b6016804905b20b1c2ac42ef8596325a0f8c5a5017a4732024c02d067e0cf41a083271a1607c4426895d112622dc024887083e307c4016833f067a0d04193864709760bbc44c8853117a21dc18381c3047219fc36090b485df19d40f8c55f005a0cfc19e8341064e21044a588af10ce01244444051893e0e2a024c2390c9233943608778805b00b402882cb0092157c326864f103a06de41086751025014601682e106a5012601682e105dd00b60078165002e059c00e802d062e155417b8007012a15bc78e80b0805b01240168165002e059c1a88050809300b40248165002e059c028c05105ed012664b81f0805b06dc0078165002e059c17b8353012a00b40498131001e005c16582c1058e1ec440e87ed00921fec3fa83090c8e04240e18cae836f058c0b081b703e3207418a87b1093e0c443fa835102ae204c1c584bb0d66406c85a81f10ff506de1a881b68073058c0b081bb0072201a29bc017004204520f8c163002e00840b3833d0a6e07c22b8c60914f507c60b1816703e1158e282801720e90a2e304828a8ac3126c64d455f8ac6054c0ab855f0ae203c443d88930942118c2ba84cb0ac115c62af87bd0fbe128423186770fce1f642658567880613822b1c15302ae008400780fd0ac6118c2db85708ac7054c0ab8021001e03f42af85630b46238441286b32036118c2db8567119e080c0cd833b11cd168e00b80210b46118c2db8935022a041478c45b78942142c28284fd0a1e132420584e108560ffc00145a3865a141400b8677093e380c2d184df080641d44ab89310c3a0e222d1c57d1276165e26585938942118c270457d899211840c745638abe21ec44984a108c62094359901b1b8e158c44345758cee22622a2c545103915c63db87cf0f7a0adc12d456d820a136a2b3cd81113d157e007802123d603f42af456389921586270816302c203640dd87f48abf129463c85f508c610bc216908322a5060633f81808abb1acc80d87788ab7133437e455982ce05842fe82708aab04c432683232071154626591dc8a8b19dc410453d8976131c2628c5a8a7319e433b89448a6f345c152428b84720a2a29ac61b0c2a093463c45338562346223cc57708f2419c23a848120a20b742b6447985b20b9482884790ad90d861b09096826b18ac275402d826604d4012802d23e914c6112835f043d14be31281fa8a4b26044124521847646fa28ec4bb07bd124e5cf867b09262f321f5c37707d5124e231851909262f1a28cc4610a2f187426584eb08160e2481684548a2b07342be451382a22e7c0a98bcd0cf647ac5e94511880e10c2286c61b0b6a37d2284c62b0c4e056a281c2b709b5011e0e2804689f7071482c8047843e40dc02381f2885310b46ed842889d7133433544e98962471c13b847b1a75138e25284c909c231e42fa8e0b00e6013484144db865a27f40a544d786ee3d5a249c4a1099613841f78435022e04142608bbf02ae2e7c6e386c50d1e0ffc5da8bab074a0ddc7ab83e5224a34aa248c4cb094a19bc22d906683df37c477c41eb83d607bc17b448f8942386c270847f1bb610b2246ca3d14e619dc538447d8cc211d423e866f207203aa245ca6b147a19ec538448989fe0af411d850109ea0c3a23dc321198e1644828857f02b5116e2a390510aca062a101c61f0405113e03a9076888f280c63c82db05b2)) (q (ReplayFast.packedGroup 6 0xd5c1ad84b5087a1d3436485e302960b4c2d1849709621efc25fcd0b0fc112c60a891eb11c50ee60aa87d502aa178c1dc43bb8cf2238a1dcc15111ad08560e1821482ab0ee4258815711a213040aa88e909d21d3436490b5040622820aac3b909620d6c1ab815511a212fc19d81050c16066a0aac33b02aa131c284415587760ee40aa43bb82ae0ee425888d1097e0d641ad86490776231c24e87090d8202ba1ddc4b10776238c6ff88dc87770cec1dc84b111a212fc324835b06b2127c38486c103350ee623084b106ae0d640ab83b911d20eec46584c50aae216c31791d7114216842ee4557866e155a1ddc15709620ee447483bb118e016446e43bb82ae12c446183f111950ee61dc83ef0af90ee60ab84b10c26231c324835506b60d640a987bf093a131c387870b0e6a1acc1dc83bb059e0e2c2b78093106621f439588008c4f128421c461389461324307c3ff09c10e9e1d380388c03209424f87c28b470d6c1ab85a288bb132422e44b18962183c23186010942444448a83ff0c1e178c2be893c8c1f1804258860f0bc615f4482460f8c0215f42f18677126e37fc499460ba15a10f2302c5cb0bd6064a300c4b107fe100c48644b182a612c22ffc0e9004113ee1c3907709ea00241b944b1894212c43ed849d09f6132c231835706b213841f7891f065a13142ab886f23aa16841f287390d6a116c1c58647111e480c4a945f986e601ca2f9c4630806138423b81430c3a16b422a84510ba301e483a44b1896213ee23183af09f617c42e8840312b117462e884fb08c60ebc2f8c4a109c211fc2fa8c791c363df421645d187de192427d835b06b2100c2638a0323d631e419087db0ade212424e809922b113ee1aa835b06b217cc2f888ff12be249c19684fb02a6191c1f885570a8a1c3c3f488790d7a1cd4167838b02120ee42e888548be317c42fc83f10cee248a2fcc4c70bf21cc435985f306aa0d641dc83bb0ade024c0a9864906b60d6438486c107b619dc3f08923059e0e2c05e884f112a3e6c43945f98c9217cc1ad83590bc917ce24e849b02a61f822f8c67711f517be2f189328bd3178c49b45e5898e1c2a2f1c4c109d242b46e345dd87ca41ac85a45d38c0629ea212c2ff056e10941c54557817a155a2e8c0930da2226a1aec34706b9143e083850e8b47116c3a3843c8abf1cd41df455786ae0d64262906d02991426284819a8aab0d6c1ac84730d92052a284c6c30d1a13a227dc4c5098e249a278c35b06ae043421e874d0d9213b20aac1550fa113a61ad8357020a10f20c0c32f0c92070c17e81808873118421c4491838a026c08080c90c3618540db81f8891305bc3c0447b8626321222dc35906b61c2222bc31f014e40da223c343057e476a20ec58d208d0ff684b84eb022d0f8628d85568007000c22343dd800613ea099c00302650f5e00184f086c3000c1b043cb800614221e2c00308b50ece001847a86c7000c274435d8006124218ac003091101160018044861f000c20e42ef80060ff2149c00307c10a3e00183dc8507000c1eb424d80060f2a11ac003078908a600183b2841f000c1b140eb800603aa104c003041106de001835c833f000c187419380060a4a0c7c003051d062e001828282cf000c1264165800608d20b1c00304510586001820e82b7000c3b141198006067a089c0030325018e001818a8073000c0ad402580060092016c0632285000e016800300720562001c003062a05940b0812e8073157c001831502c61a9a016c2ef0005005e2b980d48007000c00b87ff005a063c40c4017836e00e40db87b11026044c40c8017068a115a00bc003031e1fb400b87f104560bfc196834902ce1b0480d86b50e26404c1a780e9055e04620b3c01702ce1fc20dbc32d0692000c0b281610aaa04bc3f682fd02a6044c1a383450fe21c841158e35069e1c4c80d81679df22032001c81d02ce1ffc001867b02a6204a001c1670ffe2074001867b1025059e40e816502c200b418981f50ade001c0b38157036d046608c8e34807300e400144578c5e187c22b41e985f607a2089c1131025079604c81e5059d00ce04580328b1708e433f445d8816117422a45678b9a15942e744398992159a0bcc1790871158e0de8041037115662fa863a8a8b126c1d28472836706cc0444005a14a06d400241338266083c6f5453994fe0f4a27dc343038a087c0d0864d064213ec1078133155913ee190864d068607146f5909309f514d640586790cf6294c52b8a55088f14d42fa8446823f3c8c08f8e9a8a27100471c43cb857a0f2a0f5c00103d501ee24e807a80ef0e7403b429b85c60a6a1c4c45d071101ce250807284c70af4131414f898e053a1e1c5131361023e1e1808e861f0d0c18743cb86860f2a29bc2b314f1143e17d8a8286c70af41b1450b86661dea282c2c118ed13c626685090cdd11960e284f0839f125c2688465147e073c2454465892e12640a88974839f125c6d1849912ea119426890ff039e282c2738231145203a415b85051c7a28d2282c62f04b6299a279c31b0541073e24b84d121fe13cc51a832905fa368c15a81cf069e08ac50c84fd880216e20e7c7132036073a279ca5f0c3e43f408085a106d6286222bc1630be5063e190818e854702ac386416782ca059c327834105ed091e3268cbe84430d1c17b412f863e) (ReplayFast.packedGroup 6 0x19d461846f798ba19d462f46f583060bbc31f46f38cea3122377c4f51de91bae2e685670b811b8658d867516311b76527867514991b6e07f805a8daf07e429581f28867068408884328da3125c24a8b248d7742d457a46ab860e0c144e146a7847203c466846a397de19d45f8469d96be19d45ae43b985920ee234cc6990cf219ec63a4699981a19d460540798816114403c911e8d2f125c24c89c28d2b117c20584cd0c3a156c275902d08a11a26021902a8d0f07240fc42218c9e07141104685a2423e9a341c111021e0092130c67b189100060008260826f3abc03b81371fad19ce19783391bcd177e8908f172081103e20785de8c9716c4325408f811e3332331c0eb0b5a0272190c3211405197e2c880ea8ca703ac6fa4241848200921d9c5910766331c11a861b1be9190630a82348c732ffc33c8c6a84ab09542d8834709de19b430a81b68c67153c318462b836e171a309cef917e5182e3289092801f182c00740618cee2b32007c061001d182e03086888c0319dc59b45ef8cee31aa2f4c1950bcb05c42f1c0cd03790d6e2e7856f04120d6a278c3131a1d12fe33d8bfe89632e0c20889ea895319d44f74489893227b2239c6750cf6300a22dcc010cf231b2121d145082107ae2628c4e808f40dc0f98047048607aa20ec10308890eee33a8c6883ff1b04361867f0e0607fa1dcc4890c8500ae163802a86b72c4432d435989720fcc1aac3a504bb3be405e85a522bd059e67590b482ab133416c82df20ce15ac1eb405b8c4a016a09fc3ef09a9046625481190cb9018609f806102ce09744af86470772055424c84bb0bca12c407480f11136086e2fe821a84bb059c0aa813f0cea097435e81550772104444a835b06b247c4360827f0ef222e212ec3b902aa12641ad83590c9212e423941679a1604fe03083550772055424c835b06b223a432484b90cea12fc38588e30d660ee42548dff04ba231c167883280c3055425d813f00c2059c1dd864706aa10d4001861287770d5403081670c8e13c44688d0b126d0d5e1fa84d482cf0ee40aa849906b20d6c1dd413f82aa0d5446e82ab126612d4278806186aa0ee40aa849906b60d640b386470caa0c341ab861f127e18bc87e811b090212cc2d0870b08e6116c35986c90e721d1c09f8093083a157c46e891f1df2178c1f9886f07de243407086cf00c2410a2afc61f21fa155e2d684e98b520f4220ec2c109d223421e8c2ef0c790d5e1aa81670c8e228445483b902aa12641ac835b055622b425a870b0eb213541fa88a482cf059c4508d0b1171059e1ab83590c3e24fc87e84b30b42059c4a98923020221cc77c80bd0c55059e0b38d0b11b9059e30f893f08fe0f4408d90fd0b5a16a40b38c8100710f461218d2e86ab055433c867b06a90c76326920102da0c742fb847708ea160c2bb847d01d60b8c2ef866b0b5a059a1aac3d1083a0ee40aa849906aa0d644af8959095231e49018dff04ba15bc44d891510aa104404c855f0d7110762f480030bdd0f461e8822705b2280c30543d192be25641dfcc7908be15642c185770307188430b803882ab155c0aa818311ae0f444a6864907720d6c1ac8677128e250420e8909093a1c2c3988155077e210c2aac4a904b90efe1dc849d06aa0d6404c83bf0ade31e220ec15507a225340c188d7128219dc6ff8946830705541e8894d0c920ee41ad83591236130c0c18909093a155423986b30d923be43bc838b10d222c444582b9857228220c1c15507a2253448d84c30c920ee41ad83590c6603a4078888b062218044a3849f0aaa11cc35986c902120f6c77c8779012602cc4a08869116210742008743057208ec0c180da8c030554300463382aa0f444a6891b098619242f289470c0337e44a045e587720d6c1ac86008aaf05541e88557129915560aa83d10bca25321e8c15507a2251c001894088f316a423c43d182aa246c0aa83d111ae0cb41dc849f0c8e0d6c1ac84c50e1215543608ef910d20d1c07f8155044e24b408688b10c3e0f6440a43d18772127c32a864702aa0d6c1ab8359055624b4260870b0e1e1c24359868f0d82246c08484ed1df2024c4588869127e187c16090fd0236038408084810b42210c1f282cf07de24241e890ed07a917961ad83590c921792316c31f014e0512315d06b07d917760e481c71f9912fe33c88dc89630d6c1ac88bf077744f485a43b9877212c433a84bf02a20ee425883bb23d612fa258c3b9097e05540a888d723d612c22abc4c3123512c633b8946877312fc1dc815523d6177425886130aae24b415588d68aaf155c24b864706b60d5c1ac84cd055623748ee81431196216c2d084b7017a1b841f64613926e0aac47144b1896224dc305c953099a05544a3835706b247740a1892310e60cb42d084b7017a0fb4835814c89630554323867b125a182c2588941099a05541ab835923ba050c48d88690b42131405e845b0e720fb2305c155099a25048ee82270286246c43482d905ca16848bd836b1085178e1ab8359096e0f922eec155129a12fc8f5895f02a219ec47445a381d20a822abc15111a114262d68142897f0ee40aa87d50fa21f2c25f87bf0cf619e43f087e90fb613348ee82270f6a0b6437687c707e6155a25fc3b90fa212fc15587e8897f05543ea8675097d12c60aa8497093624221dcc1050772))) (q (q (ReplayFast.packedGroup 6 0x79424a83d9027f062c2d7813f0b990f6625d84950e8e13520d8c7bd00f606c426891eb0ed906c63de807b0eb2406c0f284d1097642d40d8832d0cf219ec0a680b307b247ac5eb43d98da614bc01341b18eb2406c25d90b503ca06c45d1867523d62e820d8c6d30eae0fcc31286d307ba1d6480d875b09a206c452e80ff07b2009a0d8c3a509761e743998495181e2aa43238573052a1c248d785e1080e0d940d84595863e029c81b8595063e071405386d68f83071409746d3831616bc0d1860b844603442e643dd868604c418f81c5014e40dc36b860b036e064c36940f581f203d4123c0c101860092023c34302620c7c0e280a7008e4162120c343026207141ee8247015a030406182408f7f0d0c11191ed0342058a3dec07b1dc50f2624a83c909a91eee4e1867513891dbe15e90b0808b0af4022407b82a20794155807b0ede1eec68589fa8f77342c25d833f06f60aac5c984110d66406c85a8bd70c4a0b0468782db054a065453a476f83ca01ec19d876f1a160cfc24a87bd1366040c3dd47bd892a18941608d0f05b60a9c07f87bb8f1227423b7cd0b0edd1ee63ac875b20361ad485a838b059e2a1a3b7c4bb03ca0cfc1bd807b092a1eec3b787b90d66406c85a8b4d17820fcc28e476f892a01ec0f2833f06f612ec3dd87bd08f61dbc52f47bd8eb21d6c80d86b5216a0e2c5a647bb89e218941608d0f05b60a9c07f8a5d0d821ad43dcc38b059e2a4a331c7590eb6406c35a90b50cc51ede25d83df09aa378c5a5478d8f1613520a4c27f172501ee0f2833f0556052433a837b172227e425d80f108221acc80d90b517aa0b040708ad700f61784665414983ca19d4155849502921e34155833f0c4a0b0468782db054a06544bb478d936a040c199878913a5052633a80690556125425d878d0f661acc80d8149216a2a6c2b983cd1785052625d833f0c4a0b0468782db05ba0a9415381a301fe052405982250b560f423d9c38b059e2a523c6c4bb00d20aac24a84f1078e1b843b7c3f309a91b865e18b7f0973040c199874e878f1d643ad901b0d6a42d41c58b4e83cb079415583c703ca12e459386751a162c9225cc1e51a1612e22ddcb410cea2cfa25cc3c703ca12e43b7849516360fdc2dd44b983ca0f1c33a84b902a2266a25cc4b90cea07941e384950f1a2a1437082cf07ee384a3c6c675092a13c457e833b02061e2437045bb897613541ef875915da406c13f85ba8f0707bc61c43c7878e07940a8877a878f079468583c70f0607941558c4d02a2277c19b84bb0f1a2ee485a81030d82381c35a80f10f220c445bb478d867a18941608d0f04fe0b6c3c68b768f2310444128b7701d200aa125c30b0ae6191c16780990d661ae413787070dca092a1e3c1e50f060cdc25d82ab0f220f1c85a81030d821e2435a82cf02a2274a1e3c3370f221ecc15583c68f6712ec155833d0c4a0b04687815105b60a9c07f814b0f121b0435a87b1859e274a3c8c33705561e4456c84f117ae040c3c48c328f230cdc25d82ab0f221ecc18987b1058e0dec0a882e305ca0f1c85a81030d821e2435a879d13a61ed61868e07021203a40498273193e07e21e3cbc309760fcc1e347b39536040c3c48ab28f630cdc15581510f62040c3c489d3097642d436086b5066e040c3c4841116d51ec65a789b507161acc80d8ef917851e861fb851c8f230aac19e84f10c4a0b04687827f02a20b6c54a898b0f1b0a9c07880ff1c0d094625d82508f170fcc630478383ca342c33a87830f1619d461c83f5182d0e0607f8103176e0cf431283808f1712e41e38c388f130fdc222478383ca05440f28d0b0f051e161fb83f318391e0e0f286750f0613c419c83591782040c22283f718391e0e19c864906b22b0c4f381c3059e0c24359901b0e0e1de452e8237178203fc19e862505820a9a3c0c3390c9234ca3bdcd0b1af51dd60a889c88edf05444ce46a58a961a92353c0d11ab1198e1e182cf153111461fb8c30835b06b422845458c8e1512134c3050d4d00061348000866b13fc331428b866a0a2a3b6c69921551aae17d86aa8ed707140b8431586860c523b4c2b11c850a2e083828a8ecf118c271436383160d8a022c319008907b626081ec884b08ac21241e58ed207943b386790ed60fd434a8c3a8ed71a5460c476983ca1d9c1fb83f30cf21a5460f476783ca1d8e3a88be707ea2f623a8c3f707e62f6a3a7c0f11c0d1d1e1f98756883b2fb41e4c3f317ed07960f283c90cf219ec3a386d116860cb4317841d15f91d1e1e4867903ca1d3c1df8b408793079458184950e8e2c3433a83c9161d1d1e1df8b0a879318bc5778333083907961e486790cf6079434a8c4d0ea231820f2c6790e9e0efc62585f5064231e413b8ad70ade07944fc43c987921d1c25d8d6709aa1d6480d8ef90ead1d7e5d1867517411d5e5fd867517f11d1e1e48d6709760f1c11383270e8d1d4624a84bb078d1d3e11382d914051d1e317844502062e623a0c0a70a7d1cfe0e381c907591cee85a8b968e63036c05381588e5f0b3c1c58a888e5b2c3433a8b0e8e532f8c33a8be487af07241eb47239b5608ce34985fb007107d636f823303e91c3e253837108551a1e8d485c683a307440f945bba16a2bfa073c64f01cd114e8a486870b7506b60d684528e1b07e436b859482e705cc0dd46fd985e) (ReplayFast.packedGroup 6 0x3c13791eb00f6003c13782f505a60c546858c0c862b125405786c10d6a342c901872f13810c3e082833b08890bd6007832104dd0bb6078898085a7342c31c42bd8b8a2f1a137c4d10eda054403d820f097609ba138c9f90cea27da137c105092a09bc37b83f309aa11143ad833b0d6a27e41678ad684df0414268876d092a0c4c37b83f3088a0c9c687837b088a0cec1e3420f877631aa0f3c313105501161878144801f01ec007804502a2079c1378105096a125410781010c061d8c26a875920361d1422184ed17320ddc5ca420f82a2041424a820f07e6354c222420f896a12543a8820e84df05440f391c521fa168425a849504de0e941f9825109aa1d6439b83e506ee2c02137c105092a2c1419b878917b5043e25a8495074a0fcc26a84450eb20b4c39b810e83cf12540f38b9b02060ccc3c48bdc808b003c268804506fe0562107c4d5088a1d6419b901b0d750116107800f09a201140ac424f897612e2022cd0b00f6011425a8495049e0f34080860304de13541fb83f30f0a04145d28775003a2d8a137c7590f72406c3a2826f020a42d42218377134d09be27689aa849f12d424a824f07ee0fcc1378ae315ea0c5471e426f866e1dd47018b62849f12d424a84d50eb2406c12784b5216a3be456d83df1319093e3ac901b096a350c35d4045892a12ec02283cd02021144301824f07ee1352127cba702ce2d92022c495049e0fcc24a8044849f314c4f082f517762de45948647061a1acc08182b304721bfa107c00f00f61344107827f02b1093630f90fd057a155a0f3c61f21fa04042d081e6841f125423e84bb0c3e43f408085a103ce083c26a83f313762d540338b04841f1d643ad901b0d6a066c19b898f07162b720f3cbf304a22c1a0d8c09b0f2a0f02022c4bb041e0e0426a400f801e01ec0a880450e420d640828495045a093408284950cea0cec3c48be2808b003c0a8807b0976079c02291eb092a1a7408281b1049b2e8c1998590836319d43698ba0808b003c8f5807b008a003c0a881e70976125414d8105049a303c2558a4105861d1c26a844503621d643ad8327066e406c3a2879d161e0a5409f81950bc2180c87a81bd087e097c14b85108363041426a84450eb20cdc80d8b0f03620e32126c105092a16aa0f3d1eb06b102ee16185cd0b9e159c2c1818f0c7a17ac05a8b1c801f01140078ee2816f063c31e400f9a1601ec29784bb04e2003c034837b04fe0c9c24a81050aee11143c486c107e61ad43d88ac4801f1254082800f078e0fcc05b86c10d6a1ecc4f440b789da2f0a007c4951a1e0cf417c82dd001e0fcc56289e9020a1ecc35986b920361b940cd82d116fe318404bc0990ae609bc0f380f1049e1492007c105092a135422287590eb60b44169833720361cdc35a87330f3a09341c687b3016627ec4d2898b0fca27a41128573052a0e9405b80bb0b420ed438582ed07ca025c2048379001d09c66368acd13de15cc138452f8cea12ec29785548da718240b34555959627b416786b3203617145e4827f170a1e84612435988e630020a4c107003901162aa807b092a01140a4835902a2303c08285ab867616463a3844486b305446004149808a01ec268835902b212ec297849513f6318408283f3029114be24a852f0eb21e1426a457f8d8e1eac507452fa03602ba1acc4bb092a30044f68c6d09e22f2485a86c10d6a0e2c5c28069166a0d64629404580f619d4022852f02a21d5c082849507e6111419b8333161e0f745d1452f82a2300a022c67509760114297401d85660072022c675092a15fc2c887bb0eae04141f9844507be0ccc5af8045174516462788069092a04141e383f30dc227a21e3c4d5088a0f1c19989b48aff19d424a857f161e1d5c082833707e611122bfc495062613c42bf84d507e627a459786e1020a15dc19b837b058e1b0417182e50d6a1e743da457f89e21d6480d8577a16a36240cd452f892a300c2788bcb0666040c3c48c26829311141ef833b066605245eb4055856a015215dc2bb236913a62d6803884ab16c412a90fd0db112461f98c5088fb0b04282861f21fa152c2744451892a1d643dc901b0b8a26b21c0c7590eb6406c35a838088670fcc4f2416d8632193c2fb816d0b2215fc23e43d98c9e0d1c11e81c50632026c8d380c102660584872841e879b0c4c24843c9971e10444fb43819df20bd218acae301e2264a17ac9e107162de2138c3cd18a9093657684111339090e15e908e841f2b941ef8994821f0f9421b870a81ef31e42ac85830aee063a022c20f05ea0112000c625068604c418d82bd062a08ec349876f0866184401c810f049a23cc07b802504e2072c00041e583960b7425581450f7e030c0b1407b80f607948f182430cf219ec62683bf1895090e0f291e300f6090c5f683bf0d45090e121807b05560e04625424382a20794325807b04860f2460c83f518750f260f2807b07020544325806916ee14744ef438182a2090e0f2807b00d219d468589dd07022dd41218a5c83c316842d581e085370a6c554867b15b10a6e33c8675154d078633482ef19f505d60ba81be836302cc608418b8f7619ec4fd413f832a477c15280ff03c20a6a03dc1e523c601ec24a81b1027e12ec1e4867908a2135209fc1b10f7a01ec0f284950976062c33c867b027e12543c6418b8976)) (q (ReplayFast.packedGroup 6 0x80608181ff028e0814100903c8a2310042c685ce85471004055858d0a720a8a0fdcd252085007e196801e81cb06541a182c30c3e07ec8ef8cbb0182030c072856300490e9e0b283a689a70cdc8d143d388020b0c2e782090c790e9e1e9909106e20e9a25fc2db1f3112c66ae8eac818b002c06243d785ca0f5a24ac547007112461998e0281fb002407e44799a4600e2237c4ad0b1219742f586ed05b2163c23c80eb105200e2228d14514b9008e685802286070c0c37c91cf0cfd018e2d880630202153c305443f895a1624200858f0c0a1972219c22b14290d562638354883b289411c8a308813102c07343f788ce10f21f9c4c7191907ae26081ea85070d1c2c783f305060b6c1fb82350a2a00e21fbc5eb213d0fce27f85b50ca50fa6389846f1ac10f368b382ac84bb130c12e43c985d608fc298406388f204048ee847500c5043e0878ef887670d1c1d9847523aa19bc2d9865e842b169405e821486db12f41d283f106d90f1e0e1824a87830b5c77c43bb86860654161818f194d0ed6250842c870315fc27643798b0e173a17ac2f5070d0d6623185f0862b08e42b8414186560ac411c814104810bf624e8d9085eb15248c88223018641da062c00901890bb6183858a85a3187400c421b800603ec187826081f7093c8f58003061e0c54176821b00f60b4425a82f520361c4c361868d020a0bf4127801d01f6119c24b8d67087e14fc15a8603014e040455d82410da103ee001830f062a0bb410d807b05a212d417a901b0eb21c4c17e824f003a13541f784ab01f618b42dc87630cf60ad41ac431580060c3c10d82fd066601ec16884b505ea406c38986c30e061b04127801d0a1638f411c82b30c0603a4080831506d312ac3164315862a2fbc1accb2504822aea18ac6470cf60c1c33f8b0303862a7a17ec2fd172d086e03d8003061e0b4425a801d21fa187c2d085b10b5a16a410d8469092e134c3c186d08437086c80d8759096a13541e882c30a6a1d8a187c151049d09861308bec85fb19ec5db424f849e3b8a17acdc70e750bb65ba867b16a50b4661f867b17d1093e685801d06820dec03d8003003a093c6bd82d1020e0bb4199844513aa0fd44e342ed85a60ccc2228b6d07ea2d82169c2b305790b4603d8003003a093c25a8d7b05a22d144d483df00ce2ed41f785b915e50b4603d8003003a093c6bd847d13b62dcc30f838b0d66406c033838d01662c8c0fd8a52857b0bb41c5424f868230fc4eb84bb187a0dec1278b6f21fa0e1407885b101fe381c19b8b1e849f30fc5d889d7049e2dba0d8c4f50361086e6e38d77033506c62d68360819716c40d8401d80060074625801d0006032c33c8bec8197342c001801d0de5011e074821a803b00748f58003008e313433d8bf102a20072023c01d23d619e400e800302a21a8a00ec01d000601ec33c867b1882277c626804724062dda023c2b701e2096a00ec00301960074901801d008e12ec00186a3062201a413f82bd189a15dc36086b50f22277a15ec30f015e19d41f786c7176e1eac50782538b42173200ec047000600741298d0b1371094e0018047003a12ec1298bf116ee344c0788e3d1771094e19d8e031a162d4a00ec6a3003a277c33a89dc803b04141298c4d16ee10440788067003a1acc2928b271772406c157838d20de295c14ec0b305ba05c2129c33b0cea380c5ba40cb89321dec4dc404780f6000c6208be90cea342c61f4003808e47ac007800300f6011c33d8253092a032c0f64253a3d631a2065c3f318b9000e065800304a509ee15b82fb069d094e06591eb04a509be15b824084a7003c12983f707e619e460f425380f6032c0078679092a07b44f792030a3a2e1a06ac2b50481032e03d800f0cf6032c3c280d4821f407412040d5892a03540f6810e84830bf419585b6821f1254565832d021e16c487e8bc9184a040c3c4410f966a314c11582fd065a3be41b4901b0b421c4c87e834f056a2f2206ac0d5092a07b206ac4950976095459a84d50eb2406c77c8c528197003c03d86790cf631b433d8679092a1e2c0f640478196003a00bc2b704f5003e007826f002e011c0a891c704ee149c191813100f603542cc85690aca2ffc20e81050976193c24a84d5088a1d643318327066e406c84b82f716160e3414e903481ab003c00b804702a201ec5ff8495083a0414222833706662c2c1208b9e808f003c137801702a201ec04b8105096a125460580470b362a942b980d50cc6107426a40d58c3e43f45fb82d301a9011e007826f002e054403d8097020a12540238b9f066610742224047896a125487e841d17ee168426a810f04a21d6458583e90166011a00bc4d1002e342c0ac4017801e09bc00b8ee2812f12fc6004017857a166c03d82530682005c1bd809684c743f40cc86a504c5025e1f98105092a10cc17a8c5d15822df418486b91c061b94168809685a716840874017892a12d426a83410cc6187c87e85a106f6125425a84d50eb61ad408283c905a627944c3810f002d0b4e24a84d50eb61ad41ef82cf15210af603d825309e20dfc24a8105057a12d41f982d30d821ad417ac3f3092a10cc1c58b7c85a742d45df42bd888a0cdc1998afb078601a43db425386820af4129849105a5094e63489eb04a62b22169c4bb092a384a15ec4f106f60af48a284b084df) (q (ReplayFast.packedGroup 6 0x2cfc6058b8f01f60adc17d80e9003e08c42bf41ed80c60544268876d020a19ec23240fb9816140c5c7406380c6006c0a885090c0a04140cd86c30d1a035425b40e381c6303c58687811741038e3238675161e34cc5d140d5896a0fd41bb83f70889018e07d84010152144c06a867b01f6006c07684010152018c15080e904b60ad415b8b4c81ab03ec20080a90a26006c07680fb080202a40a884b500c60a8407480d5173238f45aa40d581da12d406a83f501c608cc05e8469092e0fec5d040e380b638f457740d5896a2e5471e8b5080c70b6c16c82dd009e15e4177909f074d013e30d88288037006c06a828300c6471c13b852706460d1c32781310e4214341d985eb06c60ec469f8df521fa038c14680c9009d018e191806281ab12d4238867b07d631740828dc70d861a3406a8c2f03da0ddc1fb4471803605441f5810508cb2fdc25a852f08e2125c5f0844509aa0ddc199875908ca124a238c4b5086a2f8c1bb847108d2119c21e874b0e9a1a3c36483e50e4a35e2238c4b5088a135419987591742119639b874521fa10f42d0847107c90fae00d828b89fa03ea00dc3eb003600740a8828b011a119433a826516bd11961328b5c8517162c5ad401b87d600740a884d1049247ac34c801b020a19d41458ba308ca009a145c497066617dc222401b84920fac00e815109a21a6460780af0d861c0c1458ba108ca006a1f5c01d01520544132858f056e0fac2b684b68b1f19ec33c858f1c3d0fae00e80a902a20adc1f5856d896a0a34074856c87d70adc33d8679003a12d434c81051b8e100436286c30d1e1ac4096807f01b6173461980b30b420fd41f54513a1fa24fc30f81b10b521b3c1778f0102c911962328195058606e42b1825f0a25197e1fa8b168c7319cc5878331174513e61a191d883df13140f743599bfe0d621ddc4f907751816196860486af02941ab43f389760fca0f5c4bb03d506c627f81b0866b13d419a463180b62b9a076c24901d9003e124800e80070ebc00141ff866207fa309c45f0de9060611581808217042c305cd4f03be392a085cf9702163f1a302c33b066e2c3a2fbcbe507ea2fea2d1cb6907ea2df22bbc613160d14561b88234879316c42e543a98a3e171a0b6c34702d908863278347047a0c6405583a91bd608821d4c319038a02ac051835703f21b5c1e4802484cb145410d82650751155e0a883a9849203b40348ee28183117c84740a3839603041d480a301210f2606183c88a131ca433d86791865139e0c985cc8317062c33c87ba896f1d5c33d867918c112a61cc8ff082eb021c0ba43cf85ea3faa1abc1c50632439218ec4f909ea18c2076c0ed04fe003c076805b063a145410d840106fe10d416385cd0bfa44bc31e431d86fe14540a88271063a1bda184c30917a50c7624c82330df90c2633a8bd4824b049474442678e820562076c0ed1dc6099410d40ed89a20f3a007c00f04ce03b41bd85a301f503b613380ed001e0c4402d831d06ae122425d833704fe0dfc1be83090cea2f2c163837b02060e3e171855486130c445658bc906121714163837b0d820b8c35a8a4702790df625489ec86af0544007431d9bf203ea133c00f01da14541888c690cea0df463540ed81da003a119c4bb1df20fd41c740ed858e17f422f864481ab0fd4617400f81aa000c2bb80d501da003c119867b187d08ce18e86791881003e0078be881db01ec06ac57700b612ec0768267046619ec33c8c6d18a63be480d87130eb2035424483571849035613384e7049a2b2c06a8bc88467099c19b8c01092e11cc5f9824d1736040c22283f517b903b62bb805b10ca03b433c867b0eaa08cc2888c61031612dc56c423388be08ca076c8650eaa1a5c28487570a221eec77c8d9f0d821ad40764285850a085a284c6930a1205942ab45a385ca0b648bd42338c3a14240a185a9046618ea2bbc57717fe19ec28a8c688aef15dc03d458384a231722bbc58b0c9e1874266822702860b9c2bb452f97ee0fd45f04489892e122202dc05b0a5e160c57584970cea2ba457682ab15ca2b8c082847d15b60ccc22283f515bd160e2c1805b0a5e37e457445838a5e0d2402d800f15c114be02d8add0cf219ec5748aed15d6136e23780fa80b7136c16383110976016c33a837f0a5e2cdc082815106f6267417183270aab291c703452f86fe19d418784bb04fe05441bd8aff133a0c9c0818e0701d214ba02dc4db0aaa0c3c28a837f1686016c59a827f08022bf4129838080b72d0c188805b14ba1b0435a815106f6266c172849922f62a1418480ed81da14ba02dc0ff0206016c57e45558a2a0dfc2dd44db89b6007413385830e59136e2aa84d10bee19ec0ac831d0bee093457e82b5020612ec07d831b0b46136a2fbc24d15de0ccc081831d161a125c2228b0507ea2c022aacb0b0a2a15522f8c30901d916de0018b728b6b2e4433a8b8e8ac706e42b18d1e8b5728ac33a8a288b3316945fb458b8d3212b42c545918312085a2c7c08d1725162e90086988b0719e433d8b428aff08ac56a45779402117c03c86d522d1155e20085ce896f12dc24c86790cf613441a4821b0d3217f42ab82410e321c4426a83f51865155e1a482b517ae0f4c01345558cf62cfa29cc619155514d633c867b172514c633d8b8e8a5f17f450245158bee480413b84ad049d) (ReplayFast.packedGroup 6 0x16e38780c7230d007600d800300f609940078df90b56000c00d807b1bf2054400782330dba14741fa8a610cea297a00dc00f0006006c02d820f062e09945c1801d02a212b44f586610822178435b86fb04d22f1c63e8a6480b7003c001805b1bf2007202dc003001e006c00e815108020df424482650a2203542088305012e1acc35e901b0f4a12ec85a808d0582016c2e7856306b6065459a405b8036003c02d40d5970e19d45c24097801e006c001801d02a20df420084110d66406c25d90b5066e052c07f808d067a0b0468782db04120a9a046cbcb0cea2f2202dca690cea299a007c00f00060544155801b13d609945c184110d66406c02d8b33097642d45e380e514c9016e00d80030556003c0a889eb08221acc80d8ef918a1003e001800f02a20d04155801b08de100427e837b097611f42888187144625bc53384b9145d003e187800389a205648f58003003613443b6805b23c602340078148811b000c268801b00b612ec3b6822705b218bc094861d099a025c26880030eda006c02d91e3011a19ec59f81430b42160c130408d8006134400d805b09761db411382d90c5e04a430e84cd011a025e85a86c10d6a156c22f80790822417c15080d4811b000c268876d0036016c8f18b0b02861684130825117ed016e04b867b18d1000e001808d00b610fc00e405b8006006c02d807b0802173c14980e308be18ea071c01b011a000c02d807b0802173c2c280c78b9a17b40c9408d8006031c03d840101c619e433d808d01da2d0a046c0030036003c063821b011a038c063807b0a22100400180ed06560a6c07d818a811b038c19580030036003c063807b0a2202342c7829b045609ec389901b049d038e268815901c6006c00780c700f61444200800304ee0b0c2e785cd0ac6152c375427789a2000c063807b011a009a071c0c70006038c1df872c81c7006c00780c70006038c10dc3bf0435038e07180030c72031c03d8511080203b43af829b03161aac11c81c308221acc38386490c8e303a071c0030c72006c00780c700f61444046821b0ebe0a6c2e280e30d81093e77c84b681f7126421240c78036031c200800300b603b62c485ce818f000c00e405b88e6116a001c28b09b6006c00780030d2a016a001c6950036000c063867b056e2cd461f85111596043c62940c7800630045f485111542031c4de84110d66406c2bb40c78802191c58380a9066e15dc3608ce50472144c5cd405b96ae19ec5c2401b80b603ec19f837b01da031c00d82319a1616d200dc01b018e016c07d80ed1a1609c420883830d660c2480d8d0f00620a741c640ed80b603b41a380c7003608c41bd89a316fa04141278b4b04eb0b0487e861f045218f2127c499066611141fa8b68846303b402d80c704ca052414185b6829314c45ad40ed8036031c02d80ed04620524124843504ea43f449f861f1a1e0e1423f847505b600442cf824f04522a3428a843084eb092425a838317a62efc07883df020a14941fa90208463016c00d814901da016c06384d1070604a4072848a82930a0c12740ed80b6031c00d89e5049e0a0c4fb8497020a03b41e180e512e503b6199844507ea273a02dc0fb1a16016c07680c70b6a031c00d805b04e2126403385ba80b7052407d80c7003613c416090fd127e187c23a84810462344c02d80ed096a268c0fd8499049e041419b814b088a1b041f78a910d6a09d41ea42318036031c07d81490462126425a83df00ce197c5964231a1fa16842788999130e27940e183371df202f436285050dd216420a4c0ed018e05245a5814900b60cc407680c70036268c24c81070b4611120a4c0fb018e006c1188afb1a160522118c0fb1a1610d408b80fb018e006c25a827719560a3411883c2851b0e0c11c833105f227dc15981070c8e08046a2427792e61264033423197a6073e19b81050e9d052659f8149133104f616d8dce825313443b6849317a503564e0867b13ed031e07d855701f6006c0638df9049d031e00d82d7003608c406380fb003610d426881cf099e093c06a849904ee0b2c64485cf0ace173417c82df05c216142b1835f0b5e087425382ef081a02e4047843101b603a403f813d0d6e1ac4082812884ef035406385ab09320e2c359901b015e12d41ef8a6107ea1b7206ac0fb039e035468782c105ba17a400d80c70465035600d80c7020a09dc2e283330d861a342e685a1070227a406a89d2839f03ec00d81cf0582093c14683d30b9e173458e85ed01690a36063801b046612642d58e0300ce286a104c2090b9d073e06380fb0036061c0e782330b5612440338a0c84ef26d433a89b2830f0b2c2e785cd0ac6152c0c340c7818e006c16b40c780360a3407d847d066a006c0638277093203ec23e832306c628340338a1c86c712642488a2107ea287a191c499096a0f7c26a805b0eb2406c6a1427780360a3413b82d78a22093a146c4fd049d09de07d847d066a006c13b80c7859620ec12784010b9e17342b180c70efa047406d427781f611f400d896712da258c4b4897512ca3be418581c304720cc432382d6830f20ec2b18cdd030e0024830423392ee19d44ba42318802093a10dc5350d390436276810d05f607a4158823903fd07b60b285ca81f73b8c00dd1eb0035018e2d685cc8037006c25a806301da086c0a881ed020a))))) (q (q (q (ReplayFast.packedGroup 6 0x381a065c34302a20ae41a9815705b60c5c15282a7032a08740654451879e12b42448451059d103e23880f7096209dc838833b0e9d032e07f83fb077e10fc02886b3203629741e180cb0761045620782450229135e1a191a4879b0d0c1e644a98aca147c2e0404d8bf201cc0268e0a876f3b547f983b71fb1124615a82b70a6910f621e830506720a6a21ec32f065609ea1d5c6490c8e0a0a063c0c708c905560aa857e87472f744db84c1020a381a1cfc3971d610e661d184a8806300c460641379f463eb421d8f36810700448894077873204dc03b8082873304dc1cc839f07223aaa1cccea507323f6a178c32d066e0c120e3c0bd22be134a050c2f10bb902460e380a101220eac38642e185c2038c0ab8bec81c7038c23182e081c7135c6258c3705c210f461e840b0942038c248443d982a130c17081051b8e0ddc36186770d1a312421e84a5080e038a26bc2e10a2e30f41708203176a041c08b8c1508ba135c61b44918cee312222ec387224a152400c442d804616120cfc2c3033d10a6100800e85cf0b248dc42d18592190a00bc2e71592116c26082d101ee10a4552832d020a371c00b86c101aa1d4c56a8647093e381c25085fd01d210b4203847f0e1213841ff8ab9074a2b02214c45b05a2005c06a82c705ce17f432242e788c6116a168c15308b5005e23180f701e2092400b8ac905a22b5c19d84c705ce381c2718ad485cf03fc081845d0c4a2a62168c40b0992128430e82d1044e156c1c4854905ce10a42b582ee802f03dc07884c1002e2b5c1018e3d1531005e08284c101ee03c419d80af1c0e1b0c56a86b11a16005c55243f78676380a1f4c403154903de07b8986801f040c00783e90ed103de07b846307ed03de248897d07ee128421c8983020a371c20186c322221c0c4c585ab0ea6156407b89790c061c6c4bd45ab8cee2622248c15707ed04960928f4888cf261c7fb89da885708e40788ca2883f0ac405e863085ef02f42b641ed880207b20bcc5290b9d029618c82f7083e05e4052841d85b61fba1b6d191037908ce1878ef9071508c6087838c82ab0fd433b83ea81cf0c1477c836281ab1244231849104622d6c11989a3094203545c1857d08160ffc06b8b7316fa13141b68b910c5e2d2c85a86c10d6a0b3c0108a9101d237ac215842d01ce14b439f815503e90db624880d5170615f41ff840b092212841188b5b0cee038c5c740d58922128411989a304622d6c19684c1020a066c36086c30d6a1a3406a8b91083a2a441678b7307fe13845be847f16d219dc1bb8b8f087a17d423385f1230d03561188b5b065a12440cd86c50d1e132c27083ff16d22dcc5be836d01aa16848eb8ae8883b0c8433b8b8e8007000c20e4433800610ca2d1c0030d35167e0018ce68b33000c3b94591800620b22c7c0031789162e0018a808b13000c59d4585800631ba2c1c003188915fe00189f28af3000c61a4577800619f22b6c00315f1155e00189ae8a6b000c5a4453180062eca297c003175114760018b9c8a2b000c5e7451380062f42286c003158d14260018c4e8a07000c61044db80062ff226ac00318c513460018c64899b000c63344bd8006301a25dc00317d512de0018bde896b000c60244b180062a3a256c00316e112660018b80892f000c5ac449180062e22245c003171512260018b8c88e7000c54b447180062b42237c003157d11a60018ab688cb000c551445b80062b3a222c00314c510fe0018a24884b000c50a44118006281a206c00314610fee0018a6c87ef000c4c243f5800626fa1f5c00313e90f7e00189cc87ab000c4ec43cf800626821e1c00314dd0efe00189708767000c52843b1800629aa1d3c00314910e360018c588717000c62b43838006278a1bec00317790d8e0018bf486bf000c52d435b80062c8219ac003132d0c8e0018b30861f000c59c430980062caa182c00316110b860018c4285bf000c4f842d780062f32158c00316f50a760018c2a8537000c604428d800631c2145c003188d0a0e0018c7284f7000c59e427780062b4a138c003185109960018c2c84c3000c609425180062d9a127c0031629090e0018aae8467000c0a98b888463000c0ab8b8884370b24202420f841e065416181bc841f03343b5418b8b0e32da0c3cc2f1c462f820a4c1c5191e40da02cc0590006118c60340599816000c603818717de0164607833b029230045fc84bd17c60ddc0a989c303360414361868d087a110c23386030c12380c5d0824316b9061e0018c07080605246008be317f20ddc1f880d5079e2c320bec4a30c1d05260018c07094210e46054129825204fe1a38f1e825319048eb40fb85b23d82076c003004629b2046c0031716023418a8bce81c717d47ce8c7881ab130477c83a506ee0fc405e906c818f000c43a40b7896202dc7fc839f1fc502de1d18d96812f000c51d408d80061dda03dc00318b500c62cc8b0a803b1c9c826401b858602da007c2b105f605f2001c003003a099400782310006342c001803102a20b2c00e801b001e09c425d84110d66406c2e283090c4a0cf463e813f05b616ec15383370eb900c600e803104ca289a018c00300620c5c6878151003a25cc24c80f11b761acc80d85c5146500c600e800f0061007600d800300f610041328511003a0b2c2e785670ac617342c2854b0c25) (ReplayFast.packedGroup 6 0x11ac13485e11d72198433885c317c100de0898037160215445f04037801e1d4c0c6820302760ca420180d1162e0d1c1ae91e3027e0b742a08603043e062402a87050d8e00dc0cd8b64801f051c4e883df0176274c2658113136e003c4e791ab01ee47741158990801f0f7c05d89d3040604ec0a389d1022626dc3a9899f001e07a44c891e3139502ee0a4813b139e051c4e883df0ea646ac20180bb12d505260a389d107be1d4c4cf8149136e0adc2528315139610e44e7414982ae0f7a0a3c3df028e055c4db414782920f7c0a382030275051e0a381498cee274a0a3c9cf0caa40a432383df0aa2264426581470be6272a0a3c103056a371c00f810d03fe08ac4cf825b046e25fc4b580e906320b9a09dcbab0a5e100c0a38b95094204ec2319111175d051e0ab852e82870e940f7413b8a5e19dc5d58359175904e633b829c82673be41be4127a34203ea052c4f1011901d603a908081230f64110816d068e0d5c327823d048e41642d98595038a087c18c8091014a065c4b9812706ae193c1a3823d048e071410f816d04420c641ec8091014a065c52f812706ae193c1a3823d048e07140b6822106320f6404880a509ae41640a48093177e0424359901b23c613b46284127824e055c1ab864f068e08f412381c502da088418c83d90122029426b90590292024c262813302121acc80d90b5092504ce1ab864f068e08f412381c5043e05b4110831907b20244052819714aa05b4093815700b213141a381c506ae193c11e824704420c641ec8091014a135c82c814901260bf4359901b216a2f4a093c3d9008d029609980a481db0c0418584648093071406880d7009203ec10f40ab86f2139a01bc2ff056a0ca4078823905121c0438186b50df21c5c09d8191085600dc1a7408d808e023401185150156008c24581510afe0e3407884c51c7902ae01183fb0622008c28a8333058a03741a9815105060b942bf84c70ef21b0436386b50f56008c0558471080a034c81840ab80460b3c2c184010bfa20fc2e6408d808e008c02c8515056a040c046812701da0b2409c8589020e02aa09cc0230c964774080838d09a2045c226829d06ee3d1a093c02300b2145414182b5004e0b240ac886509a215c411b869e823718f42248644820f037c0ac408d804601642458515008e0234332811b020e15da08dc2b5004603a4078857f09561a5431684d108e207a468c822b0c0604042c441078f5a16fc3d790e30046122c17d823902060ad419481070d5e1b043808715024e051c28582890a861dc458941078046122c17d8239056a1be40c882570a46041c34a84d0820f0ad468c86070bcd0236011805909160bec28a8239056a0ca414183ab0ef20234360901b09a21be433f87131626041c01180e901e2055425588390c5a178416a8470820f131c71e40ab846211c2023c42d008e0b5c0818333020e02ac1c584c50e9e07b2083c42d0c8e02ac1248023020e0c3c25a82fb008e0b5c19482b30472040c1538347071613140b3814b0e9e180c8f186c10d860b7c6fa866f09aa045c33f870308fe11d40f481c105120624114821f01ea18b4218845b21da097c0e981d71e65041e25a80ab05f6011c16b8329056608e400782010c8e10b2055c0d501560ec402382d70666054416f8107062210b4162835305c60d0414684c70aa9041e023810305ad02ae06a811b004610b425a814309aa1db402382d7020e0ad40e7823705c608fc09c80ab08b6078c2fd811714f63d3c301865703f63d320f1c04705ae0ad411a830f021e0e2a055c04705ae12d415a814309aa008c3b681cf046e0b8c09c82eb05b6041c0f180aa8273011c16b85d30cd902ae1758023076204e422c80ab2061078e21686d70d7e029c074852505bd073e34f8158833317f41b74143896a011c16b82b500460a9c0cc91e30762089c0a1830f05c60b94120845b02f605bc8189015015611620ccc04705ae1c4c80d82752169046e06a82c9076103963ce86e30616196c37881e2808f011c216802301aa0394119876c81cb011c21680d50c5e135426080e5022a054418781cf05bd03963178047096a187c87e811b03320e2c02380d5043a09c415b83b101ca0c3c087845b014e0c7c3168453052e348a0ccc4b5065a135421680d505be127c7014047843a08ec0118047096a1db487e893f0c9e0d140cc861f071616842a584850d9a1a0422d836b061e18a411a4047869610b4146815105be0ae436086b5008e209215cc0af14ba1b6c26a4271885a0354138823382a2045416f80510d66406c119427181aa008c10e84b5056e1db4317838b0c3e1354154810523223d1c1bb8270854f008c3b64275898a0e2a10ec2c3076107b60a882de834735bc1cc839f1d5104560ab80cb8196180c15c8275054e054430c86230c4a13c408a8489093212c41f9833b020a02bc22886c710c207b208ac0cb02a209d410e8115077e0f0c31281a2854f0ec410ec2bf032a0cfc1a982dd0bc9068e222849f07ed045601183fb032a1d0c282828281c3129401140cb858203840ab80cb088e0ec2070c1570046032c27c81a30342111c1a1815105720384336835305b60be416e82a70e7a03fc06885cb0ade0c5c0f681150bc2087424583cf0912127c3548a5c843b008c10e4317881e114410ec3fb077e0f0c078853d0676)) (q (ReplayFast.packedGroup 6 0x4cc2b642218206155a10ec2d922c1085633b807a8423124428e82b3092d013e336804f0c2a18aa103c2b30819081633b85128407433485040419e223c3c0eb8f12807b00f4020841c840319dc13d41f386421bba016c02d050e1d820efc63d063a1a2a0bfc3fd09d6425c2d1817f03be082c1028f3883bf3b9c1038eee82ff3cd47a282111dd105ee0bf8bfe80f301e483a411f82f240fa084c6c50d8e1b2434787ab03be19a205dc2c700d20dec0a8831305ca45ec05d84f1077204240ab80a5064e079c0fa82030a26155c263817b023e080407481f31c0e0a442d1828f0c7d05ee1bd857b01760b1c171817b0429080e163806906f6054418982e5017613c41dc81090af6055c05282e302f60c9c0f38203042b03640eec6450c8607742e64203a2f6040c0fa83b9023e03a410081f3052218fc14783f31c0e0efa100c0d7016d04260ab80a503ce13c407d8093081a0efc1e1855d021102ee189837b02ae02940a882e3058e079c27880690bfa117c05d82730b4603a41df88250d66406c0f4ca5d03d1047e08f8117051e190a0fdc37500ed07b6186830b01ed078e0f1809683d313346a1827a83c7007c2224099813215cc1de41e181f641620efc3a50a8a10dc1f6415b8f2e056c1da41dd8bae12520adc54702b50616172818501f5049e17282d9024d003e1d0800e83b70e7400740818102003a0ebc397001d074e1ca800e83a30e4c00741cf8722003a0c3c4c5030d052e0a58ff081430bcc05041c7898a071a0d8c3e908c902ee16280ba83470b2427241a18d2a11720cdcddf0c71066628383ba832316bc0f0418d866208020c3c339042905fe2f78c6881fb180459a4015802a03f201fc00d007d05be24b83630a3a0fd426284b88187044406181a1079905b61f8800e82c31a841844155886610420a5cf5b0876401a092c4bd0212039e8a280e682430c7c0fc411f823e04840924149848e088a006c00d002a02220a3c16103a1047e08f8124813f041404f40b7816e003a091d11706d9048609081231d0904ee08b85a31e8504e61cd800e821b0454086411386ee003a086d0fd0a0a1a941c2410782fe041c76081db1dad041e0ec81df1f0904060d1800e81c7158c2e740cb8046009a03bc077001d02466d9800e80ab110c2368440808b08e419682b705f610a201bc31b0089003e01b8091096e01545f2800f0a322f72007c037012201545f284b7040604ec048803701962f8c199800f17c101560488037096e01540aa8be2819700dc04880e280ab024401b833b096e2f84201800f0afa2f72007c43500aa003c24f8037012212dc20183a31c0603a40a48b50817705bc707409182ae0154007809104a2008c14e80510d66406c05d80cb02760aac2768502819702ec048825100aa003c011829d00a21acc80d80cb0c5e093c6a18502817702441288055001e008c14e80510d66406c24f8265017604ec19e82c11a1e0cec16d8e0314ba291428140bb80460a74132809104a2015400780af8aba0142048c055001e0c4413f813b011a040c199837f04ca131c163838f06f501560a8803702a612da01bc037020201540a3862718610156080846309420244888840302a6015458b40ab8af616a42e540918202054c05581010aa2306c00780af015604042a8809107fe02ec04c82e08177040405783ff001e02ac2a880bb093a0b8205dc00f0122374c35c8735020202bc1ff80bb07de02ac1a38551099630bc17083a5077a419c337856f0a8e16cc08c40bb815e0fbc08080ab0aa2024424f83ff05c2306c2b982cf01323fa2057c1010b2e02ae01b8c310202189c0a34091806e02445598101006e051c26484611862100c05581130a02185c67c85d108a90246080855115620d1c08084cb0cde180c2a8809123c6080c5b48c230a6604ea01bc037017604040578627006d02be01b832f0202131c33b8c25015e1b1c52687ab0296168423183810cd204ec30182c30c8500de3328101069200dc0c341018272099408086950a05040609c8265008e05b409d82b5020e093c27e91dd04aa040413084b3048613b430181670d8229ec12886b5046e0e9c16782c90d3e003a083c023053a0c0409c8265008e05b409d82b50c8e0d2400f810d045609441d38107048505b60d8861f21fa16a41d382c307a104e6011813882ab055c071c0bb17c100de3a980bb01aa02ec5f0846323d600dc3b38147001e280c17c82db236217d43a980bb065e0adc61180171c06007c18a849d149608ac09d80e3162e0ffc2478cd48297100c2e641478296051c007414b829630cc05d8c30829709940a5815717c9052e61382651862100c24f8265065a13040828e031c0e2dac07481498942118c08981dc828f054c132411388ee454a05dc0bb004501ae04b82b7087d004608b801100d60b0c04440bb86b2100c0114055840604ec195803720520ad402a822b185e292c5588647040208dc11c80d50592066202ac037017640a4007820302760cac26580550e2a1ad42c9851701b2045c17085ff1a9902ee25183ff2221015615a834e806f003c0c6803723620ffc02a820302760cc43a982b501762a2c2ba8b6081771294101813b0bea3ae433082d90ce23c7c11385c30c06308c00b822b0a1d01560898055153a46ac5f04055840604ec089875316a208e419884a50386) (ReplayFast.packedGroup 6 0x10041f780f501f20c24061835a81f30294033840308020fbc03e81510a620df404e807081870e9406140f58a7a03e407a83a506120544034807109720ac207cc0c301eb0d6c0a8806900e212e425640c38132026a052c03b00ce100c200804907de11a42378277074a130c12e858b00fa0544034847300e212e4258403b88060544038804f00ce100402483ef0076162c184835b013b0e9404c403b88fa1004201804907de0294234846f08e60e9405e81430206168401d90af01390296201815100e2100419b847d00ce196402481ed0c8e0fbc0e180a5018602641e383a50561030e2568cb30a610296201815100e2019c20083ef01ba0ecc04c83a506bd019e201802308020fbc2c1808d00fa162405284bd04fe05442458071093a019c268862f01f502960248403004611c4046807d0b120e3405e84010b060e941f78261030e0a0c31784d10492044c0688f08813b044c286409b82a203ba03ec07d022a2ad203ec0d100fa04540b88403009e032a03ec0d70802072c0e683ad05e60b742558131009e100c0a281e502c603d407c821901b201f410b84cf0836105c11a407d81861a0c225807c809f16c41a384030092008c20080d101b2026c11182dd039a4484277859d0a4e14ac294906920ce19b4048847f08ea10c43bf91c50c6e168c41581bf0b323d1c11481d31d0d012606b80d1014a048402485b103c10126024840101ae02940fb804f0806048404e812b02b218bc18f8741095601ac0a280e9024e096c222412786c612ec09383048257375c0d3412787de1c940a1412188060274052812701ae0484024412788ae0562090c5c70a9617040e4812102b1029606880d7013a012402784030046170c2c3857b004e46ec1b0878f034a00241338126813b02ec024804f0802100c06b80d101b2054404e90470b86439a04ec0a509e244848d491d3034a1a1c04e80090ade1094110859102e503ee1418583071a0d542c440ad895a0ac420f83a5066e13140a681ef0d8a1694347848907ce18bc089849880931004201804f07660d7c1d28049084a0fbc05684010806013c1d9835f074a012421283ef01a213140f780bd1df2168436285c702fe1a3c2c3857b07960f9c0898444815b09741e140a1838a177c10f404f8802013c2e180d703ee1b7c07d818b015a0c7c0fc82eb039202842d683d7095600e47c5862d046a108484f40a181ae013c2e180ad063e07e40e4845701421004395818b01b2100c01183ef19b209a40d581bd05860eac0468251040a011410040ad956a028602785c301ae03ec23d404f81b2079c09a840108060fbc10d80a10d2a43f412a804f011a0bc42e382e305ca161c2bd80eb151a06dc10885a30aa606bc056853106fa163c1d282f7025506be25682b10932107c1d2812b822600ea056c189004608c411c82890e021be4056812f01de196416940ad82d206bc58882588143086c0f381350806008c20081f10b8e161c2bd8265015a0244107808d040a093c118823908be12ac2d184cf0c5a03a4209812b01421abc09786f91a0109960f38ab4841f0b0c00d85ed08f102b605380ad03160dca0f8c1e7080610041f782af080a008c108825f041e09a20f3c13505961004201831303ce02ec642815109e2029406c82e5064e0cfc07781bf03ea05a404881730c6209ec29b856c82e703bc29e8173104a381c359810320360df428982f707b505ce07780f108be0ac4244853503e2126209ad12101b206f406c912108060abc16582c30b8e05cc2bd82650d2a03ac329813502fe19ac0ac8305064611d412d80e90c590996890804908060234200837507de09a4132820484d30c1414d836306aa12ea132c677051601ec13d80bd02060e9401d413584f204d4227426188e208ac2c4425f84be19dc15b848a84bf0adc24442518916093e2448677092d09261c38f8b0751091e7a0834d1e91090e2dc85cd0ace3374274423f815608f627485cc846b036404842339f6a13ec7dd423185f60c1c25e42299d2e3f3c09c8fd0840b081428e402d8a8600b200ec2870039089e0818b9a803b18342a1801d0f250886048902b0419085e8928f8b1d6e40ea106d0011fe604e4759400f9d663f94007900083f70b8462e85731581063627b8371075905560aa809681ef044c1f3405582260152077c15900e303bc19a807100d20f3a038c383098a085c2ab8239049203bc19a8333067e008c2bf807103da191c02382b3020642d436086c30cfe1c0c0e082890312087c1df82cb01a2038a077c2170aae03bc1e7823900e203dc19880230afe191c67286c1044d03be1bd807101ee070c10b85570662008c2bf81ed0c8e0d041f587790d821b1433f86e9070602f42d2828510bd01c603880bb008d01c610b8221004615fc3238557079e08e418382b301de0cd4198807107d606343bc83bf0d821b0c165867f0e060a240c4820d0bc63c1a077c0ef07d601c603883be81df085c2ab833304420f3c15982390626131c3bc81670d8a1b0c34787030512062407780470cce02cc2888c8900920e0c06483d5019a1e1c1d28a7f03f60fb210bc217008d089e77c8382842f0cf41bd84f10582045419a8383077e0cdc05e8ef90d8a1ba410b85cf0b8e0fbc20085a102860f5210bc0f70386158c0c482170abe16941f54099893a0b3c7ea80988267))) (q (q (ReplayFast.packedGroup 6 0xb0c2af401b800e0d24012802b0ace018c01d803902f201c40db801b04221a542d185cd0b723e2c03b807f025a1ab4358901b0e2e01ec099824102c100ee0158071000e0d24012856700c60bbc01d86950b9a16e432786150c762a341228f8b05b60b8c175910b08ea1204024851103ea01dc0428087036a051a024c349004636140ac80a923d20a8201dc2430c2a18f200dc2c90091001e038802b0036001c164803b006e012612186151b3500ee00382c900360234038802b02a20374188806906f603bc66e856705c617f431e8273030603a441286b50d82168c0f4400780360234038856f00760b2c0a880ef061a127c02780070c7a178432d879b0f46406c348805100bd001e027802b0ace17340388547000e1d2401c852708be012202fc4890ef214d2003c6170bb6175c00385a30c06013c046815101de00ac2e685a108f60c9c1f9874f00be14d41c08498800f0b2c2d18651009e0544077802b0b9a0234038856f000e008c2b18d85023a129c267808f0172121c06d80e900fe20d4412404f859601c40158cab04860b6c30a8a8c8077006c04686470056125c01b851d0422030c18386950b7208e42e68117060a0d8c05e84d303fe3ba479f813b00ea075c79e401b8076006c29c8159058601c4015811509e2158c2e68567033a02d431e861f0b81006e29c823b0586006c04d86cb009d026e01d831102b1006e0158177009e09ac2b3801a809f08ec01d80ef00e215bc00380231a1e0164027809b01ce209204dc0e90bfa0aea027c3430c22067a01dc2c300e215bc003803b04760c6c0278343033206543088419033d013e011803b0586037c126831b00e200ac2e686eb095206741e982a113fe06e201dc2c300e2157c25585390056159c02784f5033a00ec00d8b1d084218b2027c6eb036e026a022c045009d02760eb8fc480f70294237404f806e01ec027827b008e00ac1e18195058606642e781b90b9a14ac0c9404f80520c0477c80470d821e741e1804f04ee00ac01b80290b9e0de4288856f0af60a2c2b0801a809f3be436286e9008e00ac05e832d0456094c87c40458cee00a201bc047005617342d080250536147401b838109b500de023802b0046032c2e685a1004a02b414d84c30a3a167c01483ab02b21de436086c70df21eac334860308be0b4431d8211092e178411882ed006e09640e080f6806f011c01585cd05361e040724025808e00ac2e78159008e00ac014804f015a167c0118045040a0d3433b809d018e14f408186c10d9208ac1e1827b0ace1734012828b0b3a151408f8527080e00dc127871d034603a403f8862806f008c1d58239060603a413e40258056008c2e685af0a7a00a4102859f07560594012848900be08e4301830301d22a3416d82a0804b028c25780a909e600dc16480f3010a0092022c0c10052008c1d582050cee09ec02283c301be093a060c0a700520c0402787c102d2027436086f9040a0d3433b853f091208e412b80e906d102963508472809f02b402780a4815b02b41b140a581c6011c2e780a50186030479d81170236149c22f803a8183029414d84c3008e17342d08029040a038c2cf82110ef20e0436384db0f5619a430180c0814b00a410282b50149038e15780cb0b3e00a401183ab0592011c102824f046208e42e685a1014a0a6c0b780c309861ea426d80e30cd2180c07a814f0d821b1437c82ed0dd2070422f863b03221784182825921f203de0b4812f018d03d602385cd0b4208e414d87a909b6130c05e80e5860a117c0c840e386a20a6a061c1030a3902b610a8028814b00a4180859f069e1c4c80d809d8052081433b86a100f500a604e802901de08b4046409d811a008c1c6828300b202742c485a506d6011c23885110b0605b407d409d805203bc01183fb05860654023802b07ba038a04dc1950ac500960de8175004901f61b1816d097501c601585ce80cf46742e7405f8912059c2894025832e0092027c02b008d012616586448077159c0ee402b880600ec01581588077100c0338049005603b43238023080200ec33b804f0656017c063828b00f6070c115810f0ae6126c77c83c1055e097c36082370636039202fc03b009e100c34a828100be3be46a1850880bf100c20080490d8a406c347871300e2017c237826f0561017e1d2805e80e311a413784ac80bf02f4262869500ce191c201804907de07bc1f385a1022643f428684990282163a027c03b0802019c323840300920fbc038804f0d2a12ac140858b065a0c241ad81eb064618c424d8573074a371c15b86c11a6e1ccc3ce870901d246bc14a840706ca017a038c067007619dc2008403009200ac076864700460fbc19680c70a7a0a2c03d827b093615cc1d2807d040a0ad485a86c120361ccc38983bd16260754140867f0472093a01dc4010056019c323840300920fbc1b184650976126c2b983a5098a00ec182804f00fa081485a81030d821b0c399879d0e121ac48d78295080e0d942f084ab050210c4108902280770d8c26284bb074a07f405e8ef904d21b1434a868f01ee136a015c4030136100401580a50186070c0fe806708060fbc19b803b04fe02b4125805106ce15e201dc37d013a14c2015c0c3014a00ec033840308020cc429e810302a201c425c8e0708a203a4188802a8187029401d80670806) (ReplayFast.packedGroup 6 0x2c001806b00de003c004801300ea022c1fc86d52006076c7f3401381a6002a007c00900063f740018189016601dc2df8765019e3fe2005c003016d002600180090d0a002400581db22423ea2005c00922423e82004c06b000700e40688037001e004c06b803b0056000c296841506e6002c0048f2d012a108c2b585d90c9e0ba417980230b79000e01580030076003c36f801f0026035c00b8695207e013200bc1f70216005a007c003046a004c015800f00c616f2007c02b002600ec00d8f8b0e3e448478b8375003e00642d0802501ae0fbc10e8035206e003c170846703f60e9426283e50e721ad401080e900cd007e009803b005600a48a49065068e014400f859b0b4e03841e282dd000608d478b8e26803f00ec015801300524524832834706421164294801f000608d200fd1210141006600c802500562fdc01d82e1074a004c2d083ef03de2c2c01780550a52007a017c013007600ac00f802920c9007e01d80190dbe00ac012801b13820b845fb83a501ae0fbc0fb8c790362026402c401981b2000c048802500562fdc01d82e1074a004c2d083ef03de2c2c00d89c101a2131406b83752242152403183e5043a419439c90370d6a0b3c0d840138006006c009803b0dbe006406c8091070e41d4033804904da0052009c02b01a20364001801301224484111802e802700ac01c80d101b2000c00c802501ae00ec009801f03fa01ec023808100963c4c7f890031dba3e541f1808b03b202fc0ae822e809704e40258f80808f3a0474680651d61007e015803b004a006400180d901a200e4009801f00f6011c02f81391e26082c801405f9d06082c75a40479fea082c787401f805600ec012800301b2034406b8019006e00e4009802f00362cb4585899905fe285c0df82af008e2ccc089801f1f023fc4025c0651da9011e20581ac805f06ec03e4013a2420e1c83a82230376004c0048373205613dc0c680470232285c41e840909190066001802b007600a427f84f5004a035c01791210a9e00dc06c80390032024410683730dbe012c005800903ee0eb404a805f02f607ec0898107002d017e32684230cb900be35380d10056088c50b8223005600ec170802f00be445c59981230376006c1578d6b13320354082807880bf15340158019168200940158b0b00be0212043cb41010b19dc59f402f8aa600ac1118b2d007600a417080d70c422ccc08983b71fe63c3c7fa8fa31f761b7c305802e80fb356450b4079893a0af2023cfc506ca3a4c01f81391b9637341198fbb008e112c03c407b9f8a3a4c09c8fba80ef3fe47e08f1121423e9a03aced103b63b72039ced503ae3b72033c40b00cd01c68018ffb03ae3fd2035c06b1fba3f640eb8fe280d701ac7f581d11ff101ae0e781db1fe100060be800080d3056c00040678f2e0002026c04d0001018e0d0800080bf1d9c000405582520002028c13f0001006600c8000809f4444000404b87120002024c0730001011e2648000808b118c000403f8942000201ec4cb000100ee1ff800080731374000403789b20002014c1f30095009e2be8000804b055c0004023843e089481f81aa8037054c00040079b0e1d22001c4df0003011c01180c9000605640128001000e00ac062801b007218543a085ed009e3db2011c023004a000c0158730804700dc0148625000e0004012802b0076173401f8039004e000c0118045009203fc01e8093014e0494077403d897e0614156803d009f019c20e4049800e009401382a3000600ac01d8039008a12ec1b183a500020c142e685a100fa071a014c007004a009c151802b007617342d08001000600e421e8029008a0a6c18284db09760d8c1f98105017a0424269403f80da1e7a01dc539006f009c0128003000e00ac01b80ab06f203ac01c85ed059a18f201cc379047d009e01280030056009c01b80ab06f203ac6cd823c804f093400dc00300350096001801b004a001c001800102aa1a54131808d0b3203b40f14025800e000c0118027000e000c01183fb01da00040aa86950006001c03581e2800700040038003021a1a540a88341011a168c077837b087e07ac3a784b9066e15b2001c02b0b9a001c2d08025007200ec15782c7081a0f0c00187a9088900ee0128039007602ec188837b05c6001c2fe81de807705440778007007200ec0464039804a0004003833d058209fc0a880ef00723bc407f8007004600fc07883c306760fcc70383fa807f001c21f4039867a343c16080390c460544278802b0f3e06a43d380130012036c10480b080730b6c09e86a5054900960008007004a0cf468782c10c4a0b6c09e82a502221e7a012c07100720a4c01282c70bfa18f201cc0710aca008c01280bb058e0dec2ce851f0a561c8a012c15101de0234003803a800300ac01c83c9004a00fc03480370002056201fc03f000e025c01580390792011401fc039000e00ac1e48115011a0544077803b881a0f0c057843e804b00ac01c83c9000e009404680370b4600ea01cc0250056001c2dc80370072168c046803b82a203bc24f80690076081c15e403b8b4614d415884890932017c30486c30d1a015201cc02b007217342b385af05dd00e601585cd08be009401580070b7200dc0a880690aca18ec0c18179085e00fc05b4025822a471400dc0cb000f001c1a480450036)) (q (ReplayFast.packedGroup 4 0x2747dd40118a36148c802400d8016000c0048043019a003c06980010d9e14a423f8007000a057c0109117008200440068057029604dc29d820307c10036004800b0006034c00086cf0c7617f42fa8427019a003c23f8007007a445c020801b004a05ec2e6858d00b616840068a59147202f407e400d8016003c00882af00fe0b0c0cd800d01fa004c0e1824100321c4c7a08fcb0dce0174109802d003a17540c0400d80b22d5c4de82270f31001e3218007000211fc01e80030016034c367800d001214a4242848300360094322818f0bea17f42c08569064a0a7c2b14007800200f4001800b001e445c0668025022e001c03885cd0c86361c31982230045001e0078001007a001a006c0090016010c00d8025001e0034044808300da009c00a8007800e190a00ac0150551009e005800f222e0024021800300e217340a480238062027c12340158aca151c03485c10a420052010c06d0365005e0078016803f01cc76c400b803e0024001800b01b60a6463c803f009e003c08091211f160bd42e48d59010d007e001800b001e009400f810122423e2c17a8d591615007e00480030016036c14c85ce803308ac009c0611595003e00180268017002c0018027089d002e00181008013000c05b800902d6000c05b8009019a3c4c0ed8f0c8013) (q (ReplayFast.packedGroup 1 0x1b7c34480d30b9e005a000c00d0016000c00480d300021b3c294847f000e00141d786350016000c066800f02be445c02080d3003e004401981d900a6) (ReplayFast.packedGroup 0 0x8a000c004800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32778 : (runProg 6 (evenMask 217) (s32778,get4 s32778 0) p32778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h44 h56 h64 h72 h79 h80 h88 h100 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4271 u20 20),(R (R Z7818 u44 44) u116 116),(R u1 Z3 1)⟩,⟨Z1151,(R (R Z5317 u20 20) u100 100),Z1151,Z1151⟩,⟨(R u72 Z2072 72),Z5741,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u106 Z2991 106),Z6536,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z150 12),(R Z4432 u100 100),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R Z6724 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4588 u100 100),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1504 29),(R Z5532 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z6118,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,Z7092,Z3574,Z3574⟩⟩,⟨⟨Z931,Z5093,Z931,Z931⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,⟨Z2770,Z6368,Z2770,Z2770⟩,⟨Z3830,(R Z7532 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4310 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),(R (R Z5344 u20 20) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2178 106),(R Z5774 u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u124 Z3033 124),Z6572,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4471,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5996,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3373,Z6840,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4636 u56 56) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1535 93),Z5554,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z6156,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R (R Z7231 u44 44) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z979,Z5122,Z979,Z979⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨Z2787,Z6420,Z2787,Z2787⟩,⟨Z3876,(R Z7590 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),(R Z5372 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2213 u44 44),Z5806,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6610,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4512,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u124 Z1446 124),(R (R Z5484 u56 56) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6032,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3462,Z6950,Z3462,Z3462⟩⟩,⟨⟨(R Z696 u13 13),(R Z4695 u56 56),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1583 93),(R Z5583 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),(R Z6212 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3690,(R (R Z7336 u44 44) u88 88),Z3690,Z3690⟩⟩,⟨⟨Z1042,(R Z5144 u56 56),Z1042,Z1042⟩,⟨Z1956,(R Z5685 u103 103),Z1956,Z1956⟩,⟨(R Z2839 u103 103),(R Z6456 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4148,(R (R Z7660 u44 44) u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4388,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R (R Z5396 u20 20) u103 103),Z1341,Z1341⟩,⟨(R u124 Z2274 124),(R Z5837 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3207 u128 128),(R Z6658 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5512,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u128 128),Z6070,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3527,Z7029,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5608 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),Z6262,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,Z7492,Z3767,Z3767⟩⟩,⟨⟨Z1114,(R Z5166 u103 103),Z1114,Z1114⟩,⟨Z1987,(R (R Z5713 u56 56) u100 100),Z1987,Z1987⟩,⟨Z2946,(R Z6488 u88 88),Z2946,Z2946⟩,⟨Z4183,Z7743,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4276 u20 20) u100 100),(R Z7825 u44 44),(R u65 Z19 65)⟩,⟨Z1156,(R (R Z5323 u20 20) u56 56),Z1156,Z1156⟩,⟨(R u45 Z2096 45),Z5746,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3018,(R Z6544 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4450,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z5966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z6772 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z524 15),Z4603,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),Z6128,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,(R Z7109 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5643 u56 56),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2774,Z6382,Z2774,Z2774⟩,⟨Z3849,Z7537,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4315,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R Z5350 u20 20),Z1200,Z1200⟩,⟨(R u106 Z2183 106),(R (R Z5779 u56 56) u100 100),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3038,(R Z6580 u116 116),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z288 72),(R Z4483 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1410,Z5463,Z1410,Z1410⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6004 u44 44),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3385,(R Z6849 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4648 u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1554 29),(R Z5560 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z6172,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,(R Z7308 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z985,Z5129,Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z5667 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2815,(R Z6428 u116 116),Z2815,Z2815⟩,⟨Z3883,(R (R Z7612 u44 44) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4355 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z5377 u20 20) u100 100),Z1307,Z1307⟩,⟨Z2225,(R Z5812 u56 56),Z2225,Z2225⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6620,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4520,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u124 Z1454 124),(R Z5495 u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2409 109),Z6040,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z6973 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4704,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R u113 Z2613 113),Z6224,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3719,(R Z7346 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5149 u100 100) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,Z5696,Z1966,Z1966⟩,⟨(R (R Z2889 u88 88) u116 116),(R Z6464 u88 88),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩,⟨Z4156,(R (R Z7669 u44 44) u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R Z5407 u20 20),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z5858 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R Z6666 u116 116),Z3237,Z3237⟩⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨(R u93 Z1492 93),(R Z5517 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),(R Z6080 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,(R Z7056 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z883,(R Z5076 u20 20),Z883,Z883⟩,⟨(R Z1734 u42 42),(R (R Z5613 u56 56) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2714 113),(R Z6272 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3795,Z7499,Z3795,Z3795⟩⟩,⟨⟨Z1127,(R Z5171 u103 103),Z1127,Z1127⟩,⟨Z2001,Z5719,Z2001,Z2001⟩,⟨(R (R Z2970 u42 42) u60 60),Z6500,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩,⟨Z4187,Z7761,Z4187,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4292 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z5331 u20 20),Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3024 u60 60),Z6552,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z244,(R Z4456 u56 56),Z244,Z244⟩,⟨Z1388,(R Z5439 u56 56),Z1388,Z1388⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R Z6820 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z558,Z4614,Z558,Z558⟩,⟨(R u93 Z1527 93),(R Z5542 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6136,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7145 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R Z960 u20 20),(R Z5105 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,(R Z5649 u56 56),Z1819,Z1819⟩,⟨Z2778,(R Z6402 u88 88),Z2778,Z2778⟩,⟨Z3856,Z7543,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5358 u20 20),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u106 Z2187 106),(R (R Z5785 u56 56) u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3051,Z6588,Z3051,Z3051⟩⟩,⟨⟨Z298,Z4495,Z298,Z298⟩,⟨Z1414,(R (R Z5469 u56 56) u100 100),Z1414,Z1414⟩,⟨(R u109 Z2365 109),Z6012,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,(R (R Z6863 u44 44) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4678 u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5572,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6192,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,(R Z7314 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z1018,(R Z5134 u56 56),Z1018,Z1018⟩,⟨Z1936,Z5674,Z1936,Z1936⟩,⟨Z2822,Z6436,Z2822,Z2822⟩,⟨(R Z4126 u20 20),(R Z7643 u88 88),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨Z87,Z4364,Z87,Z87⟩,⟨Z1323,(R Z5385 u20 20),Z1323,Z1323⟩,⟨Z2236,(R (R Z5824 u56 56) u103 103),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6632 u44 44) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4531,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z6054 u88 88),Z2435,Z2435⟩,⟨Z3495,(R Z6994 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4714 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1644 80),(R Z5598 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2617 113),Z6244,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,Z7351,Z3735,Z3735⟩⟩,⟨⟨Z1095,(R Z5155 u100 100),Z1095,Z1095⟩,⟨Z1972,Z5701,Z1972,Z1972⟩,⟨Z2893,(R (R Z6472 u88 88) u116 116),Z2893,Z2893⟩,⟨Z4167,(R Z7691 u116 116),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R (R Z5413 u20 20) u56 56),Z1355,Z1355⟩,⟨(R u45 Z2306 45),(R Z5865 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u128 128),Z6678,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4560 u100 100) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1496 93),(R Z5522 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2503 49),Z6090,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3546,Z7082,Z3546,Z3546⟩⟩,⟨⟨Z921,(R Z5083 u20 20),Z921,Z921⟩,⟨(R u106 Z1755 106),Z5620,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2742,Z6280,Z2742,Z2742⟩,⟨Z3803,(R (R Z7506 u88 88) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z1140,(R Z5183 u56 56),Z1140,Z1140⟩,⟨Z2031,Z5724,Z2031,Z2031⟩,⟨(R u106 Z2978 106),(R Z6510 u116 116),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨(R Z4258 u20 20),(R (R Z7776 u44 44) u116 116),(R Z4258 u20 20),(R Z4258 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4298 u20 20) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R Z5338 u20 20),Z1187,Z1187⟩,⟨(R u106 Z2174 106),(R Z5760 u100 100),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u124 Z3029 124),Z6560,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z267,Z4466,Z267,Z267⟩,⟨Z1396,(R Z5450 u56 56),Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z5988,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,Z6830,Z3353,Z3353⟩⟩,⟨⟨(R Z562 u76 76),(R Z4628 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5549 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z6146 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R Z7181 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z969,(R Z5111 u56 56),Z969,Z969⟩,⟨Z1825,(R Z5655 u103 103),Z1825,Z1825⟩,⟨Z2783,Z6412,Z2783,Z2783⟩,⟨Z3868,(R Z7554 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R Z5367 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2206,(R Z5794 u103 103),Z2206,Z2206⟩,⟨(R u124 Z3094 124),(R Z6602 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4507,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1440,(R Z5477 u56 56),Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6020,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,Z6887,Z3455,Z3455⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨(R u29 Z1568 29),(R Z5577 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6200,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3682,Z7328,Z3682,Z3682⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5139,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1945,Z5679,Z1945,Z1945⟩,⟨Z2835,Z6444,Z2835,Z2835⟩,⟨Z4140,(R Z7652 u88 88),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,(R (R Z5391 u20 20) u103 103),Z1329,Z1329⟩,⟨Z2240,(R Z5830 u103 103),Z2240,Z2240⟩,⟨(R u64 Z3171 64),(R Z6640 u44 44),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4536,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1484 93),Z5508,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),Z6062,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3501,(R Z7009 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4719 u56 56),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6254,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3758,(R Z7371 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1107,Z5160,Z1107,Z1107⟩,⟨Z1976,(R Z5708 u100 100),Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z6480 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4174 u56 56),(R Z7734 u44 44),(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4419,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,Z5419,Z1359,Z1359⟩,⟨(R u109 Z2315 109),Z5915,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3274 64),Z6690,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4576 u56 56) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6102,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z7087,Z3564,Z3564⟩⟩,⟨⟨Z926,Z5089,Z926,Z926⟩,⟨Z1782,(R Z5626 u103 103),Z1782,Z1782⟩,⟨Z2763,(R Z6354 u88 88),Z2763,Z2763⟩,⟨Z3816,Z7522,Z3816,Z3816⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5189 u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5730 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6518,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩,⟨(R Z4265 u20 20),(R (R Z7797 u44 44) u116 116),(R Z4265 u20 20),(R Z4265 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4272 u20 20),(R (R Z7819 u44 44) u116 116),(R u1 Z6 1)⟩,⟨Z1153,(R Z5318 u20 20),Z1153,Z1153⟩,⟨(R u72 Z2076 72),Z5742,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2999,Z6538,Z2999,Z2999⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4436,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1374,(R Z5427 u56 56),Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,(R Z6741 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4592 u103 103),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z6120,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7093,Z3575,Z3575⟩⟩,⟨⟨Z932,Z5096,Z932,Z932⟩,⟨Z1791,(R Z5639 u56 56),Z1791,Z1791⟩,⟨Z2771,(R Z6374 u44 44),Z2771,Z2771⟩,⟨Z3842,(R Z7533 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4312 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),(R Z5346 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2179 106),(R (R Z5775 u56 56) u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3034 124),(R Z6574 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4472,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨(R u109 Z2357 109),Z5998,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z6841 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z573 12),(R Z4643 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1536 93),(R Z5555 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),Z6158,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7241 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z980,(R Z5123 u56 56),Z980,Z980⟩,⟨Z1837,Z5662,Z1837,Z1837⟩,⟨Z2801,(R Z6422 u44 44),Z2801,Z2801⟩,⟨Z3878,(R Z7598 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R (R Z5373 u20 20) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2214 u44 44),(R Z5807 u56 56),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6614,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4515 u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u124 Z1448 124),(R Z5486 u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2396 45),Z6034,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3463,Z6951,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z709 80),(R Z4696 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1590 93),Z5586,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z6214,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3691,(R (R Z7337 u88 88) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u29 Z1044 29),Z5146,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,(R Z5686 u103 103),Z1960,Z1960⟩,⟨Z2869,(R Z6458 u88 88),Z2869,Z2869⟩,⟨(R Z4149 u100 100),(R (R Z7661 u88 88) u116 116),(R Z4149 u100 100),(R Z4149 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4390 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1344,(R Z5403 u20 20),Z1344,Z1344⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z5853 u56 56),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R Z3208 u128 128),(R Z6660 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4547,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),(R Z5513 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z6072,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7039,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5073 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5609 u100 100) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2705,Z6264,Z2705,Z2705⟩,⟨Z3774,Z7493,Z3774,Z3774⟩⟩,⟨⟨Z1117,(R Z5167 u103 103),Z1117,Z1117⟩,⟨Z1996,(R Z5715 u100 100),Z1996,Z1996⟩,⟨Z2953,Z6494,Z2953,Z2953⟩,⟨Z4184,(R (R Z7748 u44 44) u116 116),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4278 u20 20),(R Z7835 u116 116),(R u65 Z20 65)⟩,⟨Z1158,(R Z5325 u20 20),Z1158,Z1158⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5748 u56 56),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3021 u60 60),(R Z6546 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4451,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z5433 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z5968,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z6798,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z525 15),Z4604,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1509 29),(R Z5538 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R (R Z7111 u44 44) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z957 u20 20),Z5101,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5645,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2775,Z6386,Z2775,Z2775⟩,⟨Z3850,(R Z7539 u44 44),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,(R Z5351 u20 20),Z1203,Z1203⟩,⟨(R u106 Z2184 106),(R Z5781 u100 100),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3042,Z6582,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z289 72),(R Z4484 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1411,(R Z5464 u100 100),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6006 u116 116),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3388,(R Z6850 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4674,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1555 29),(R Z5561 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,Z7311,Z3645,Z3645⟩⟩,⟨⟨Z986,(R Z5130 u103 103),Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z5668 u56 56) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2817,Z6430,Z2817,Z2817⟩,⟨Z3885,(R Z7614 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1316,Z1316⟩,⟨Z2229,(R Z5813 u56 56),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6622,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4523 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u124 Z1457 124),Z5497,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2411 109),Z6046,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R Z6975 u44 44) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4706,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u64 Z1621 64),(R Z5594 u56 56),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2614 113),Z6228,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3721,(R Z7347 u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5151 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z5697,Z1967,Z1967⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6466 u44 44) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨(R Z4159 u103 103),(R (R Z7671 u44 44) u88 88),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4404,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R (R Z5408 u20 20) u56 56),Z1351,Z1351⟩,⟨(R u45 Z2300 45),(R Z5859 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u128 128),(R Z6668 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),Z4552,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),Z6082,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,Z7057,Z3542,Z3542⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5078 u20 20) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R Z5616 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2719 113),Z6274,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3797,(R Z7503 u88 88),Z3797,Z3797⟩⟩,⟨⟨Z1128,(R Z5179 u56 56),Z1128,Z1128⟩,⟨Z2002,Z5720,Z2002,Z2002⟩,⟨(R u124 Z2973 124),Z6502,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4188,(R Z7769 u44 44),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,(R (R Z5332 u20 20) u103 103),Z1170,Z1170⟩,⟨(R u106 Z2166 106),(R Z5756 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3025,Z6554,Z3025,Z3025⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨Z2329,(R Z5982 u88 88),Z2329,Z2329⟩,⟨Z3339,(R (R Z6822 u44 44) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4616,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1528 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6138,Z2522,Z2522⟩,⟨Z3614,(R (R Z7152 u44 44) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z962,(R Z5107 u103 103),Z962,Z962⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨Z2780,(R Z6404 u88 88),Z2780,Z2780⟩,⟨Z3857,Z7544,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5359 u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2188 106),(R Z5788 u100 100),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u124 Z3081 124),Z6592,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨(R u12 Z1416 12),(R Z5472 u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2382,Z6014,Z2382,Z2382⟩,⟨Z3451,(R Z6864 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4679 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5573 u56 56),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2575,Z6194,Z2575,Z2575⟩,⟨Z3672,Z7315,Z3672,Z3672⟩⟩,⟨⟨Z1023,Z5136,Z1023,Z1023⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨Z2828,Z6438,Z2828,Z2828⟩,⟨(R Z4128 u20 20),(R Z7644 u88 88),(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩⟩,⟨⟨⟨Z88,Z4366,Z88,Z88⟩,⟨Z1326,(R (R Z5386 u20 20) u56 56),Z1326,Z1326⟩,⟨Z2237,(R Z5826 u103 103),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6634 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4532,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1476 29),Z5502,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u64 Z2449 64),(R Z6056 u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3496,Z7001,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4715 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5599,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2626 u116 116),(R Z6246 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3738,Z7354,Z3738,Z3738⟩⟩,⟨⟨Z1096,(R Z5156 u100 100),Z1096,Z1096⟩,⟨Z1973,(R Z5703 u56 56),Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R Z6474 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4170,(R Z7699 u116 116),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R (R Z5414 u20 20) u56 56),Z1356,Z1356⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5868,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3263,Z6680,Z3263,Z3263⟩⟩,⟨⟨Z491,(R Z4565 u100 100),Z491,Z491⟩,⟨(R u93 Z1497 93),Z5523,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨Z922,(R (R Z5084 u20 20) u56 56),Z922,Z922⟩,⟨(R Z1761 u100 100),(R Z5621 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2754,Z6284,Z2754,Z2754⟩,⟨Z3809,Z7513,Z3809,Z3809⟩⟩,⟨⟨(R Z1142 u88 88),Z5185,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,(R Z5726 u103 103),Z2032,Z2032⟩,⟨(R u124 Z2983 124),(R Z6512 u116 116),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨(R Z4260 u20 20),(R Z7777 u44 44),(R Z4260 u20 20),(R Z4260 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4300 u20 20) u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1192,(R Z5339 u20 20),Z1192,Z1192⟩,⟨(R u106 Z2175 106),(R (R (R Z5764 u56 56) u100 100) u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 Z3030 124),Z6562,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4467,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1400,Z5453,Z1400,Z1400⟩,⟨(R u45 Z2337 45),Z5990,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z6832 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4631 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),(R Z5550 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R Z6148 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,Z7206,Z3620,Z3620⟩⟩,⟨⟨Z970,Z5113,Z970,Z970⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨Z2784,Z6414,Z2784,Z2784⟩,⟨Z3873,(R Z7555 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R Z5368 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z5795 u103 103),Z2209,Z2209⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R Z6604 u44 44),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),Z4508,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1441,Z5479,Z1441,Z1441⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6022,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3456,(R Z6925 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4690,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5579,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2579 49),Z6202,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3684,(R Z7332 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5140 u103 103),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1946,(R Z5681 u103 103),Z1946,Z1946⟩,⟨(R Z2836 u103 103),(R Z6450 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4144,(R (R Z7653 u44 44) u88 88),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4379,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R (R Z5392 u20 20) u103 103),Z1330,Z1330⟩,⟨Z2241,(R Z5831 u103 103),Z2241,Z2241⟩,⟨Z3183,(R Z6648 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4538 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1485 93),Z5509,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2474 80),Z6064,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3503,(R Z7010 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4720 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5604 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6256,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3759,(R (R Z7377 u44 44) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z1108,(R Z5161 u56 56),Z1108,Z1108⟩,⟨Z1978,(R (R Z5709 u100 100) u103 103),Z1978,Z1978⟩,⟨(R u113 Z2933 113),(R Z6482 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4175 u56 56),(R Z7735 u116 116),(R Z4175 u56 56),(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4426,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5421 u100 100),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z5935,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3280 64),Z6692,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4583 u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1501 29),(R Z5528 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6106,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R Z7088 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z927,Z5090,Z927,Z927⟩,⟨Z1786,(R Z5627 u103 103),Z1786,Z1786⟩,⟨Z2764,Z6358,Z2764,Z2764⟩,⟨Z3818,Z7523,Z3818,Z3818⟩⟩,⟨⟨(R Z1147 u88 88),Z5192,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5731 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z2987 124),Z6520,(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨(R Z4266 u20 20),(R Z7799 u44 44),(R Z4266 u20 20),(R Z4266 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4273 u20 20) u100 100),(R (R Z7820 u44 44) u116 116),(R u1 Z11 1)⟩,⟨Z1154,(R (R Z5319 u20 20) u103 103),Z1154,Z1154⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5743 u56 56),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3011,Z6540,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z173 72),(R Z4440 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1375,Z5429,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R Z6757 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4599,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1506 29),(R Z5534 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R Z6122 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,(R Z7100 u44 44),Z3578,Z3578⟩⟩,⟨⟨Z933,Z5097,Z933,Z933⟩,⟨Z1811,Z5641,Z1811,Z1811⟩,⟨Z2772,(R Z6378 u116 116),Z2772,Z2772⟩,⟨Z3843,Z7534,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4313,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),(R Z5347 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2180 106),(R Z5777 u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3035 124),(R Z6576 u44 44),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4475 u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,(R Z5460 u56 56),Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z6000,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3382,(R Z6842 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z579 12),(R Z4644 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1552,Z5557,Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z6162,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7285,Z3641,Z3641⟩⟩,⟨⟨Z983,Z5126,Z983,Z983⟩,⟨(R u45 Z1873 45),(R (R Z5664 u100 100) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2807,(R Z6424 u44 44),Z2807,Z2807⟩,⟨Z3879,(R Z7599 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6616,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4516 u100 100),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1450,(R Z5487 u103 103),Z1450,Z1450⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6036,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3464,(R Z6952 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨(R u93 Z1592 93),Z5589,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,(R Z7339 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1070 93),Z5147,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z6460 u88 88),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩,⟨(R Z4152 u100 100),(R (R (R Z7667 u44 44) u88 88) u116 116),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4392 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,(R (R Z5404 u20 20) u56 56),Z1347,Z1347⟩,⟨(R u45 Z2297 45),Z5855,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,(R Z6662 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),(R Z6074 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3531,Z7054,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5074 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5611 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R Z6268 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3793,(R Z7494 u44 44),Z3793,Z3793⟩⟩,⟨⟨Z1119,(R (R Z5168 u56 56) u103 103),Z1119,Z1119⟩,⟨Z1998,(R Z5716 u100 100),Z1998,Z1998⟩,⟨Z2964,Z6496,Z2964,Z2964⟩,⟨Z4185,(R Z7749 u44 44),Z4185,Z4185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4282 u20 20) u103 103),Z7844,(R u65 Z21 65)⟩,⟨Z1160,(R Z5328 u20 20),Z1160,Z1160⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5749 u56 56),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3022 u60 60),(R Z6548 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R Z6799 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z531 15),(R Z4607 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1510 29),Z5540,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z6132,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R Z7130 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R Z958 u20 20),Z5103,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1815 u100 100),Z5646,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2776,Z6390,Z2776,Z2776⟩,⟨Z3854,(R Z7540 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5352 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u106 Z2185 106),(R Z5782 u100 100),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3043,Z6584,Z3043,Z3043⟩⟩,⟨⟨Z290,Z4491,Z290,Z290⟩,⟨Z1412,(R (R Z5465 u100 100) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2363 109),(R Z6008 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,(R Z6856 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4675,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5562 u56 56) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,Z7312,Z3649,Z3649⟩⟩,⟨⟨Z988,Z5132,Z988,Z988⟩,⟨(R Z1920 u103 103),(R Z5670 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2818,Z6432,Z2818,Z2818⟩,⟨Z3887,(R Z7616 u44 44),Z3887,Z3887⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,(R (R Z5380 u20 20) u100 100),Z1321,Z1321⟩,⟨Z2232,Z5816,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6624,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4524 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1460 u76 76),Z5498,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2420 109),Z6050,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,Z6987,Z3489,Z3489⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4707,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u64 Z1624 64),Z5596,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2615 113),Z6238,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3724,Z7348,Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5152 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5698 u56 56),Z1969,Z1969⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R Z6468 u44 44) u88 88),(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩,⟨(R Z4160 u103 103),(R Z7680 u88 88),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4406 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z5410 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2302 45),Z5862,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3259 u128 128),Z6674,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4556 u100 100),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1494 93),Z5520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2497 49),Z6086,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3543,Z7059,Z3543,Z3543⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5080 u20 20) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1736 u42 42),(R Z5617 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2731,Z6276,Z2731,Z2731⟩,⟨Z3799,(R Z7504 u88 88),Z3799,Z3799⟩⟩,⟨⟨Z1138,Z5181,Z1138,Z1138⟩,⟨Z2003,(R Z5721 u56 56),Z2003,Z2003⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6504,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩,⟨(R Z4254 u20 20),(R Z7770 u116 116),(R Z4254 u20 20),(R Z4254 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4295 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,(R Z5335 u20 20),Z1172,Z1172⟩,⟨(R u106 Z2170 106),(R (R Z5757 u56 56) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3026 124),Z6556,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z256,Z4463,Z256,Z256⟩,⟨Z1394,Z5442,Z1394,Z1394⟩,⟨(R u45 Z2331 45),(R Z5984 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R Z6823 u88 88) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4619,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1529 93),(R Z5546 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z6140,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,(R Z7154 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z967,Z5109,Z967,Z967⟩,⟨Z1822,(R Z5653 u100 100),Z1822,Z1822⟩,⟨Z2781,Z6408,Z2781,Z2781⟩,⟨Z3861,(R (R Z7546 u44 44) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5361 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2189,(R Z5791 u103 103),Z2189,Z2189⟩,⟨(R u124 Z3082 124),Z6594,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4500 u56 56),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u12 Z1419 12),(R Z5473 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R Z6865 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4686,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5575,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6196,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R Z7320 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1029,Z5137,Z1029,Z1029⟩,⟨Z1940,(R Z5676 u56 56),Z1940,Z1940⟩,⟨Z2831,Z6440,Z2831,Z2831⟩,⟨Z4135,(R (R Z7645 u44 44) u88 88),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4367,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5388 u20 20),Z1327,Z1327⟩,⟨Z2238,(R Z5827 u103 103),Z2238,Z2238⟩,⟨Z3158,(R Z6636 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z392 72),Z4534,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1477 29),(R Z5504 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6058,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3498,(R Z7002 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z819 80),(R Z4716 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5600 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6248 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3741,Z7362,Z3741,Z3741⟩⟩,⟨⟨Z1098,(R Z5157 u103 103),Z1098,Z1098⟩,⟨Z1974,(R Z5704 u56 56),Z1974,Z1974⟩,⟨(R u49 Z2908 49),(R Z6476 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z4171,Z7725,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z5417 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z5871 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3267 64),Z6682,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4572 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1498 93),(R Z5524 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6094,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,Z7085,Z3550,Z3550⟩⟩,⟨⟨Z923,(R Z5086 u20 20),Z923,Z923⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨(R Z2757 u56 56),Z6288,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3811,Z7514,Z3811,Z3811⟩⟩,⟨⟨(R Z1143 u88 88),Z5186,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,(R Z5727 u103 103),Z2035,Z2035⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6514,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩,⟨(R Z4262 u20 20),(R Z7778 u44 44),(R Z4262 u20 20),(R Z4262 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4306 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z5340 u20 20),Z1193,Z1193⟩,⟨(R u106 Z2176 106),(R (R Z5766 u100 100) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z3031 124),Z6564,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4468,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1401,(R Z5454 u100 100),Z1401,Z1401⟩,⟨(R u45 Z2338 45),Z5992,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z6833 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z564 u79 79),(R Z4632 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),(R Z5551 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),Z6150,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩,⟨⟨Z971,Z5114,Z971,Z971⟩,⟨Z1830,Z5658,Z1830,Z1830⟩,⟨Z2785,Z6416,Z2785,Z2785⟩,⟨Z3874,Z7559,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4338 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),(R Z5803 u56 56),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z6606 u116 116),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4510,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 Z1443 124),Z5480,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2393 45),Z6024,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,Z6946,Z3458,Z3458⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4691,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5580,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z6204,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3688,(R Z7334 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5142,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1948,(R Z5682 u103 103),Z1948,Z1948⟩,⟨(R Z2837 u103 103),(R Z6452 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4146,(R (R Z7654 u88 88) u116 116),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4380,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,(R (R (R Z5393 u20 20) u56 56) u103 103),Z1333,Z1333⟩,⟨(R u106 Z2269 106),(R (R Z5833 u56 56) u103 103),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3205 u128 128),(R Z6654 u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z406,(R Z4539 u56 56),Z406,Z406⟩,⟨(R u93 Z1486 93),Z5510,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2476 80),Z6066,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3505,(R (R Z7016 u44 44) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6258,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3762,Z7390,Z3762,Z3762⟩⟩,⟨⟨Z1109,Z5163,Z1109,Z1109⟩,⟨Z1983,(R Z5711 u100 100),Z1983,Z1983⟩,⟨(R u113 Z2934 113),(R Z6484 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4176 u56 56),(R Z7741 u44 44),(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨Z139,Z4427,Z139,Z139⟩,⟨Z1368,Z5422,Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z5954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6694,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4584 u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1502 29),Z5530,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z6108,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,(R Z7089 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z929,Z5091,Z929,Z929⟩,⟨Z1787,(R (R Z5628 u56 56) u103 103),Z1787,Z1787⟩,⟨Z2768,Z6362,Z2768,Z2768⟩,⟨Z3821,(R Z7525 u116 116),Z3821,Z3821⟩⟩,⟨⟨Z1148,(R Z5313 u20 20),Z1148,Z1148⟩,⟨Z2070,Z5738,Z2070,Z2070⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6528,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩,⟨(R Z4268 u20 20),(R Z7803 u116 116),(R Z4268 u20 20),(R Z4268 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4274 u20 20) u100 100),(R (R Z7821 u44 44) u116 116),(R u1 Z18 1)⟩,⟨Z1155,(R Z5322 u20 20),Z1155,Z1155⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z3015,(R Z6542 u44 44),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z179 72),Z4446,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1380,Z5431,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z5964,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,Z6768,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z522 12),Z4602,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z6124 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R Z7107 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z934,(R Z5098 u56 56),Z934,Z934⟩,⟨(R (R Z1812 u100 100) u103 103),Z5642,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2773,(R Z6379 u116 116),Z2773,Z2773⟩,⟨Z3848,Z7536,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z35,Z4314,Z35,Z35⟩,⟨(R Z1199 u88 88),(R (R Z5348 u20 20) u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2182 106),(R Z5778 u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3037,(R Z6578 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z287 72),(R Z4476 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1409,Z5462,Z1409,Z1409⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6002 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4647 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1553,Z5558,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z6164,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,Z7307,Z3642,Z3642⟩⟩,⟨⟨Z984,(R Z5128 u100 100),Z984,Z984⟩,⟨(R u109 Z1905 109),(R Z5666 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u56 56),(R Z6426 u116 116),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3881,(R Z7605 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4354 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R (R Z5376 u20 20) u100 100),Z1304,Z1304⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6618,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z380 72),Z4519,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u124 Z1452 124),Z5494,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6038,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3465,(R Z6953 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4703,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1594 93),Z5592,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),Z6220,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3718,Z7344,Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5148 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,(R Z5694 u56 56),Z1963,Z1963⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z6462 u88 88),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,⟨Z4155,(R (R Z7668 u44 44) u88 88),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1348,(R Z5406 u20 20),Z1348,Z1348⟩,⟨(R u45 Z2298 45),Z5856,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3216 64),(R Z6664 u116 116),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2494 49),(R Z6078 u116 116),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3536,Z7055,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5075 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u42 42),(R Z5612 u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2713 113),(R Z6270 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3794,(R Z7495 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z1120,(R Z5170 u103 103),Z1120,Z1120⟩,⟨Z1999,(R Z5717 u103 103),Z1999,Z1999⟩,⟨(R (R Z2967 u42 42) u60 60),Z6498,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩,⟨Z4186,(R Z7750 u44 44),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4284 u20 20) u103 103),Z7846,(R u65 Z22 65)⟩,⟨Z1165,(R (R Z5330 u20 20) u100 100),Z1165,Z1165⟩,⟨(R u109 Z2121 109),Z5752,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),Z6550,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4455 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨(R u109 Z2326 109),Z5978,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R Z6819 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z554,(R Z4608 u56 56),Z554,Z554⟩,⟨Z1526,Z5541,Z1526,Z1526⟩,⟨(R u113 Z2519 113),Z6134,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3601,(R Z7138 u44 44),Z3601,Z3601⟩⟩,⟨⟨(R Z959 u20 20),Z5104,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5648 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,Z6394,Z2777,Z2777⟩,⟨Z3855,Z7542,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5357 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2186 106),(R (R Z5784 u56 56) u100 100),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3044,Z6586,Z3044,Z3044⟩⟩,⟨⟨Z293,Z4494,Z293,Z293⟩,⟨Z1413,(R Z5468 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2364 109),Z6010,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,(R Z6857 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4676,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1557 29),(R Z5565 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R Z6186 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z7313 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z1017,Z5133,Z1017,Z1017⟩,⟨Z1924,(R Z5671 u100 100),Z1924,Z1924⟩,⟨Z2820,Z6434,Z2820,Z2820⟩,⟨Z3888,Z7625,Z3888,Z3888⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4363,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R (R Z5381 u20 20) u100 100),Z1322,Z1322⟩,⟨Z2235,(R Z5823 u103 103),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6630 u44 44) u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z4530,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1473 29),(R Z5499 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6052,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3491,Z6993,Z3491,Z3491⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4708,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1627 u16 16),Z5597,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2616 113),Z6242,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,Z7350,Z3733,Z3733⟩⟩,⟨⟨Z1091,(R (R Z5153 u56 56) u100 100),Z1091,Z1091⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R Z6470 u88 88) u116 116),(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩,⟨Z4166,Z7688,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4407 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R Z5411 u20 20),Z1354,Z1354⟩,⟨(R u45 Z2304 45),(R Z5864 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3260 u128 128),Z6676,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z465,(R (R Z4558 u100 100) u103 103),Z465,Z465⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2498 49),Z6088,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3545,Z7064,Z3545,Z3545⟩⟩,⟨⟨Z920,(R Z5082 u20 20),Z920,Z920⟩,⟨(R Z1737 u42 42),Z5619,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2734,Z6278,Z2734,Z2734⟩,⟨Z3800,(R (R Z7505 u44 44) u88 88),Z3800,Z3800⟩⟩,⟨⟨Z1139,Z5182,Z1139,Z1139⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u124 Z2976 124),(R Z6508 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨(R Z4255 u20 20),Z7771,(R Z4255 u20 20),(R Z4255 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4296 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1174,(R (R Z5336 u20 20) u56 56),Z1174,Z1174⟩,⟨(R u106 Z2171 106),(R Z5759 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3028 124),Z6558,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z266,Z4464,Z266,Z266⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z5986,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,Z6829,Z3352,Z3352⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4620,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1530 93),(R (R Z5547 u56 56) u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R Z6142 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,Z7165,Z3616,Z3616⟩⟩,⟨⟨Z968,Z5110,Z968,Z968⟩,⟨Z1824,Z5654,Z1824,Z1824⟩,⟨Z2782,Z6410,Z2782,Z2782⟩,⟨Z3866,(R Z7547 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4332 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z5363 u20 20) u100 100),Z1254,Z1254⟩,⟨Z2203,(R (R Z5792 u56 56) u103 103),Z2203,Z2203⟩,⟨(R u124 Z3088 124),Z6596,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4506,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u12 Z1425 12),Z5476,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2384 45),Z6018,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3454,Z6876,Z3454,Z3454⟩⟩,⟨⟨Z671,Z4687,Z671,Z671⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5576,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2577 49),Z6198,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3680,(R Z7325 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5138 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,Z5678,Z1943,Z1943⟩,⟨(R Z2834 u103 103),Z6442,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z4138,(R (R Z7646 u88 88) u116 116),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4368,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1328,(R Z5389 u20 20),Z1328,Z1328⟩,⟨Z2239,(R (R Z5828 u56 56) u103 103),Z2239,Z2239⟩,⟨(R u64 Z3169 64),(R Z6638 u44 44),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4535,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5505 u56 56),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2468 80),Z6060,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3500,Z7004,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4718 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6252,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3756,(R Z7363 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z1099,Z5159,Z1099,Z1099⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6478 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4172,Z7733,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5418,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z5875,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3268 64),Z6684,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z502,(R (R Z4574 u56 56) u100 100),Z502,Z502⟩,⟨(R u93 Z1499 93),Z5526,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6096,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3563,Z7086,Z3563,Z3563⟩⟩,⟨⟨Z924,(R Z5087 u20 20),Z924,Z924⟩,⟨Z1770,Z5624,Z1770,Z1770⟩,⟨Z2762,Z6350,Z2762,Z2762⟩,⟨Z3813,(R Z7516 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5188 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R Z5728 u56 56) u103 103),Z2041,Z2041⟩,⟨(R u124 Z2985 124),Z6516,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨(R Z4264 u20 20),Z7789,(R Z4264 u20 20),(R Z4264 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4308 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),(R (R Z5342 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2177 106),(R (R Z5767 u100 100) u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3032 124),Z6570,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4470,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z5994,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4635 u56 56) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),Z5553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),Z6154,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7209 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z972,(R Z5117 u100 100),Z972,Z972⟩,⟨Z1831,(R Z5659 u56 56),Z1831,Z1831⟩,⟨Z2786,Z6418,Z2786,Z2786⟩,⟨Z3875,(R (R Z7571 u44 44) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R Z5371 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),Z5805,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6608 u116 116),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z4511,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1444,(R Z5483 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2394 45),Z6030,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,Z6948,Z3460,Z3460⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4694 u56 56),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5582 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R Z6210 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3689,(R Z7335 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5143,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1949,(R (R Z5683 u56 56) u103 103),Z1949,Z1949⟩,⟨(R Z2838 u103 103),(R Z6454 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z4147,(R Z7655 u88 88),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4381 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1335,(R (R Z5395 u20 20) u103 103),Z1335,Z1335⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z5834 u56 56) u103 103),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3206 u128 128),(R Z6656 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4540 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R Z5511 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2479 80),Z6068,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3506,(R Z7017 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6260,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3763,Z7491,Z3763,Z3763⟩⟩,⟨⟨Z1111,Z5164,Z1111,Z1111⟩,⟨Z1984,(R Z5712 u100 100),Z1984,Z1984⟩,⟨Z2942,(R Z6486 u88 88),Z2942,Z2942⟩,⟨Z4182,(R Z7742 u116 116),Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨Z1369,(R Z5423 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z5956,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4587 u100 100),Z512,Z512⟩,⟨(R u29 Z1503 29),Z5531,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),Z6114,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,Z7090,Z3572,Z3572⟩⟩,⟨⟨Z930,(R Z5092 u100 100),Z930,Z930⟩,⟨Z1788,(R Z5631 u103 103),Z1788,Z1788⟩,⟨Z2769,Z6366,Z2769,Z2769⟩,⟨Z3823,Z7531,Z3823,Z3823⟩⟩,⟨⟨Z1149,(R Z5314 u20 20),Z1149,Z1149⟩,⟨(R u72 Z2071 72),(R Z5739 u56 56),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u106 Z2989 106),Z6534,(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨(R Z4270 u20 20),Z7810,(R Z4270 u20 20),(R Z4270 u20 20)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32778 ok32778)
