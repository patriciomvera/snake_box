import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s13404 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9076689904751377694788) (lf 90119) (lf 90119)) (lf 1466539) (lf 2056427) (lf 1130522266879852612)) (node (lf 1171471) (lf 860249) (lf 3359103) (lf 8560262102494514708488)) (node (lf 119309428007063) (lf 119311441764505) (lf 138550545711156) (lf 8560036930209727168534)) (node (lf 1071961176664260774) (lf 15503777959) (lf 1130531059349127182) (lf 8560172045895129923620))) (node (node (node (lf 9463472261) (lf 9003056051943247773766) (lf 9463472261) (lf 9463472261)) (lf 532543) (lf 3211529) (lf 1071965573368102982)) (node (lf 14161191059) (lf 909327) (lf 94568200896536) (lf 8707908114877520871436)) (node (lf 10551816850382935736334) (lf 8389369941) (lf 7822284277342989189172) (lf 91262686642208)) (node (lf 64325255864341) (lf 16040943791) (lf 1130531059885998102) (lf 9076680881059448520742))) (node (node (node (lf 2617368583) (lf 9076897092324469669996) (lf 2617368583) (lf 2617368583)) (lf 1153027620231151800) (lf 3260709) (lf 1130538762775740532)) (node (lf 1237015) (lf 134704738771093) (lf 1490998) (lf 9076536752677232869390)) (node (lf 1324114368627269638) (lf 133056612319460) (lf 891787497707888648) (lf 891820483057057824)) (node (lf 30239992635415) (lf 8389566517) (lf 1130538757407031332) (lf 1071964470836232240))) (node (node (lf 10268778631) (lf 581701) (lf 3424599) (lf 7231952413996934955016)) (node (lf 118209782145159) (lf 119311441649815) (lf 117661971955796) (lf 8707745989688981749780)) (node (lf 59926672416781) (lf 15369543845) (lf 1130512367516958732) (lf 1108015258624950304)) (node (lf 101717107974297) (lf 135805122822326) (lf 138003205521456) (lf 8560181064089500958776)))) (node (node (node (node (lf 1204357) (lf 8707908145663846449220) (lf 1204357) (lf 1204357)) (lf 9224227824150015983770) (lf 1153060609606910140) (lf 1130533261996294212)) (node (lf 11745222795) (lf 1663051) (lf 3473791) (lf 9076842994153359736840)) (node (lf 119309428007049) (lf 680011) (lf 138552693194836) (lf 8560172038198548529174)) (node (lf 8781505959233624260750) (lf 7449976939) (lf 698140415546802196) (lf 8560181053094384680996))) (node (node (node (lf 10000375941) (lf 9076897071433748742214) (lf 10000375941) (lf 10000375941)) (lf 516127) (lf 3162383) (lf 1130533263338471512)) (node (lf 83418980840614172431630340) (lf 14430150867) (lf 105563317338136) (lf 891790796242812942)) (node (lf 999903581552459918) (lf 17248805081) (lf 1130480481410842632) (lf 1107976775717404704)) (node (lf 101716973625493) (lf 17248936173) (lf 137999715532836) (lf 9076770953051996094502))) (node (node (lf 9597689991) (lf 1613893) (lf 3227943) (lf 8707538817509052563464)) (node (lf 84022336846697872777953286) (lf 1098995421161226388) (lf 2064508) (lf 8560181040999756775438)) (node (lf 127005875298439) (lf 7315693605) (lf 1044920334828765192) (lf 1107993268392067104)) (node (lf 9076653869361651925158) (lf 1135041812513980596) (lf 891803996086911014) (lf 1062958370958917680))) (node (node (lf 9597722763) (lf 729159) (lf 3228003) (lf 8560172030501967134728)) (node (lf 1253401) (lf 8191327264458147414166) (lf 105563719991326) (lf 1153030366190682132)) (node (lf 1062952877763674276) (lf 7449927719) (lf 1062934733606715404) (lf 7305658340891777351716)) (node (lf 105565532897432) (lf 7986913337) (lf 138005084799024) (lf 9076689898154307928120)))) (node (node (node (node (lf 872488965) (lf 9076861041537218084932) (lf 872488965) (lf 872488965)) (lf 8389140541) (lf 2105597) (lf 1130538759554515012)) (node (lf 783713206178758790) (lf 15906463885) (lf 1245208) (lf 1107962482066194444)) (node (lf 972878684850667656) (lf 2056415) (lf 7896071249239915102252) (lf 8707908120375079010326)) (node (lf 12282405043) (lf 1639370194860933164) (lf 1130504671472320532) (lf 1153030367264423972))) (node (node (node (lf 13221666949) (lf 9076843038133824847960) (lf 13221666949) (lf 13221666949)) (lf 12819292335) (lf 3211543) (lf 1130534363923857512)) (node (lf 99516071190661) (lf 16309182611) (lf 7896071238244798824472) (lf 6125057700878335901710)) (node (lf 10773348927599370608644) (lf 2097368) (lf 698140414741495816) (lf 130849266073632)) (node (lf 9002857885867424759956) (lf 17181819116) (lf 891802896575283236) (lf 972878680487821360))) (node (node (lf 10134610055) (lf 125358554259588) (lf 3178801) (lf 1107960283042938888)) (node (lf 100615582834835) (lf 65426915254295) (lf 138550008840236) (lf 828743699054985236)) (node (lf 1035927981531652230) (lf 16443580645) (lf 1071941932593037320) (lf 1062958370958917664)) (node (lf 9076653868811560468630) (lf 974935) (lf 1130534359494672422) (lf 1108004263508508720))) (node (node (lf 1155085) (lf 5973270537) (lf 3482023) (lf 1153029265873731592)) (node (lf 18143619768329) (lf 9076798001593970114710) (lf 105564659515436) (lf 9076843000750429503508)) (node (lf 1433647) (lf 16577798375) (lf 1130485979371716622) (lf 972867685371478052)) (node (lf 1548467) (lf 7852597337) (lf 1130531062167699512) (lf 9003056044246666379320)))) (node (node (node (node (lf 2483134469) (lf 8781623065464292442182) (lf 2483134469) (lf 2483134469)) (lf 16980123837) (lf 3449251) (lf 1044943975603830854)) (node (lf 1163400) (lf 15839346828) (lf 105563317338136) (lf 891789696731316236)) (node (lf 1269907) (lf 1728667) (lf 7896026214343152943150) (lf 882795691481792544)) (node (lf 16308920467) (lf 16980484269) (lf 1130537656821645332) (lf 9076843009546522525732))) (node (node (node (lf 1543577607) (lf 9076897081329353392216) (lf 1543577607) (lf 1543577607)) (lf 1581121) (lf 3490079) (lf 1130534364192292972)) (node (lf 954846693886673028) (lf 64327135043605) (lf 117658348077086) (lf 7969732108252646506510)) (node (lf 125355869642884) (lf 1925349) (lf 137997836484616) (lf 891813885987192864)) (node (lf 1499191) (lf 16577896691) (lf 1130531060825522212) (lf 1107986671322202160))) (node (node (lf 13355901063) (lf 14362927238) (lf 3522881) (lf 8560036922513145774088)) (node (lf 100615985488019) (lf 119311441748167) (lf 105565330604086) (lf 7305739396888977145876)) (node (lf 11745452171) (lf 15906676933) (lf 698139315498287116) (lf 1108004263508508704)) (node (lf 4362543157) (lf 135805928259798) (lf 138001057775664) (lf 8560172056890246201400))) (node (node (lf 1155211) (lf 565257) (lf 3219847) (lf 8781541966586139164680)) (node (lf 48929945329673) (lf 5973401625) (lf 117659421818926) (lf 1107967979624333334)) (node (lf 61026049777679) (lf 16040911047) (lf 882790748645785614) (lf 8560118002699601379364)) (node (lf 1564851) (lf 1693418338862825560) (lf 1130538758749208632) (lf 7969885260326791331908))))) (node (node (node (node (node (lf 155659) (lf 1153030369411907652) (lf 155659) (lf 155659)) (lf 2056371) (lf 1711436585663037500) (lf 1044942876092203076)) (node (lf 3154370575) (lf 729097) (lf 3383707) (lf 8707836055084459556872)) (node (lf 101715094446217) (lf 14564384921) (lf 105565330604086) (lf 1044917583901753366)) (node (lf 1071952929991475342) (lf 9076870068535266164902) (lf 1062934733740933134) (lf 8707745998485074772004))) (node (node (node (lf 10000343173) (lf 9076843028238220197958) (lf 10000343173) (lf 10000343173)) (lf 516151) (lf 3293449) (lf 1130534361642156102)) (node (lf 14161207443) (lf 7449665551) (lf 95667712540696) (lf 747675606019473422)) (node (lf 855771350710796430) (lf 1827031) (lf 9298023803242437673012) (lf 882796790993436704)) (node (lf 64324987297813) (lf 16040911023) (lf 1130534358420930582) (lf 7969885243834116915238))) (node (node (node (lf 4764852231) (lf 1153056760375722092) (lf 4764852231) (lf 4764852231)) (lf 140750441922748) (lf 3309861) (lf 140754334679156)) (node (lf 47830836387863) (lf 134704470204565) (lf 1572928) (lf 7969741115451901263886)) (node (lf 1324114369164140550) (lf 1876069) (lf 891797947497889800) (lf 1044942872669356064)) (node (lf 65424633159703) (lf 7852433461) (lf 140754334023716) (lf 1107993268392067120))) (node (node (lf 10268778629) (lf 5973270597) (lf 3359067) (lf 7305739390291907379208)) (node (lf 6715326495144419672198) (lf 135804250415255) (lf 94568603549726) (lf 9002893894868871446548)) (node (lf 59926403915789) (lf 1892455) (lf 972862741059141644) (lf 1108016358136594464)) (node (lf 106115288703129) (lf 1112522164304265398) (lf 138004279394352) (lf 8707755016679445807160)))) (node (node (node (node (lf 1204359) (lf 9003056050843736145988) (lf 1204359) (lf 1204359)) (lf 1548349) (lf 25636552766) (lf 1071964473856475204)) (node (lf 10671480967) (lf 1663115) (lf 3506559) (lf 9003074032256896827400)) (node (lf 828746454143238280) (lf 1558296054108602394) (lf 138552827412566) (lf 8707745990788493377558)) (node (lf 35737416622125) (lf 16040960235) (lf 85222083526676) (lf 8707755005684329529380))) (node (node (node (lf 11074117765) (lf 8707908156658962727000) (lf 11074117765) (lf 11074117765)) (lf 12953575607) (lf 3195157) (lf 1130534362850115672)) (node (lf 99516071190675) (lf 16309199059) (lf 116558433779736) (lf 1071934784021987342)) (node (lf 35736342749209) (lf 1818840) (lf 698136016694919176) (lf 140748628738080)) (node (lf 134702591025317) (lf 17248936169) (lf 828752501791981604) (lf 8707908129171172032550))) (node (node (lf 10134560903) (lf 1459221260487139332) (lf 3260711) (lf 882780298318970888)) (node (lf 84023517438318590189256710) (lf 1761367) (lf 98967589650476) (lf 8560262105793049591822)) (node (lf 100067236438150) (lf 7852564517) (lf 1130531058946473992) (lf 140750642249760)) (node (lf 9076653869361651925142) (lf 1135041812513849524) (lf 1130512369261789222) (lf 1071965570347876400))) (node (node (lf 11476787339) (lf 860231) (lf 3195245) (lf 8707745983091911983112)) (node (lf 18143619768341) (lf 9076798002144061571222) (lf 7896071241543333707806) (lf 8707836061681529323540)) (node (lf 1062944631225090188) (lf 7986798631) (lf 1130533258238197772) (lf 7969741127546529169444)) (node (lf 105565532881048) (lf 7986815065) (lf 138005219033136) (lf 8560262128882793775160)))) (node (node (node (node (lf 1409359877) (lf 9076870048736472842308) (lf 1409359877) (lf 1409359877)) (lf 8389107765) (lf 17249050817) (lf 140754334285892)) (node (lf 9597722761) (lf 15906414733) (lf 95667712540696) (lf 6789140486433576091660)) (node (lf 972878684850651272) (lf 1826971) (lf 7822230230848925761582) (lf 8781695096670051434518)) (node (lf 12148170899) (lf 1941739) (lf 891797948303196180) (lf 8560262117887677497380))) (node (node (node (lf 13221798021) (lf 9003074076237361938520) (lf 13221798021) (lf 13221798021)) (lf 12819292319) (lf 3277079) (lf 1130537662458789992)) (node (lf 117108257235077) (lf 1089988771796639890) (lf 1294366) (lf 6789140487533087719438)) (node (lf 99517413499013) (lf 876647) (lf 85221278220296) (lf 135247849455648)) (node (lf 9002839869819446395028) (lf 17181819112) (lf 1130512369127571492) (lf 1044936275599491120))) (node (node (lf 11208351879) (lf 1630279) (lf 3211569) (lf 140746615422984)) (node (lf 87421443301511) (lf 65426780905495) (lf 105564793733166) (lf 1107966880112705556)) (node (lf 3154485291) (lf 15638241477) (lf 1130534357481406472) (lf 1107994367903711264)) (node (lf 1515577) (lf 974903) (lf 1130538757541249062) (lf 1108013059601662000))) (node (node (lf 1206988890263601156) (lf 7047012361) (lf 3252619) (lf 7969885227341442498568)) (node (lf 31338296188951) (lf 1777753) (lf 117659287601196) (lf 9076861015148939018260)) (node (lf 26941189316623) (lf 15638257863) (lf 1130494775464869902) (lf 7231952429390097743908)) (node (lf 1548459) (lf 7852597305) (lf 1130534360702631992) (lf 9076843020541638803512)))) (node (node (node (node (lf 2483200005) (lf 9076770970644182138950) (lf 2483200005) (lf 2483200005)) (lf 12685058221) (lf 3482023) (lf 1130531063107223622)) (node (lf 1147016) (lf 15839297676) (lf 117657945423896) (lf 8707691942095406694412)) (node (lf 1269899) (lf 2056395) (lf 7896071250339426730030) (lf 891802890870751264)) (node (lf 1482805) (lf 1941677) (lf 140754333892628) (lf 9076861023945032040484))) (node (node (node (lf 2617319431) (lf 9076861061328427384936) (lf 2617319431) (lf 2617319431)) (lf 35737953509409) (lf 3178789) (lf 1130537662861443182)) (node (lf 954862087250813074) (lf 119311307530437) (lf 1409068) (lf 8560027918612425900046)) (node (lf 125356406513796) (lf 1990885) (lf 1130504670667014152) (lf 1044936275599491104)) (node (lf 31339772698647) (lf 9224480056519836713138) (lf 1130533259848810532) (lf 891820483057057840))) (node (node (lf 13356032135) (lf 15436669062) (lf 3293509) (lf 8707610875103090622472)) (node (lf 100615985488007) (lf 119311441748119) (lf 117659958689846) (lf 8560117993903508357140)) (node (lf 1417261) (lf 15906676901) (lf 1130493675819008012) (lf 1099005860212703264)) (node (lf 3825639449) (lf 135805928259766) (lf 138001863180336) (lf 9002893914660080746552))) (node (node (lf 11610988677) (lf 7047159877) (lf 3375485) (lf 9002902895471056437256)) (node (lf 84122774184073) (lf 729173) (lf 100067638165556) (lf 7231862349700968775702)) (node (lf 91277957943849737030778894) (lf 16040911015) (lf 891797947900542990) (lf 8707691955289546227748)) (node (lf 1564843) (lf 1693418338862694456) (lf 140754334187576) (lf 8560181070686570725444))))) (node (node (node (node (node (lf 1106053) (lf 8560262135479863541828) (lf 1106053) (lf 1106053)) (lf 1400987) (lf 1711436585662906428) (lf 1130531062973005892)) (node (lf 9961448981879698046982) (lf 860169) (lf 3408255) (lf 8781623031379431981064)) (node (lf 119307280490633) (lf 14564368537) (lf 117659958689846) (lf 7231952421693516349462)) (node (lf 1071961176664260750) (lf 1908841) (lf 1130538755930636302) (lf 9002893903664964468772))) (node (node (node (lf 11074084997) (lf 1153049061244076102) (lf 11074084997) (lf 11074084997)) (lf 4228243487) (lf 3195149) (lf 140754334302278)) (node (lf 7748434236364146507923) (lf 1504262753647902734) (lf 98966247473176) (lf 78068547059726)) (node (lf 999886538786652302) (lf 1826975) (lf 7896071254737473241142) (lf 891803990382395424)) (node (lf 134702591025331) (lf 131407344877742) (lf 140754333909014) (lf 8560181054193896308774))) (node (node (lf 2617434119) (lf 140750441922744) (lf 3162407) (lf 140754334695542)) (node (lf 47832447000599) (lf 972894631594852500) (lf 1736788) (lf 972855590743572494)) (node (lf 100617059360903) (lf 7047258149) (lf 1130512367248523272) (lf 1071964470836232224)) (node (lf 101717107859607) (lf 134706483601589) (lf 1130504672680280102) (lf 972886377069330480))) (node (node (lf 83572078723204) (lf 7047012421) (lf 3318163) (lf 8560117987306438590472)) (node (lf 7895918115861830975622) (lf 135804116066455) (lf 95668115193886) (lf 8560181044298291658772)) (node (lf 130303739076749) (lf 7047274535) (lf 1130522263121756172) (lf 140753461166112)) (node (lf 105565532897460) (lf 7986913385) (lf 138004547862576) (lf 8781541992974418231352)))) (node (node (node (node (lf 1204363) (lf 9076843027138708570180) (lf 1204363) (lf 1204363)) (lf 4362575925) (lf 25636487230) (lf 1130534361507938372)) (node (lf 11745222791) (lf 15906463941) (lf 3539327) (lf 9076861008551869251592)) (node (lf 972861642219094152) (lf 1827027) (lf 7084360466799689891884) (lf 8560181045397803286550)) (node (lf 167129056133164) (lf 1941613) (lf 1130493676355878932) (lf 8781541981979301953572))) (node (node (node (lf 13221601413) (lf 8781695132953935151192) (lf 13221601413) (lf 13221601413)) (lf 12953575599) (lf 3277077) (lf 140754334449752)) (node (lf 117108257235091) (lf 14295916691) (lf 138548666662936) (lf 1107963581577822222)) (node (lf 1315106069726666756) (lf 17181688024) (lf 1130481580922486792) (lf 107756703318048)) (node (lf 6936804533563976614036) (lf 17248919785) (lf 1130504672546062372) (lf 9076861025044543668262))) (node (node (lf 11208302727) (lf 15369674949) (lf 3309863) (lf 891787497707929608)) (node (lf 84023517546404981246148614) (lf 65426915254343) (lf 116559775957036) (lf 8781623034677966864398)) (node (lf 126455515504774) (lf 6778560549) (lf 1062934733338279944) (lf 972886377069330464)) (node (lf 9076626847213796245654) (lf 1103514964915290292) (lf 1130522264866586662) (lf 1044953867785797680))) (node (node (lf 13624270987) (lf 581641) (lf 3244397) (lf 9002893888271801679880)) (node (lf 13745439023113) (lf 9076770979996205891734) (lf 95669054717996) (lf 8707908119275567382548)) (node (lf 1062952877763674252) (lf 6912794663) (lf 1130537656284774412) (lf 828752495148138532)) (node (lf 11584834534455200006170) (lf 7986815033) (lf 17181925424) (lf 9002983986652628320312)))) (node (node (node (node (lf 2483101701) (lf 8560262136579375169606) (lf 2483101701) (lf 2483101701)) (lf 8389107757) (lf 17249050817) (lf 972886381565771846)) (node (lf 9530605704) (lf 15839346884) (lf 98966247473176) (lf 7305649320498383061004)) (node (lf 253979) (lf 1728715) (lf 9297969756748374245422) (lf 9076843001849941131286)) (node (lf 16308936883) (lf 1941733) (lf 1044920335634071572) (lf 9076770951952484466724))) (node (node (node (lf 1105927) (lf 9076861052532334362712) (lf 1105927) (lf 1105927)) (lf 12819226783) (lf 3408159) (lf 1130538761970434152)) (node (lf 117110136316053) (lf 1744981) (lf 95668115193886) (lf 7231862345302922264590)) (node (lf 98967590576260) (lf 1594336947366314084) (lf 1130493675550572552) (lf 17180262432)) (node (lf 9002857884217955877012) (lf 17181802728) (lf 1130522264732368932) (lf 1062950674377408560))) (node (node (lf 13355835527) (lf 712775) (lf 3244337) (lf 7305649318299359805448)) (node (lf 100615985504407) (lf 12618104419557713788998) (lf 116559910174766) (lf 7305649324896429572116)) (node (lf 11745468587) (lf 15638241445) (lf 1130537656016338952) (lf 140750776483872)) (node (lf 4362543159) (lf 7986667575) (lf 140754334040102) (lf 1108015258624950320))) (node (node (lf 147337511018500) (lf 729157) (lf 3424633) (lf 8560181037701221892104)) (node (lf 31337759301641) (lf 5973401685) (lf 100067235512366) (lf 882787994900365334)) (node (lf 61026184060967) (lf 15638257831) (lf 85221681004558) (lf 7305739405685070168100)) (node (lf 1548443) (lf 7852466233) (lf 1098979474550980664) (lf 9076861034940148318264)))) (node (node (node (node (lf 4630683653) (lf 8707908146763358076998) (lf 4630683653) (lf 4630683653)) (lf 16980091053) (lf 3547567) (lf 1062958374113345606)) (node (lf 1543675923) (lf 909383) (lf 7084261376612771282968) (lf 8707754992490189996044)) (node (lf 18144022421519) (lf 1663131) (lf 7822239241346715402292) (lf 972867685371379744)) (node (lf 31339638464533) (lf 1957999) (lf 85222217744406) (lf 972868784883105830))) (node (node (node (lf 4764803079) (lf 9076897090125446414440) (lf 4764803079) (lf 4764803079)) (lf 11806208975238779568176) (lf 3195173) (lf 1130538762373087342)) (node (lf 7822230218758660702340) (lf 134704738771141) (lf 1425454) (lf 8781388847497343172622)) (node (lf 1368103) (lf 1990887) (lf 882790748243132424) (lf 1107986671322202144)) (node (lf 65424767508519) (lf 2007157) (lf 1130534359360454692) (lf 972885277557686320))) (node (node (lf 1122313) (lf 126458200121478) (lf 3457359) (lf 882780298319101960)) (node (lf 118208171532423) (lf 122610110881991) (lf 117660629778496) (lf 7305793440084505690132)) (node (lf 26941055082509) (lf 16443547845) (lf 137998104920076) (lf 1108013059601661984)) (node (lf 4362543129) (lf 135805928128694) (lf 108862053597232) (lf 9076680890955053170744))) (node (node (lf 1155205) (lf 5973254153) (lf 3391869) (lf 9076689871766028861448)) (node (lf 101715094462601) (lf 729113) (lf 105565196386356) (lf 7305649325995941199894)) (node (lf 131403384938639) (lf 16577781959) (lf 1130512367651176462) (lf 7305793448880598712356)) (node (lf 1564827) (lf 2072827) (lf 891820488761327684) (lf 8707755023276515573828))))) (node (node (node (node (node (lf 1138821) (lf 8707836088069808390212) (lf 1138821) (lf 1138821)) (lf 2056363) (lf 1153060609606975724) (lf 1062957274601717828)) (node (lf 10671480971) (lf 7047159817) (lf 3441023) (lf 8707908112678497615880)) (node (lf 119309428007061) (lf 119311374647448) (lf 117660629778496) (lf 7305793441184017317910)) (node (lf 1071961176664227982) (lf 15638249700) (lf 140754333843470) (lf 7969885242734605287460))) (node (node (node (lf 13221568645) (lf 9076861042636729712710) (lf 13221568645) (lf 13221568645)) (lf 516143) (lf 3244301) (lf 1130531064315183192)) (node (lf 46732801155093) (lf 5839167571) (lf 100065759117336) (lf 882783596853854222)) (node (lf 999903581552459926) (lf 14967038111) (lf 9298113881832055013440) (lf 1071947978161569824)) (node (lf 134702859493557) (lf 16040960233) (lf 138004279394336) (lf 8781623047872106397734))) (node (node (lf 4765048839) (lf 140750441906360) (lf 3211559) (lf 8707493781512778776584)) (node (lf 47832447049751) (lf 1098997070630109332) (lf 1753174) (lf 7969885230639977381902)) (node (lf 127005875364007) (lf 7315693637) (lf 1130522262853320712) (lf 1098986069003108384)) (node (lf 7010591510958326464662) (lf 1135041812513980628) (lf 1130511269750145062) (lf 1044943972181000240))) (node (node (lf 1006739467) (lf 4765294601) (lf 3514795) (lf 7305793433487435923464)) (node (lf 7896026202252887867526) (lf 9076798002144061571270) (lf 100066161770526) (lf 9002902902068126203924)) (node (lf 846771849111306380) (lf 7986864231) (lf 1130531059214909452) (lf 1108019656671526944)) (node (lf 101717040857240) (lf 7986913369) (lf 130852286480432) (lf 9002902921859335503928)))) (node (node (node (node (lf 80273610948740) (lf 9003074065242245660740) (lf 80273610948740) (lf 80273610948740)) (lf 4362575917) (lf 210014640652350) (lf 1130537660042870852)) (node (lf 11745353871) (lf 13624713357) (lf 86871619387416) (lf 8559964867118130970636)) (node (lf 972878684850667668) (lf 1827019) (lf 9297969755648862617644) (lf 1153030366324899862)) (node (lf 167130062790702) (lf 13429788191944845590572) (lf 828747553519894548) (lf 9002902910864219226148))) (node (node (node (lf 11074183301) (lf 9003056061838852423768) (lf 11074183301) (lf 11074183301)) (lf 12953575583) (lf 3162391) (lf 1130533264412213352)) (node (lf 117110136283283) (lf 14430134419) (lf 7084333434206809341976) (lf 140747018076174)) (node (lf 1315106070263537668) (lf 2097374) (lf 698139315229851656) (lf 108856349163552)) (node (lf 9002857885867424759972) (lf 15973843176) (lf 1130511269615927332) (lf 891813885987192880))) (node (node (lf 13355786375) (lf 14295801989) (lf 3457327) (lf 1044909887320227848)) (node (lf 87421443301523) (lf 48934106488855) (lf 117659287601196) (lf 9076861011850404134926)) (node (lf 126456052375686) (lf 15906709733) (lf 1130533257969762312) (lf 1044943972181000224)) (node (lf 9076653869361651826838) (lf 1135041811574325428) (lf 1130531060959739942) (lf 1071975465952673840))) (node (node (lf 7453250302387237781643) (lf 7047159879) (lf 3285391) (lf 9076680864566774104072)) (node (lf 31337759301653) (lf 9076798002144061472918) (lf 98967589650476) (lf 9003056024455457079316)) (node (lf 1062952877763625100) (lf 16040927463) (lf 1130538755796418572) (lf 891802890870849572)) (node (lf 1564861) (lf 7986683961) (lf 1130511270958104632) (lf 9076770962947600744504)))) (node (node (node (node (lf 4630585349) (lf 8707836089169320017990) (lf 4630585349) (lf 4630585349)) (lf 12953559221) (lf 2105537) (lf 1130522267014070342)) (node (lf 1163404) (lf 13557596300) (lf 100065759117336) (lf 828739301008605196)) (node (lf 1302683) (lf 2056403) (lf 7084369475098456277038) (lf 9076861016248450646038)) (node (lf 12282388627) (lf 2072813) (lf 1130531059751780372) (lf 8707908128071660404772))) (node (node (node (lf 1006706695) (lf 9076870059731589120088) (lf 1006706695) (lf 1006706695)) (lf 864796144030826654) (lf 3440927) (lf 140754334580840)) (node (lf 810731505810817156) (lf 64327403610133) (lf 105563719991326) (lf 7305649321597894688782)) (node (lf 125356406571173) (lf 1892581) (lf 1130494775062216712) (lf 882806686598234144)) (node (lf 9002857885867424645268) (lf 7986913395) (lf 1044925283906158628) (lf 1071957873766367280))) (node (node (lf 11208417415) (lf 15436792007) (lf 3391803) (lf 8707601867903835865096)) (node (lf 100615582834823) (lf 12618104419557713690646) (lf 117659421818926) (lf 7231952420594004721684)) (node (lf 11611234443) (lf 16443613413) (lf 140754333794312) (lf 1044953867785797664)) (node (lf 3825655833) (lf 135805189939383) (lf 101165472088112) (lf 7305793459875714990136))) (node (node (lf 11610988683) (lf 860229) (lf 3187075) (lf 8707754990291166740488)) (node (lf 18143619751945) (lf 729175) (lf 105564793733166) (lf 891795194289324054)) (node (lf 61026184060943) (lf 16577847527) (lf 1130504671069667342) (lf 7969822192339821985828)) (node (lf 2056381) (lf 7047159865) (lf 1130537659237564472) (lf 9076897063737167347768)))) (node (node (node (node (lf 4630814725) (lf 8781695123058330501190) (lf 4630814725) (lf 4630814725)) (lf 4362592287) (lf 3178761) (lf 1130533262130511942)) (node (lf 10134659219) (lf 581647) (lf 7895918115857467949080) (lf 9076770938758344933388)) (node (lf 10551816850933027127310) (lf 1126021966727823514) (lf 9297978767246163886132) (lf 1107975676205760544)) (node (lf 64325255864357) (lf 909359) (lf 891797948437413910) (lf 8707745999584586399782))) (node (node (node (lf 1543626759) (lf 9076870070726705397868) (lf 1543626759) (lf 1543626759)) (lf 106115624304824) (lf 3227941) (lf 140754334629998)) (node (lf 954862087250813060) (lf 119311307415701) (lf 1474612) (lf 9002749776382260445198)) (node (lf 1324087980348203014) (lf 1990891) (lf 1130511267736879112) (lf 140749836845088)) (node (lf 65424767508503) (lf 8389566549) (lf 1130537657895387172) (lf 1044942872669356080))) (node (node (lf 1188963496369373188) (lf 126458200121478) (lf 3359063) (lf 891787497708060680)) (node (lf 118209782210711) (lf 135804250415303) (lf 138551351017536) (lf 8560172037099036901396)) (node (lf 59926672416805) (lf 16443547813) (lf 891797947766325260) (lf 140753058463776)) (node (lf 106115288719541) (lf 1112522164304265398) (lf 138001997414448) (lf 7969885253729721565240))) (node (node (lf 1417357) (lf 7046995977) (lf 3416479) (lf 1153030365385375752)) (node (lf 119307280507017) (lf 14564384981) (lf 116560312827956) (lf 8560027923010472411158)) (node (lf 855780147877691534) (lf 16577781927) (lf 1044920335231418382) (lf 7969876235535350530084)) (node (lf 2056383) (lf 2056435) (lf 1130512371275055172) (lf 9002902928456405270596))))))
set_option maxRecDepth 524288 in
private def p13404 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ace1b0813a8b6f0d8409c4483910e209a23cc86d10211106216844088df074c0e681bb0a0905460be837b02a111a60be8478848308ac120425d86fe053209fc3b9112900fe01f813f04ba22a435b84830d69097645086bb0ee2097423286c107ca1afa231c1ef03a100fe14f803f11561e341d58790807f22ac01f4457861e0cba01fc03f027e1dac04b829f051e1e441838329057616da09fc13f0e3a1ae445482690d6d10c60268064845f0dc41c3413f9156118c37e846881930dbc1c34043845e048a01fc0e90086115c2348105021222ac3b586b50df600fc359811d08de04fc0268375029e21740dc829f0efa1b543c7809d003a068415c80c9015210ac218413f88d2042408288ab08de1bec35a86b3023a00fc074829f027e1b5238cc37110f511be3ba82610ee504fe3b4809d03761dbc064817308de04fa359c71904c21c6a22bc77908ae228435b8483914e120a22bc04f08ae1aca437c37110dd1de604b8021115e1de41a9830504a1228e1b887a48ef322bc23288ab02121de4452826b114522c60cb80a4915f22ac23186fd914e1e3237dc6fd04c21bea3c9c315052d1dfe14b8777861e0caa234c469009e115c3bb877f04ee1e4a456c32502491e36150829f0f190b0e16184589157013c12c48a9809e115a453c36f0f491ace35d871d0212119435983f30d7d229614f87888b6f16c413585b90b6e0c7a2d8c5b10b660c7a0c4c2310311228e1f9878e8087012c45184570086009c004846901fe039435e80e68d6b1adc13086b49147010c013804b04b21dae3b5878904ee1df23bbc28104ea1e02021c04b00860964032886101fa1ddc13487749117010444547798ef209ac3ba48a18d7609ac35b47718d7609dc35a471d8d720a0435d404390c2010c02582590e391dae13582610f011c7638e82690e35010e025825910c2010a23fc4830d6e0a843c6404388c611a443c846908c6228402182690ee21ae423f876a91431dbc3b486b7047605cc020818f06c61e92435c41704891af61198129864a04a2241c29f053a1af2231c4630f0e09ac3c9447f86da08ec0b9818e88f30dec0a6446988d21e1c130877e88d309d4134877c88c70a04134878888af0dcc12f43e787ca0f9a08fc115023d048608a812083db11fc0f6430b89060c2a212c47908490cd623483348617118c18541ed88ae07b2358c2ff1071101e023886a85570ffc15540a5823202920e2c3fd080d049608b81248247045c091416f80ae0712021c043008e1ac2067c0cf001d021e043800e82d705ac0f9816e913f0df412d489d809e226e1bc825a91330b7c12e489785160a6244ac37707b1224e01388608a1f0df42874891833602a2425c0591095223e02d884a911b0afc083830691170d94434488986fe0f62440c10311010ace159805e90b7016442d488786e611de027825a88d711e4235442988ee10a2442c4450319220e08288818046019243fc2bd060d21b61a985e9857e21b207dc0fb00c9063e0a0818f088b17a4222487d83e605fa43dc38706760f6243cc3750f4910be23b842e90ef0e241c840cd813a033242dc37310b521d6147831e90af0dc442b487386e61e961a9838686d70dac3d2487186d6070c0a1486f87720f62436c03104a121ae1b68142838b0dd40e2486982e60502433c00506ba0af41284865861e0a5219fc33f07490bbe0ba814085db0bb418682ee909b016c426486387720d741a0446586ba0af423a442388ca108a430c0ff10bf012c032425d86fa073e027825c839b07340fc81ce819700fc08e80ca90bb0d441c3485b85c2097242cc00501c911be225843388de10ca0dbc05504b506ce0db81f1036520e6191832a88bb016c22e450f85be095a1e7c3cf0a46085428643cf84220834107850e826b00ac09a43cb879e0cec1e547f788220cba293c3c10786149a3dcc3b907910f861d283ae87bb0f7419e83e087770c9419542ab85560eea3d9c7b90f651fbe0ab800e8f4b06f40a146598cb20fcc1f887ee8cb31fdc1fb883887cf0fa41f387ea85b70dec1a0403d807a19d40238658807b00ec01e87a48567107420f40a381460b6c15947d186f601340a645eb80ca012404b4473857611d221ec43d08f2108222ac47308a917a623b84508b3317a41f285ea8b130a1413585448a6317dc0ce85988a5f0efc27f4475804e0942098c45b0261106620c8474848f0c7414b40f781ee14c4075852e81ef03dc0788588844b109c21f40d584660352093c115044a020c08f40bf822e049a05dc0bb001202fa0d5c02506be06ac09d4245848e07bc12242e580b20b941be825e8f671f343d983ef0fa51ee63dc87b107da1f423dcc3f707d61ee20e2c1c5029d215e16f825c90ab0dd40a7400d801a0392215c4790855214e23c843c90a30dcc12d484f85be0f7a037c11b00dd21361c0825a816702b4059800e90970e0412f442788e6109a216c46f085911b6239846c88130ff4204445d8702053a20dc41b08b9117e22f848308f5118620c846088b7116c232844290930cdc1ed448d83c621120c4c1d1040206220aac15502d911c6145831e81ab045c06a812688b30d74128441d88ee111211ec48d047a107422c444f88e2113a04fc09f001d04a608b8128908f0aa4163447d88fe11f2233c48b0873119c21c448189061202422c217047d) (ReplayFast.packedGroup 6 0x64c007402b80561aea1efc33b066e0f7a2b4c46d087d1596026814a8ac70c5414a43a387420e8c1a0438b80361e421a5c34b0715157e009880e8083010443440cb808e032a077c34f01dd15661aa813a8aa319641f283ed07d61fb22a6c0330b6d15262b28563063d14f61928417065d14ae1088404851b0a3418f438b834604ba123c2b9034613fa0adc05101210256024860280bb017404a804f0a9a1eb202ec09500ba056c2a4876b00ba01c40ad85490a560e9c150855082b7026c03882930715025602e8071012a056c04d82930a79056e04a807102b6091c149883482b7153404a8071009a01242ac85690b9215ec44581730892115441a818d06b20a4c0ad81390abd15a613580948ab309ac2ee4095812a186402e854900e21564024829f0afd156612382930ad1025603883ad06260cba02ec0710232046c02e861d0af215642fe8293001e014c04a455980e2181c1d385790c2a01c42bc85e70aea181c02e85fd052621b41238035012a01442cf844d0846164c00880130ab1167e177826d0b91164e1368593101e167a2f3c26d0c4115e602e8579048e015404a45798c3a046408d857900aa003a2bcc0710c0e0e9c03882930c1609e415085788aeb15d413685dc8aeb1f5402a85750c0e01c41d382a10bcd1f563d6861d8c3a0014123802d0bfb09e413685fc8d830d34360461d800a2144303c05d00e2181c149838b0c0e01c414988108c0f017404d416580560d6c0b281388c07024c1234583804201922b4c6030c3115360028021048d11061a581a3088101c62a6858300e20a7c30e40718c0e01c42b4802d0faa013c3d647d58a9a0262303c31d0529153608c811b0faa015400780710ad2024c2a6802d04f2181a3eac0710ad2024c2a6826d0c3901c603887d490870c0c12b457f8afe09ac2bd48418fea117241fc17309d920ee0ba888505dd13d60dd84f4906b09ac13b85fc8abf0c7418983190abe05742d84247848e026a301c2610c05091e08c811b048e009c0074827833e13ba212c42500e5204613c8602856700ec15982ee8c1709e4305454383ea07f411f4225844a01ca29ec54304ca14f21c5c28504ee14f216dc38b05b506f60de84fa887b10f402f480f807203b402f461584da0a0c30a47f5887e11540c64445870206da066c03901da03320a0c17506d200ec0c6844502811f5618e82988f5b046408d800e87270e4c1ca834081bf08cc19380df017d0f3619e833707991a3611980db0245061e13082790cc5060e0c381fb0305102e205841903b21a3220ac32306060caa1eac219082a090a063c22907aa031a206c22908191e6e1ad813887f70fec20c840a818f031c207846702411e3e02b814a826f0d6c09b478d86460cba3bcc06301350e6611086ce843b08a4367407b843a0e6203bc07b00ed00de01b81cc80ef01dc0074777861e0a623b0c35904a11c5e15680a4873310441cc46fb88220cc2367c3d108151a361e183fa8907018404844798eee0a62234c04901210e661cc8408846b0e6c03f816c81ab0c9406a408f846a023a08fc467023d10be1cf840c880b0c841df840488331064243442984460f4c205432d86460cb2047c08f02510cb617f832c845708ac0ef8844883f0b041e542c380b209620a8c355029b009409c40ef86a20d4c407409f80a2027a065c36d028103260298150802f005c37d82c3010b015444d403780a611a200bc6fb01de1a34064881104fe20ec1b78267104e095c165827d106a216c38b814d0f5a1b3c01b8017083e10a4217876101e204740658003010a05cc3ea401781922044077868d04ce209c13e883504fe20ec42d8717002e1b3c01b848281930324077868d08f220d4436878c88f303243bc847910751de607782870d191bce015813881931bcc064877881f30d843c740c981de1a3406480f904da209a064c0ef0d1a1fd43cd80130d9e00dc3c8884106a203223fac3550193032437d47918696068c02f843d025d1df6017877c8dab002c05b445d868a1b520a6c6fb029a20ec1d58842829b053422e8791104d053637d837b029a05143c8825b104d053637d837b01de1a340a6805b04e6209a3c8c0ef04e61a323c7c03304a1120e241805e8f1b0a1441d42dd85ba0b6418f46fb8df61de641d80ef050a1a32220c441025d1bee3bc82c38df6209a018c031058511e6077868d050609e423c883485df0da417747798ed61de4367477d86aa06a60d4813a8ee3067c3b84779854220fa3b9c05910a11dc61a5812e8ed70dcc0db4441888202a2216c42d08951da61b9838681f303bc34680ed01f21c5c42d88348e3b0dd41c3471b80b6214237dc0ef04da1a32241c0f10ec103be24186fb0e36209c027802101dd1c6e37d8093053e1b3a077c0ef0fea1bf608480648df7120c07787f502120a6c01385ea81df120c0e987d501de0a6c010809310c21b3c456876110d61c5c11d811d09d103be37d81d309060d4c436887908ea224c37987ad039a0c1438b80ef0376129a37dc83b09060fcc420846504ee204236ac01902ba04b2360c01d033a04ba0a1c0450376050a0aac21b02a91afe03f829a8d770d5409c4483906a120c35d8269104d1aee024889b10a20eba241c6cf0d7620ec14f84828d770a0441a46b9861a0caa35bc0fd10bd0d96020817306ca063a35ac02502d5)) (q (ReplayFast.packedGroup 6 0x7fc10183530c2609f431688570272072a02fc05b05a210041ff805f0c6e0dd4065834080bf0b44139855680b706e42fd82350b860b442ab801503fe080c2ea81c9038e0b943128407088e214c3b882710c8618b420f82e3025e21bc1a2863680af17ec11a85c305a2155c00a81ff0406017c0dc805700b617540e380e100b21894203844710a61dc413886430c5a21bc20f860b0c6d016e02f82d10aae10041ff805b029218941a080f504e618da07ac2d101970d4c133405783fe080c0e480570395017e2fd8311062e017c02d80570c4a1694065864505e206fc169850481970ffc1bf405f80be1914065859f0c49032e2ea836d00be19142fd82350b860b442ab801507fe09c431680f50c861dc421d841d0196050c2d2805105c6161c1f1817906ee18fa07ac867024a184c13f863680bf175401a85fb046a170c1688557002a0dac22388530ee2190c02f805909ea189202fc5fb046a170c1688557002a175401a836b089a108c2d280f500bd13d62ab827104ce219c31642d18bf6081c0ff82030bda0b44024804d0096161c0bf85d50b4a071c0b984f485a317ec168856d0bf217cc11a81f707fa080c18b82170c8606bc2ff887911061404164852e8bff0ffc0ff82030392071c1b88834842f08d41ff81f707fa080c10b45f9846a170c1ff83fd0336067c30a86428be715b4168823503ee0ffc1fe82030be6085e1a882170c2917ce09286450bf60fa432144fb89f6075427e42c18f720b040d6441f846a170c1fe819b033e0674321841f0b3515b631b82d10ada226431285f308ca099430945f38c6e17ec1f9864285a30b442ea884d0c5a189420083ff04de098c31b861306ea174e1a9834085a318b42e985f303fe080c09e81c70b3e169409e862d0bf60c4418b864505d60b4423745d38c5a17ec2fc82e50ba517e631685f384d218922e9c3ef0c8907ce10081f3035912960ae8840878b01e41e241db83b612a40ec84a483b7076c0ee84fc814f029c25f446780122162093c42f08ce049a205c3d10815174613c82610c9915ee04086c10af5116e103845a8ae309ac1428666842f17e40d641df842e077a22dc23502d109062b8879c83bf077c12043918f921dbc0b18698871f08ec3dd434786921e4a00fc347003e057c1c787928263007c098424b842e090a00ec01d069a116c125433380820ccc1c840a7814e1312167c04d11010b3616686f705a21d4a166c2cf059a1be22e2c7e107de208a2d1c07f0a9906ae2fd83f70c6d00be0d5802e8b0b0a742a9456f86220caa2b6c8110c6d00be01782c686f715b41f2856e83530dec2b2402f805e06a22bbc63707ca190a11ac20703ee08d418d8165852e059414a45458aee151414186168aef09b413485468ae7211c2a545718bfe1514132853e8a3307fc10181d10a32168c15185708a3314642b985770c36161228cc5f30b8a174c2e882d3037e05dc28c45f3854617cc31e861b85a611ba26cc61b04c218120ddc23b03761362434c28104d2186a11ac2350a9918ee31e83e50c75213e1ff837d109d02e620083ff0171216e1ff888890ab0ffc42a459f87fe167a42ac37d05be0f62424c3e5002d211e136861a908b0f44322483585c60f6230ec40107fe18721e3c2bd078d17fe139827f0bfd099e30982670aad180641a85470c2e099c3004835906a14fc13885fe906b098c13e8544824b0ffc0924641850209dc30045f985820f1a2fbc5f70bf20fcc32045f787da17da2f7c3ed0bdd20462fd83ed0c890b0e17082c2901f09ac13b85fe86f30de41d247ed866e0f622fbc3e50bed1e7630d860504ce152a3c9c15f02591b163c982c88b93089c093839f08721722303c39b076104c61a6813081f7012c01180fa826304c412544138016181a10cc2ff108d034e10c841301a51b0e1b982568d67076409b46978452048228bc3d105ad10be113842e8697006c1a5446f818211ba205c2210815088e111851682730b8409c4569835e00c40d642ab85561b0c36681750d890aae35986970f39097e0f781ca83270afc14a413980b2097a05cc3810681028605080b8815f00240c980af027106560ca82aa86d305d41b4438f8ad20e3a3eac0f905351e9e1c083928f230d441aa81ae86d30da40c744e986a6094226dc3d309b50f1603e800e85570f1415542b181a20ac211ec23d09d11db6107821109a11cc625381d509511c9e0c980ab01491c8602780988d8305dc0b987268d6705dc0b987a68d2f05e43e744e5867a0cdc1e344e38316128a11ec4e50316138a09bc221047a1b3a09ac54d026e04d414d445b88b61b0232cc3370cb10cfe19e833e85630ac4052465986720e92310c197039518761b983408277009409d40b7804602da1e4c3370791186601986b28c2b0d441e4460b868a04ba303c0050171180e09c8025035917f61aa835103651036026885486bf1ed43b681630d2d047e2068229023d04e60d6835f0271036e06d80d9001d0dee0c2817f029f0dec0a743b9877221241e345e7855e0c7a202c47b08090d7e0d6835f0361177610a84048b93122c20745b7804602e22cfc37d07b50dfe1bf83da8b270124026817e8aff06440e3457b8e421a940bc873081c7012c071412586e20f6a073c04b01cd037606e812488130e6c0b540d3872e1022067c0d3019d15e61e381b28aeb) (q (ReplayFast.packedGroup 6 0x19202fc84d070a03d4013804d03fe080c03a889300ca072c181885a80af09740e5814a8047038402d8057046a081c18d83ff03ee0ff401180cb0c2a017c1d68169024a02e40a1814910da0a520a1c235040e07dc0b484ef04f209b40a1815f0b5e21cc2d941438c1221cc30f41258a7209e413685db10e6177a05cc2350a7614d40d588270aa9017e02b80b906a60d3c1d5805f0bc20a0c29c405f8c02213402f40cb846a07dc10181af0f22085c05cc61d0a89008e070805b046a07dc1018023035e085c2b7402380ae016c070802303ee08d410380b90ade0eb40b488610042050c26540b98ade07fc1fe83ff00ae185402d802303ee08fc0b1812506a6009c128887904320c141d588a90172081c0ff81810bfe019406580490a3213ec2ec4125824a015a0b1c86d0249008e1ff83fd033618540a480230ade041436a8883029308d40a485ad0b7e06842c641498a62067c0d18590828708d40a185a90aba058c2f240e180b603840a4860481c308d42f881f7040605bc2b480e082df08d42dc819f033a18cc01885968293052412480f48293052411a85b90be2178c0fb81ff040605fc0b7819d0b2e03ec2d0884d0b4e08fc2e781c7037505fe02782350be2178c0fb81ff040606b401180fb00ca1684246884d0b4e173c2bf81ba82df0ffc0ff8203109a05fc2e785f103fe080c31a81c90379052611a85b90be207dc101854b002a06e40d78633033e1dc421d841d02de0384426824081c3178c11a85b9029213bc0af815d01c105be2a585f10b9e00ec1b58635035205ba0dcc54b050609e431381670c0906a61ff81ff040605fe172837d038e0f6a070c567052618ba03ac04d040e07fc0d4405b80b601d42f1807500b603820b3c3ff07fa0d741e340e181c20a1414082770a7217842ed885508ca166207ac80f09b103862f1826b0bbd01d602d8057062203d40b3802701c20a4c1d48075009a091a03ac31b06220c5c03a856702fe0a042a4885508ca0dea03ac23506360c4418b81bf037200640ae80750b9e05d441d818d00021094229407582ba006422e843f084e01d20dfc631050209ac315862310aa119431d417f8ace09ac2b040e180b603d40b38267037e013c026827f040e07fc024817f0622012c0a48317058209f417484ed01c205cc2be42c180c2081c02681ff009205fc0258027046a10040fb820310ce0ebc1d2833706ee09440e882bf036a079a133c0f504ce059a13fc5cf04d6172a13ec15f10d218a2133c0270636080c18b86b7110202941e28298848f0194084832a837f08d418d8311062e06e62dc826b0b620a042da885508ca17041f285be82cf016c0b3816f8b1215ca0b3c0f500b6015c11a816702de06ac14285b902be18ba0d5c2350a6a057c2a7416f82ce05bc04283ae82df05bc0a48285109a14b410381ff02fe20fc29b4179810a02620b7c167046a10042dc862f0a960d2400a812d087e11b422a818d02e221dc1bc8630828708d40b781430b7505be0af815d0ad5059e0a483ff05260ea43d38167040e07fc0c0816f050a14da0b7c23502de05e4142853482f30574142852882df13b414281750aa5059e11a85b90a96159c31885cf02ba05020a4c235040e07dc0b3829308b503d602d81490c0a03d402b831b04f2152c1d4816f01260a5a0b7c631054216020a4c27702920ff44078641009e215430883e50c1e096c45582ff09c90526142853e80b7015c200831b07fe016c1ba8341075a0d4c14a414382c2156a02dc0570286016a02fc05f04ea09e42a3414390e604961d680f586360a5202fc2350b8e182429f85af0c1a057c0a0405b80ae017c06580f50756049402d8109046a07dc0ff820310da119444981b503a2079a092c26d0b0903d602b805f01960c5c18882e7046a081c0fb81ff07560eb40c08169024a03d413485cc824b09a42f040f581c203d40ba825509f103d611a85bd02be18e2070c25509e5032e2e582350b66081c0fb81ff0bbe0eac1d681810c4605a430f817502be13b202fc31b06e20eb43d2829480b7098414e860c80af017c31b805b0c4a015c1b880ca80af016c3128311062e015c17382f1024a224c07a405780b6189402f863701c2191402b81ff04060f4c28281d106ea032e3d2812480af017c31b805b0c4a015c0b785d507a6101c2238853019609a431640cb80b6189402b81010196049613086128197015c11a80cb0b8503d6136855681c3017c31b82cb01722112065c87f111a190c1a5859a81730ffc1b883d880bf016c135862480b702e402d88730c6d016e05c805f0c5a016c3228385050a155c23285768173184c05c82770c6d02e630980b904f2155a05cc3730c26017c31682350b8607dc1018317009e220c42e859b036a190c164824680bf016c188831705e6017c30980b905d609ec13e86371152155a05cc05b0c8a0fac3b9863680bf016c02f83730172191202fc05b0c8a017c05cc3eb0c6d017e20083ff0ba5016e02d863710aa18b41be889f08020ffc02783410aae0d4c13e861280b70df402d84770aad016e42a82870c59015e02b85fb00b6049432283e907de190c10b862c80b717ec11a83ff03ee0ff4101863703560fcc408862d0c860f6c1dc83370581015e02d805f0c4a223c02b86370356204416f862c80af016c02f862501720e0402b82d10aae) (ReplayFast.packedGroup 6 0x12fc259821f078207641e881c080f701ec0a584ca80f701ec0a584cf03b208841e884d10782070617b83fa80f701ec37d8305099613340d584ce82df07040b785510fe20fbc41e41c1877a0f9c2a8883107ea1fca0dfc1bf0a120f0427f41bf877e0f0c28041bd8d720b1a09bc211005e04dc0ea851c8377079c12241b986ea07320d8c3cd10b906be0f8825e818f123c24b80c70925049e093849c8087022c021804b013104d61e884da819f0e6c0a1813500fe055414c80cf012e026c1458482835b0cdc19c83e082ab0e6c0a1813500fe05520d5c2f5081504d60a581348227201c37582b9106500a60148112815b0344056409f8316027a088c4bd031612ea007c06f022202341e28779001d06a615d828c832f13040ea84c282b30f7c1174147828e0472037c15901120a2c03c806e831309b440a411587060e4a088c099012e01841e240b180c602c2014c0290221020e08a842f090a1224245844f0872020a0bdc5eb013505b604b8469013505a619e83c881530f44054415b878a026a0abc07f07361f540a140cf80fe086c1cd80ce80d30e24034414b80fe0e6c0a5814282a7017c05683c482670344310404586420112091c1f108c50036028800d02b5015e02b81c6819f05ac0b6813303f6055c06780bf02460c3404580ab02d1020e1148153073e020c0f6818902f5042e301810a815b065c0568716827b04f41e241a1878a067e14d8299049e0a2c00740b180c2003a055c0ab0162003a022c2a7008901de03b86b5013506260e0869683030f7400183d10935049e09384ae82ff096c0db872082fb0224046800e82ef07ac0ed873e82e308e40ed401b803611020a2c76d028a0f3a0b7c551105d00e601c80ed0715059e0a3816682d3080405287ee82cf0f5c0e641458426137a09ec1190bcd04e62938523077e1482094c1d70a0504760c881d081f708841138222817b002c00280bc81b705140c440a987a61492034c87708da0cd201dc233007601a409440878116021a039c08b0d19019e20b833080b300b422c4053823a0a92022c30b080901060c886f3036900ee19280db017d00d6022887080630c943fb402f8a5611ec2408398800700bc3ae800304ee1d22017c02f0e3e0d5401887690ea500be01a802f009a00c442887528063000c020402f8ca201cc001c03b0eba05fc3998053005e00ec3ae886d0eb200c432880fb059a0bb437c80030e3e1df409e873c80a700c4328888700761d72018c02f00761d7443680530e3e1df43ac873d00620fd43b3405380761d7402987530e3600d2029c02f00761d7443682710eb100ee01780310ece0fcc01780310ece00ec38f80f9057e014a01dc73d0076194409c872904e602a2029c3f10eb100ee01782cf006b04e4394402f805e1cca019c109086100be0178753006a05ba017c06700b21c7c1b080530d5a00d43ae8475006622ac3ac82a9005e059a019c36108ea0124019803b00c9019e01a875d050a194202cc0530d5a00d400187290eba111402c405380a61c7c0018729006a1d74369801b02fa05c40bb876300ce005c3e88651006a1d74029871f0da6006c1a384430846000c394855f04e60a1c37c81690ea5019e029871f006a1d741a282930d22019c0ae812c82fb060400b829302f906061a3815f0fe902a6426875280a70204029405984d61d4a01ac6d30e6600d43a988870ca2004c38d872900061c7c019885101f2016415a86f901da02742af8421085622442ac4035806a0a7c35640538b46025a01ac6d30302014402480530df2194439481390e3e1ccc009809d01da00d400280f9056a1e942ac836f03361d8c054842d05dd06064288753114e0a743b1417f90f21ca209cc0030e6500ee18080548007000c3a9803b0ca2221c3ae81390d5a02143b18175012605f62528690827300ec32880030ea604e43a488870eba05cc44584a508921a4422a8293031a057c00b4139807619440018753009e09dc428875c807700ec039c2790e9100ee01d80030ea601cc3ae813905de222c3b180850d5904e600a844710a611741a386910526005a039c07305061d62039c0030ea60d4c1b980150bd204e436986f90abe03b421082b310a61d8c1a383a7002d000e001826d0ca1000e001804184c21d22001c16f06da009c1a98251056a09a43ac846510da1d9c369801b069610ec21f841d084e0104356809300921a440ae807300061104074806482df09ac3ae416990960b843ac416787ee1cf20b1c351069e07120a5c6190535052624884b30256130a09dc355027504f609e846e828701fc204412d8032089409640f58af603d2092c1d5026d03d635186ab02ea1a92070c3050775031e1cf8083018d035e15d887481971dec3da815d0d3502e60c881e10361027e10686b2805301a4014809e80ab015412c405f81a2035c1e2405b80b61b3414f881880b70a7415086c68047016c011856f00be02e416180b903fe080c0e3884f0196059c07082770c21038613b81670bdd032e05c81ff0406071c42785f68173080c2c4838501ea11941ff81ff1126071c2fb83db07ba0cdc358847480eb037c183405f80be016c011856f00ea0e1442680f5004e01340ff820300ca013407f805680eb008c426858880bf008c426858900b615bc0118385109a03d4013804d00be05f41d78761060a)))) (q (q (ReplayFast.packedGroup 6 0x18c030838510d602b4274835300fe01e41e2815301c210341de8183070e1bec0b480af041603040418111032e1ec2041c0fb03de020a060c197064609640598111044902d613481d081670bdc28340ad86620cac1d6886481130cc41958089075a2194056832b06460cc4040808900d60eac014806104b221e40678183016604443e740b3822208ca056c08906620cac187832506460204035886b075a1bec1d5802900c2018c26f80cf052a040c27488791146054c0c180a901060bdc41b408980c20cac1918259043e0cac191808900c6018412c821b04a2079c035845902dd0226040808900f20e84030832b0646096419883a900d60204014820d061e0c3405880b3015a0a5412680fd029e0e8c11a8195026a00bc3d9883106ca1ea2044c06106560c8c12c808100d60cfc44a8079016202b411a8135106209ac40d408186620184195832304b2022405a8081043d02d60b2833081130ea43bb4081873a0ebc1c68237012e05540448331082e0cac191808109ba08842694081812e0cac11486fb036a0204191830d005e02d408682c70182033c1de8121037610d421c847d0916100c367850a846f0cac04b815501120c941cf84b4843f087c140826b1031087e4168269103d06d603181b482ab0cc4195815502cb0eb43bb41558662105c1958061064a025c04880b106460964187806b00c606d40aa80ad02ca051411a83dd0f66087c11d84f101521e540ae869e846b0f7414082690b89086e0b582f705f613820b5c16b0ff209ac402416b84c209dc40a416182d605820e8c2750fad043e0e8821a821b0434087416582ca09a4140874e846709a43e541a983521d82116c255093508ae115827904ee1a22115c80d050a19ba113c709101a0b4c3fd422584d21eba111c4e9037b009c0de422185ee09541e8839f0b92014e114840f090e1224230841b05aa0b5c184805281cf081c3b580e683730e1c11781b8843f1fac13587de843b19fc1038285104a06f4274421b82d612ea00ac015087a0d1a10cc33702fd085e3e082610f95085610a826104da19aa10ac7fd04f219da095c4dd025612e2065c0cb03d5084e109827904ee1992109c661050a1f62107c68304da205a041c52509d61444041851a840f081c130826d0ce1081e33f82791005080e13c868683df0f44367841907f1074e13c8283100d03662fe81b309ca0e1a06ac0d50ffe09b433640d584f2081a05fc325065608cc03980d5017e0c1c06c81a08377083c25d4191824a0242085c37302fd034e069874304c21d3a069c27704d61d02068c73b04ee1cda02bc0ab00ae034402f80b10135015e0f08191021607bc02b40c78406126c06984ad07a2105c19882f310d6074c0dd82290a7a0fec1e0849503be031a101c53d091d076610181d904ca09ec3e2421183de21f2106c20d050209a4364420d8d8e09ac36542098cde098433e420784c219ea0f2c2610d4d069644c81a4821b01ac08641a784d20a0c32f41a5911e0732002c00504a10596358875700aa09ac3a640559156015404c41158e9609dc13081150ebd027e150829d013e1a5a0a2c54d02c9045636187548207085425d40fd858a0b1c1bb8862810f0c0c017406b80d60424033406b810e03f4084806300c20cac1868323066222ac03584b7005e078439383dd01620f140378897036a15941d483ad032a0452035c10906560c8c1898311061a018403180fd02061bec067820701620f140378897036a0e341638097077a01ac0d281e1005e051426f840308f6120410e842f0a3506960f28237034a069c10441b5836a1dfa103c72711620792101c7bf0f8e098c3e641d98f7a09bc3dd40878206042407e8325017e07e44568063010e1ae4052419983320ac20bbc0e902ed02de00580b6831b057c1a48173031a114c228846b083a0cca073c1c7010a0eca025c04b03b1039602580e70d7a0392005c00900160192100c3cd04b507fe39d826b0e7107ee2e881ca83ef0d6423a41cb8c9609b43a041bb882e06ea0b0c4bb0722058434a815f0d3905860ae81610f1504a60948730830f061c330826d0fad052e0a582508057168c01581c6830b061437282610dbd061613582770db903760f7818481170c9c04580dc8393105c0f64189839206240e5867283db0914116824303e206ec197800f06620c340808107014906ee0ea822d0375079e19d87ec83ab08b41ea84c9082e08ac25f8331011e21ac3c681d483b3119c03241d583aa12ca0ebc16910b907561e082f303a608a41fd83d1098d074603d835e8397072413586808393062414082690ce906261428283031106d63b084788253077409440cb836a06440f440bb8176032a0e3c1c704ee15c20e3c1c704f2098433a41c78cd209b43fd41c5810e22b20e0c02f027106ee12581ba837b00b404d41ab864a0cba014c0930051062e1e882a70bba117c16a40f781ee162c29980ed0b39052e1a983590769051e272885c826f01fc1cd829a82670adc00d412584620f5c0a340e1860a02cc0de40cb83d6076c05381490da1027e21b84610a2d01ee065815f02c21a4a018c2310266003a017c4c7029601ec01780e1011e027c0d584d4805f052c03d808f01aa083c0708031024a04dc017818b0a25049628a851f031604920a5c4bf029606ac0e083050989070637d84c88297) (q (ReplayFast.packedGroup 6 0x21ac02d8357075e04fc113850680b70cec435880b00b60d6c1d783b5112a10440d780b90271016e3c081b3006901663ec826b0fad0116040823b04d61f6200ec00510d6006c1828223003a041407f81b906a217f41aa801f010e00e609c86e30f0a1f6c01ac19d09f9007e2088162803b0c14111801b06061b0c0e58013000a061c11d800f90d6130a002c10901360c1403e8005001e105c0a5400f800a042404c841701cd0016084809b00fa01fc182800501f21e6c0074005800a042404d8293060600743618034803b042400bc30301110016181800f000a00bc26140058212026c03e830504a20164274810702020c0c0f083df000a04d405687150de220f434480390f31003e084809b00fe04041828303052a158c22b8055038e004c00b81e10e4e003c0888719015201aa00dc305060609241308279003a015414d86bf0ac6007c08481010026006c39381e3001e00ac088805309e1007e124801d052a115c144829b00fa01e42b186bf06060c1402a827904c2016c00881c70026193400d86630756066c11d867907120114435801e808b092435d81c6803f150432a80530262007c28881030089016e181810501fe02c4052872703e207e4017823f098500761818055003a09240e38035875a081a00ec10504920c0c02a806301fe042413b826105e60e5c1ca839b10d61e6c01a87c70e9e06143f087890476007426f84f10316141a01ac305060606e40a3822f01b200bc0e080a91051006e181808904c20c0c00b86c30439006600b8207002e05e41d8401781321dac1118411079606fc06a40138026098413c865e8027197413687ba8023004c0088215002e13a401680f9003209b40b0401780220854009807100b6006c30f8016803709b400c4017802e003200cc0130022085403886770a9e09a41078017001a088a00bc3290446035c04d40138022004c33b826b0d0d004e142826d1039004600980c10021004e1b981b70131004600c80e101ba004c00d884d0f5601c404e80cf0586143c3888017038600d4223844b10a610cc07682cb06460b6417f80cd10ea03e437686a10f2e17a40088343066e04bc12d819b017903b604e850f002e21343d582c30e2200d42268423000a0afc2af86ec813b0a0c415401b90e6004e426801901ba20243cf87730e1603c4370801301da02743b4834306a20d5407787830346006c0978133022610ec287841d006a005a078c01910120dcc42886c301ba074c42182ff08250386317860906a6187206ec0190cd621cc3434019850a19ac00c82810d05006606e82ff01f2195c1a282e10c920b7c00b82d90646153c03888750c8e213400c865b006a111c429812f03360f9434588670401037600282bd0d16143c424400584b2001412b40cf86060c144218259000b0cdc00240c584d62002056c26b050a19f204fc329001901ae104827904da2002029c65f0cee057c32a402980a620e404f802905fa02b2029c09f107222ac035802700520374049829300a6205c21885a30189014e029805b10720cc41dd80e1082e033a029c0dd00d60a4c04f88391156016c01483af045a014a070c26b0ead014e1ce83bb0e9a126c1e88053091d037604f806b004e00a42f5406783d604740f4405b81ba019c04f80e101f603c441c88a90052016c24940fb813e00a4035802708620aac1dd883901ea02b417c812a81e301ac04f8029004e10c40c180e181260cc41d6847881bb0eac19840c58d8e1f143c3818d0f45016e02d84d6816f04641568874813f01ac198809b013e06241a983ab016e0314136881901ba1c743d140dd80d60a4c40b87c50282057c2d18786818b1a1414e8672816f01ac04d809f034e01fc149828304d219dc25d815f0b461952056c2f7093501ae056806b013f0cac191805480971d143a082a30d4d010637b82610de9003619684c7065a0cc41828041018e095402580c3065a0cc402a830503560104006870e80970cc412a832d060a06ac020800d018e0154025870f018a03c4075867f0dd202dc0ef84e680830cb402080dc80970cb40254041865a06ac020809f0256012a04fc041065a06ac02580cf013d0106198832d00820c1424c40dd808206ac25b409f86620bcc06183d1013e014a067c2550255012e0208055065e04543aa826d04d6194c3af88790e56011c1b688790e561cd41b4818f0eca05cc1d386af01261dda020c331060a06ac02a8239019e04543aa82bf057a06f4136826b0ca61d7c43c835301ba077439f86fd0f4a228c025817703d201241b78123012e181c02040dd84aa0a7c14e811f093d033e11c8331060a06ac0a4400d83da00340258098818309dc10140b5855a0c1a03bc00900ed02ae0558746816702cc13b8261104102ce3ff826b101502be3df826b0f7502ae13b875a811301540e340838e0e09ac3844081871e1f5a02dc2f900b501ae0b5828104d209d43fd4057823611c2014c06106560c8c12c8083010202241ce802900ae05ac035886b0165015e14983ae8053020c044839d00d60204014806106560c8c12c830d00c600bc05785a300ae01fc03c83c50aea02ac393860303e6017c06e878e815f034c0b581d9047602d202bc089073a01ac040802903060cac191802f0106018403f807900ae0f7408887b2810702241ce806b010200a41958323064a) (ReplayFast.packedGroup 6 0x4c06f801102520342000c029002e003400780130012000c000800b082e052400a80df025209dc382400b8052003400480f301d6002c02788830046105c00a402384ee1b5a00ac029000600440a4400b81d600a4001800b000a00242db8184800300a400b800f0012000c00a802b0e121c0c44e801f007e213438980930dfe1c04347834d02ba04b4000883a802b000c00b800b001a00a4002800901e603ac00a8417002207ac0f485b70052008c00780130012000c0168595003e013c16e806d032206da00ac0150db6013c44140178012071c04c8085013600a400983af071a017414880168013000c2488029006600d401181bd063206a402383af006606f40018029057600d4050800908e60d8419c833708ca0cbc0178047074a1fdc20b8027036600c2019c0290046002401a81bd008e000c0208307006605ec1478875027a07f41028592801300d41978023005e011c001809b0012105c01b8875022e052201bc04701360a4c00183af013206f401482bb007200dc0be8658806b00a40018323013e00d2017c029005e086401b40478082088a006c78d00060032022c1e50d51010e12980d307560984025400d801a00d2019c1f7035a11d2016c02d01a5009e013800b005200ec019817d000a219c10885b701f2032a020c005005100fe0278025007500f620a823100cd004e00180128077000c0324039855e02d201ac307005100c60df80a70dde09ac3734003800600a2016c02b01d60612004c00904da0a143a7402b810609dc130870c802f008c16e4013800a0c1a007c00f1126001404d802d04a20cec0518099004601443d68875065200b40a5400f801e03fc42f8021000e002c00b80e3002607540b6401381fe005c1618012802f03fc16180050a7a0c1c06f80188023001403a81e8801f0b0c0e340098c9e09ac3264005800a025c04c8021060a002c17f80e5038a00440a4830505fe00bc002809f012e01fc011800901ae005c00880990042002c07281c500ca0034069801b03020eac38c80db001e049a00bc011012e0264010800b01ca0714032804d001a005c1d581830292010407a801b047a030c27c401d8e460984392401b8e5e09843964017812e0264010800b01ca071400880138292034a008c417001900260028097060a01fc00681f5063a01740a2838d052a064c15e8011082e032a002c02f060a0bfc00281f502320c7402e8095071a026c14a8193034201fc01582bd0022014406580f7018d00160068417000a00bc006809f060a1fdc0048093009205ec0cf8883037a0e341d6839b01a61b141de8149011e005c08884df0206100c23d8481085e13da007c4e3094100260028023013e026c0ad808d01ae00bc04d807f00fa0c1417f81c70e3201ac00981fb02220072002c02f001a008c04f830505fe0ad4004800b055a05ec18f807f005602dc14881c7082e1c6403581fb003a001413c801b0336003a00ec0a9007600741e884b0805f0bfc02a401f8132025c0278582803b0f44095401b84c2014c0988654803307a40948014802f02bc13082770f8d004604f8017049e0afc15d82bd060a008c0bd85a310ea01fc0d9805d03b6163c2eb85f50b5600440d1815f0a19005e127809f05760c142a181c9004621d402b816d0136010c0324011828608e418281eb05fe003c00881bd00aa005602c826104ee1f82008c30505fe08e4008800b10be01540e2814903fd004600683290046084c04d8099057621d405b817d0222175a007c0230472000c0f58171001e21b4111861910e60af415d800d02860ca41d683ab0022005414e87b6802b18640b8823903d612ec03d887500e2057c2d540118f5e1dd43f186d90fce057c0d184ee801f000c0b8823903d6003c09d801105fe003436183ad0756104438c801704c2075c00a4017800a1f7200ac7d70fd21ebc3f287750fce1f8c1b3834d076e057c03440118472000c0f58171001e0c1c0d883230fee221c0088261037e1f9a008c1bf0fb5003e0c386c306e60bfc1c3834f0031001600183070d8600341d683ab026a00140078741053a1d12007c00f042e0a743dd400f801e023c039806500ee0442007c2390291001611c800d075a1b0c0e580bf0291000e18183050036001400b800f0d860044082840d02b204d411187dd002a1f0c11d8002802b21ac00a836306de0dc440988010f42011c3e18175031d00561c3885d06aa007c2fe8038802300144358303001e1b0c1828223002e006c0e58013030e08ec05483dd00d5003e0028305060600440828063002a03e422c81b3005e003a00ac30300aa0014435801700360c0c05780d3008a0f7405480c5101900461818305002e026407483dd003a03e40de8761075e004404280c9026a02b43cc803d0fa60054344401d87ba04d41154017803a001400d8305060600c401b8017020a03fc0d280af01a601640c2804506060c1401b801701fe041401a830d065222c41da83b3016200fc16d8895039900fe037833e806b00dc3fb886b026e053401a8297062a0a2c45880b0806b018404983c5007e06642bc8034806f06f41284031803a00141818031013602640f3808906b2017c01b83ae80630ce419b801d000a006c1828303020a03fc0e7805b06b20ebc1d281e70061016e0c280af01a6011402c805b04d60fb40f3880080b7))) (q (ReplayFast.packedGroup 3 0xa4000800b001a105c1d680130006037c0458011025200ec0128021021d002e0048007040e001c00481fb0016105c0018148801700a420b80130012000c06f80110252061a003c10b000300a400980090006003420b8007000205fc00c80df029100060008003001200a40098017001a105c01a87f7001e001427284ab095a12a429583bf08f602cc2408899109a10bc21484a3094e00f40b34007801200a40018001002e00d43fb800501a611dc27284ab095a0efc0554001802e0034004800101a6013c01d8007082e0024069825b0006007c014800f0026001400580910176049409481e901a1002e00480030052) (q (ReplayFast.packedGroup 1 0x55c0a840038002001c00580110126003401080030862003c20b83ad075600240a4801b003a0114021847f031a1d42008c001001a0eb4004829a801f) (ReplayFast.packedGroup 0 0x520004002800b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13404 : (runProg 6 (evenMask 217) (s13404,get4 s13404 0) p13404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u36 := (R (R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84) u100 100)
  have u39 := (R (R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84) u103 103)
  have u38 := (R u40 (R u39 (R u36 Z2031 36) 39) 40)
  have u48 := (R u40 (R u39 (R u36 Z2035 36) 39) 40)
  have u56 := (R u40 (R u39 (R u36 Z2036 36) 39) 40)
  have u8 := (R u40 (R u39 (R u36 Z2037 36) 39) 40)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u72 := (R (R (R (R (R Z4752 u8 8) u14 14) u20 20) u78 78) u84 84)
  have u102 := (R (R (R (R (R Z5079 u14 14) u20 20) u38 38) u78 78) u84 84)
  have u112 := (R (R (R (R (R Z5083 u14 14) u20 20) u48 48) u78 78) u84 84)
  have u120 := (R (R (R (R (R Z5084 u14 14) u20 20) u56 56) u78 78) u84 84)
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have good : Claims4 f s13404 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z7739,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u93 Z1493 93),(R u109 (R u93 Z3151 93) 109),Z6544⟩,⟨Z300,(R u40 (R u36 Z1835 36) 40),Z3880,Z6863⟩,⟨Z601,Z2272,(R (R Z5350 u20 20) u84 84),Z7326⟩,⟨(R Z1196 u88 88),(R u113 Z2617 113),Z6148,Z7525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7784,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u63 (R u29 Z1557 29) 63),Z3352,Z6586⟩,⟨(R u65 Z441 65),(R u40 (R u39 Z1987 39) 40),(R (R Z4937 u20 20) u84 84),Z7022⟩,⟨(R Z750 u47 47),(R u45 Z2335 45),Z5601,(R (R Z7411 u80 80) u88 88)⟩,⟨Z1323,(R u120 Z2817 120),Z6272,Z7595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7846,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1654 u88 88),Z3493,Z6704⟩,⟨Z512,Z2178,(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84),Z7093⟩,⟨(R (R Z959 u17 17) u20 20),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5993,(R Z7444 u80 80)⟩,⟨Z1374,(R u60 Z2959 60),Z6396,(R Z7648 u88 88)⟩⟩,⟨⟨(R u72 Z172 72),(R u40 (R u36 Z1819 36) 40),Z3719,Z6829⟩,⟨Z558,Z2224,(R (R Z5172 u14 14) u78 78),Z7252⟩,⟨Z1111,(R u113 Z2558 113),Z6068,(R Z7481 u80 80)⟩,⟨Z1442,(R (R Z3050 u124 124) u127 127),(R Z6468 u88 88),Z7699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7754,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1499 93),(R Z3208 u110 110),Z6552⟩,⟨(R u72 Z329 72),Z1871,Z3884,Z6872⟩,⟨Z611,(R u45 Z2306 45),(R (R Z5401 u20 20) u84 84),Z7356⟩,⟨Z1200,(R u49 Z2682 49),Z6170,Z7533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7794,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u63 (R u29 Z1569 29) 63),Z3382,Z6636⟩,⟨Z483,(R u109 Z2110 109),(R (R Z4941 u20 20) u84 84),(R Z7073 u80 80)⟩,⟨(R Z774 u80 80),(R u112 Z2467 112),Z5956,(R Z7421 u80 80)⟩,⟨Z1347,(R u120 Z2868 120),(R Z6356 u88 88),Z7616⟩⟩,⟨⟨(R u65 Z115 65),Z1712,Z3501,Z6774⟩,⟨Z533,(R Z2187 u110 110),(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84),Z7139⟩,⟨Z982,(R u49 Z2529 49),Z6006,(R Z7451 u80 80)⟩,⟨Z1408,(R Z2994 u124 124),Z6414,(R Z7655 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),(R u40 (R u36 Z1823 36) 40),Z3769,Z6842⟩,⟨Z565,Z2237,(R (R Z5197 u20 20) u84 84),(R Z7264 u64 64)⟩,⟨(R Z1143 u88 88),(R u49 Z2588 49),Z6082,Z7492⟩,⟨(R (R Z1464 u84 84) u124 124),(R u60 Z3056 60),(R Z6484 u88 88),Z7703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7761,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1504 29),(R u120 (R u112 Z3304 112) 120),Z6564⟩,⟨(R Z352 u103 103),(R u102 Z1960 102),(R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84),(R Z6944 u80 80)⟩,⟨(R Z616 u80 80),(R u109 Z2320 109),Z5458,Z7383⟩,⟨(R u93 Z1281 93),(R (R Z2757 u38 38) u56 56),Z6192,(R Z7538 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7821,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1590 93),Z3424,Z6660⟩,⟨Z499,(R u109 Z2128 109),Z5006,Z7082⟩,⟨(R Z908 u17 17),(R u112 (R (R (R Z2487 u80 80) u104 104) u110 110) 112),Z5966,(R (R Z7430 u80 80) u88 88)⟩,⟨Z1356,(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6366,(R Z7636 u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1762 u97 97) u100 100),Z3545,(R Z6791 u80 80)⟩,⟨Z541,Z2199,(R (R Z5100 u14 14) u78 78),(R Z7191 u80 80)⟩,⟨(R Z988 u81 81),(R u113 Z2550 113),Z6014,(R Z7456 u80 80)⟩,⟨Z1412,(R u63 (R u60 Z3005 60) 63),Z6436,(R Z7671 u88 88)⟩⟩,⟨⟨Z247,(R u36 Z1827 36),Z3830,(R Z6847 u64 64)⟩,⟨Z570,Z2241,(R (R Z5316 u20 20) u84 84),Z7281⟩,⟨Z1148,(R u113 Z2603 113),Z6108,(R Z7505 u88 88)⟩,⟨(R u93 Z1485 93),(R u60 Z3066 60),Z6512,Z7720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7778,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1530 93),Z3333,Z6578⟩,⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z4910 u14 14) u78 78),(R Z6973 u88 88)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2324 109),Z5526,(R Z7401 u80 80)⟩,⟨(R u93 Z1299 93),(R u120 Z2775 120),Z6224,Z7555⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7830,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1606,Z3465,Z6676⟩,⟨(R Z507 u78 78),Z2156,(R (R Z5067 u14 14) u78 78),Z7088⟩,⟨(R (R Z932 u81 81) u84 84),(R u113 Z2507 113),(R Z5984 u88 88),(R Z7435 u80 80)⟩,⟨Z1360,(R u113 Z2921 113),Z6380,(R Z7641 u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1813 u97 97) u100 100) u103 103),Z3619,Z6812⟩,⟨Z550,Z2217,(R (R Z5127 u14 14) u78 78),Z7239⟩,⟨(R u93 Z1082 93),(R u113 Z2554 113),Z6034,(R Z7472 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z3046 u124 124) u127 127),(R Z6452 u88 88),Z7691⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R u40 (R u36 Z1831 36) 40),Z3868,Z6852⟩,⟨Z580,(R u36 Z2251 36),(R (R Z5334 u20 20) u84 84),(R Z7305 u80 80)⟩,⟨Z1167,(R u113 Z2613 113),Z6130,Z7516⟩,⟨(R u93 Z1489 93),(R (R u60 Z3073 60) u64 64),Z6528,Z7734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7740 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u93 Z1495 93),(R (R Z3180 u61 61) u64 64),Z6546⟩,⟨(R u39 Z320 39),(R u40 (R u36 Z1836 36) 40),Z3881,Z6864⟩,⟨Z605,(R u112 Z2275 112),(R (R Z5352 u20 20) u84 84),(R Z7337 u88 88)⟩,⟨(R Z1197 u88 88),Z2626,Z6150,Z7526⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7785,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u63 (R u29 Z1566 29) 63),Z3357,Z6588⟩,⟨(R u65 Z447 65),(R u39 Z1996 39),(R (R Z4938 u20 20) u84 84),(R Z7069 u80 80)⟩,⟨(R Z771 u80 80),(R u112 (R u109 Z2409 109) 112),Z5606,(R Z7413 u80 80)⟩,⟨Z1327,(R u120 Z2820 120),Z6280,Z7598⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7848 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1656 u80 80) u88 88),Z3495,(R Z6708 u64 64)⟩,⟨Z519,Z2182,(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84),Z7100⟩,⟨(R (R Z960 u17 17) u20 20),Z2522,Z5994,(R Z7447 u80 80)⟩,⟨Z1380,(R u60 Z2962 60),(R Z6400 u64 64),(R Z7650 u88 88)⟩⟩,⟨⟨(R u72 Z178 72),(R u36 Z1820 36),Z3733,Z6830⟩,⟨Z559,Z2225,(R (R Z5193 u20 20) u84 84),Z7254⟩,⟨Z1114,Z2575,Z6074,(R Z7484 u80 80)⟩,⟨Z1451,(R Z3051 u127 127),(R Z6472 u88 88),Z7700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1500,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6554⟩,⟨(R u72 Z331 72),(R u109 (R u102 Z1906 102) 109),Z3885,Z6875⟩,⟨(R Z612 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z5406 u20 20) u84 84),Z7357⟩,⟨Z1203,(R u113 Z2708 113),(R Z6174 u80 80),Z7534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7818,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1580 93),Z3413,Z6640⟩,⟨Z488,(R u109 Z2115 109),(R (R Z4945 u20 20) u84 84),(R Z7078 u80 80)⟩,⟨Z783,(R u112 (R (R (R Z2483 u80 80) u104 104) u110 110) 112),Z5958,(R (R Z7422 u64 64) u80 80)⟩,⟨Z1348,(R u120 Z2871 120),Z6358,Z7618⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1737 u33 33) u38 38),Z3503,(R Z6783 u80 80)⟩,⟨Z534,Z2189,(R (R Z5089 u14 14) u78 78),Z7152⟩,⟨(R (R Z983 u81 81) u84 84),(R u49 Z2531 49),Z6008,(R (R Z7452 u64 64) u80 80)⟩,⟨Z1409,(R Z2995 u124 124),Z6416,(R Z7656 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R u40 (R u36 Z1824 36) 40),Z3811,Z6843⟩,⟨Z566,Z2238,Z5262,Z7273⟩,⟨(R Z1144 u88 88),(R u49 Z2590 49),Z6084,Z7494⟩,⟨(R (R Z1465 u84 84) u124 124),(R u60 Z3060 60),(R Z6488 u88 88),Z7712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7764,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1507 29),(R u120 Z3305 120),(R Z6568 u64 64)⟩,⟨(R u72 Z380 72),(R u102 Z1969 102),(R (R Z4907 u14 14) u78 78),Z6948⟩,⟨(R Z617 u80 80),(R u109 Z2321 109),Z5514,Z7384⟩,⟨(R u93 Z1286 93),(R u120 (R u102 Z2763 102) 120),Z6198,Z7546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1591 93),Z3427,Z6664⟩,⟨Z500,(R Z2133 u97 97),(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84),Z7084⟩,⟨Z926,(R u49 Z2495 49),(R Z5970 u80 80),(R (R Z7432 u80 80) u88 88)⟩,⟨Z1357,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6368,(R Z7637 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),Z1765,Z3546,(R (R Z6792 u64 64) u80 80)⟩,⟨Z543,Z2209,(R (R Z5104 u14 14) u78 78),(R Z7200 u80 80)⟩,⟨(R u29 Z1044 29),(R u113 Z2551 113),Z6016,(R Z7459 u80 80)⟩,⟨Z1413,(R u63 (R u60 Z3006 60) 63),Z6444,(R Z7676 u88 88)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u36 Z1828 36),Z3854,Z6849⟩,⟨Z571,Z2242,(R (R Z5321 u20 20) u84 84),Z7285⟩,⟨Z1154,(R u113 Z2604 113),Z6120,Z7512⟩,⟨(R u93 Z1486 93),(R u60 Z3067 60),Z6520,Z7721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7780,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1531 93),Z3335,Z6580⟩,⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z4915 u14 14) u78 78),Z6987⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2325 109),Z5536,(R Z7402 u80 80)⟩,⟨Z1307,(R u120 (R u102 Z2776 102) 120),(R Z6232 u64 64),Z7559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7835,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1623,Z3488,Z6692⟩,⟨(R Z508 u78 78),Z2164,(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84),Z7089⟩,⟨(R (R Z933 u81 81) u84 84),(R u113 Z2508 113),Z5988,(R Z7438 u80 80)⟩,⟨Z1368,Z2942,Z6384,(R Z7643 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1814 u97 97) u100 100) u103 103),Z3639,Z6813⟩,⟨Z555,Z2219,(R (R Z5132 u14 14) u78 78),Z7242⟩,⟨Z1095,(R u113 Z2555 113),Z6048,(R Z7476 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z3047 u124 124) u127 127),(R Z6456 u88 88),Z7694⟩⟩,⟨⟨(R u72 Z285 72),(R u36 Z1832 36),Z3873,Z6853⟩,⟨Z593,(R u60 (R u36 Z2256 36) 60),(R (R Z5340 u20 20) u84 84),Z7310⟩,⟨Z1174,(R u113 Z2614 113),Z6134,Z7517⟩,⟨(R u93 Z1490 93),(R (R u60 Z3075 60) u64 64),(R Z6532 u64 64),Z7735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7748,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1496 93),(R (R Z3181 u61 61) u64 64),Z6548⟩,⟨(R Z321 u8 8),(R u40 (R u36 Z1837 36) 40),Z3882,Z6865⟩,⟨Z606,(R u112 Z2281 112),(R (R Z5357 u20 20) u84 84),Z7343⟩,⟨(R Z1198 u88 88),Z2628,Z6164,Z7528⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7786 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1567 29),Z3373,(R Z6600 u64 64)⟩,⟨Z455,(R (R u39 Z2003 39) u47 47),(R (R Z4939 u20 20) u84 84),(R (R Z7070 u80 80) u88 88)⟩,⟨(R Z772 u80 80),(R u112 (R u109 Z2412 109) 112),Z5657,(R Z7414 u80 80)⟩,⟨Z1337,(R (R Z2839 u103 103) u127 127),(R Z6292 u64 64),Z7599⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1657 u80 80) u88 88),Z3498,(R Z6712 u64 64)⟩,⟨Z522,(R Z2184 u110 110),(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84),(R Z7111 u88 88)⟩,⟨Z979,(R u49 Z2526 49),Z5996,(R Z7449 u80 80)⟩,⟨Z1394,Z2982,Z6408,(R Z7653 u88 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u36 Z1821 36),Z3756,Z6833⟩,⟨Z560,Z2235,(R (R Z5194 u20 20) u84 84),Z7259⟩,⟨Z1140,(R u49 Z2579 49),Z6076,(R (R Z7485 u64 64) u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R u60 Z3054 60),(R Z6476 u88 88),Z7701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7757,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1501 29),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6556⟩,⟨(R u72 Z332 72),(R u102 Z1956 102),Z3886,Z6876⟩,⟨(R Z613 u80 80),(R u109 Z2318 109),Z5432,Z7364⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z2734,Z6180,Z7535⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7819,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1581 93),Z3417,(R Z6652 u64 64)⟩,⟨Z489,(R u109 Z2116 109),(R (R Z4950 u20 20) u84 84),(R Z7080 u80 80)⟩,⟨(R (R Z906 u17 17) u20 20),(R u112 (R (R Z2484 u80 80) u110 110) 112),Z5960,(R (R Z7424 u80 80) u88 88)⟩,⟨Z1354,(R u120 Z2877 120),Z6360,Z7625⟩⟩,⟨⟨(R u65 Z117 65),(R u102 Z1755 102),Z3505,(R Z6784 u80 80)⟩,⟨Z536,Z2197,(R (R Z5095 u14 14) u78 78),Z7154⟩,⟨(R (R Z985 u81 81) u84 84),(R u49 Z2532 49),Z6010,(R Z7454 u80 80)⟩,⟨Z1410,(R Z2996 u124 124),Z6424,(R Z7667 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R u40 (R u36 Z1825 36) 40),Z3813,Z6845⟩,⟨Z567,Z2239,(R (R Z5313 u20 20) u84 84),Z7278⟩,⟨(R Z1145 u88 88),(R u49 Z2591 49),Z6092,(R Z7501 u88 88)⟩,⟨(R (R u29 Z1483 29) u61 61),(R u60 Z3061 60),(R (R Z6492 u64 64) u88 88),Z7715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7776,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1509 29),(R u112 Z3306 112),Z6574⟩,⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z4908 u14 14) u78 78),Z6950⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2322 109),Z5519,Z7386⟩,⟨(R u93 Z1287 93),(R u120 (R u102 Z2772 102) 120),Z6210,Z7550⟩⟩,⟨⟨⟨Z88,Z7825,Z88,Z88⟩,(R u93 Z1593 93),Z3462,Z6668⟩,⟨Z501,Z2136,(R (R Z5059 u14 14) u78 78),Z7085⟩,⟨(R (R Z930 u81 81) u84 84),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5976,(R (R (R Z7433 u64 64) u80 80) u88 88)⟩,⟨Z1358,(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6376,(R Z7638 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u39 (R u36 Z1770 36) 39),Z3547,Z6797⟩,⟨Z544,(R Z2210 u47 47),(R (R Z5108 u14 14) u78 78),Z7206⟩,⟨(R u93 Z1070 93),(R u113 Z2552 113),Z6020,(R (R Z7460 u64 64) u80 80)⟩,⟨(R u60 Z1420 60),(R u63 Z3018 63),(R Z6448 u64 64),(R Z7680 u88 88)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R u40 (R u36 Z1829 36) 40),Z3860,Z6850⟩,⟨Z573,(R u60 Z2245 60),(R (R Z5328 u20 20) u84 84),(R Z7297 u80 80)⟩,⟨Z1155,(R u113 Z2605 113),(R Z6122 u88 88),Z7513⟩,⟨(R u93 Z1487 93),(R u60 Z3068 60),Z6522,Z7725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7782,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1535 93),Z3339,Z6582⟩,⟨(R u1 Z408 1),(R u40 (R u39 Z1983 39) 40),Z4926,Z7004⟩,⟨Z729,(R u109 Z2326 109),Z5591,(R Z7404 u80 80)⟩,⟨Z1321,Z2787,(R Z6234 u80 80),(R Z7571 u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7840,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1628 u64 64),Z3489,Z6696⟩,⟨Z509,Z2176,(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84),Z7091⟩,⟨Z936,(R u113 Z2512 113),Z5990,(R Z7442 u80 80)⟩,⟨Z1369,Z2946,Z6388,(R Z7645 u88 88)⟩⟩,⟨⟨Z141,(R (R Z1815 u97 97) u100 100),Z3684,(R Z6819 u88 88)⟩,⟨Z556,Z2220,(R (R Z5142 u14 14) u78 78),Z7248⟩,⟨Z1107,(R u113 Z2556 113),(R Z6056 u88 88),(R Z7477 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z3048 u124 124) u127 127),(R Z6458 u88 88),Z7695⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R u36 Z1833 36),Z3874,Z6854⟩,⟨Z599,(R u60 (R u36 Z2262 36) 60),(R (R Z5341 u20 20) u84 84),Z7311⟩,⟨Z1193,(R u113 Z2615 113),Z6136,Z7522⟩,⟨(R u93 Z1491 93),(R u109 (R u93 Z3141 93) 109),Z6534,Z7736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7749,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1497 93),(R Z3205 u110 110),Z6550⟩,⟨(R u72 Z328 72),(R u36 Z1838 36),Z3883,Z6869⟩,⟨Z607,(R (R Z2292 u100 100) u124 124),(R (R Z5367 u20 20) u84 84),Z7353⟩,⟨(R Z1199 u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6168 u64 64),Z7532⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7789,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u63 (R u29 Z1568 29) 63),Z3375,Z6632⟩,⟨Z475,(R u45 Z2084 45),(R (R Z4940 u20 20) u84 84),(R Z7072 u80 80)⟩,⟨(R Z773 u80 80),(R u109 Z2421 109),Z5736,(R Z7419 u80 80)⟩,⟨Z1346,(R u120 Z2867 120),(R Z6328 u80 80),Z7614⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1658 u80 80) u88 88),Z3500,Z6726⟩,⟨Z531,(R Z2185 u110 110),(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84),Z7138⟩,⟨Z980,(R u49 Z2528 49),Z6004,(R Z7450 u80 80)⟩,⟨Z1407,(R Z2993 u124 124),Z6412,(R Z7654 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R u36 Z1822 36),Z3763,Z6839⟩,⟨Z562,Z2236,(R (R Z5196 u20 20) u84 84),Z7262⟩,⟨(R Z1142 u88 88),(R u49 Z2586 49),Z6080,(R Z7486 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R u60 Z3055 60),(R Z6478 u88 88),Z7702⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7760,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u29 Z1502 29),(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6560⟩,⟨(R u72 Z334 72),(R u102 Z1957 102),(R (R Z4904 u14 14) u78 78),Z6926⟩,⟨(R Z614 u80 80),(R u109 Z2319 109),Z5441,(R Z7369 u64 64)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z2756 u56 56),Z6190,Z7536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1582 93),Z3422,Z6656⟩,⟨Z495,(R u109 Z2122 109),Z4968,(R (R Z7081 u64 64) u80 80)⟩,⟨(R (R Z907 u17 17) u20 20),(R u112 (R (R (R Z2485 u80 80) u104 104) u110 110) 112),Z5962,(R (R Z7425 u80 80) u88 88)⟩,⟨Z1355,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6364,(R Z7634 u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u102 Z1756 102),Z3540,(R Z6787 u80 80)⟩,⟨Z539,Z2198,(R (R Z5096 u14 14) u78 78),Z7165⟩,⟨(R (R Z986 u81 81) u84 84),(R u113 Z2549 113),Z6012,(R Z7455 u80 80)⟩,⟨Z1411,(R Z2998 u124 124),Z6428,(R Z7669 u88 88)⟩⟩,⟨⟨Z244,(R u36 Z1826 36),Z3823,Z6846⟩,⟨Z568,Z2240,(R (R Z5314 u20 20) u84 84),Z7280⟩,⟨(R Z1147 u88 88),(R u113 Z2602 113),Z6096,(R Z7503 u88 88)⟩,⟨(R u93 Z1484 93),(R u60 Z3062 60),Z6496,Z7716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7777,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1527 93),(R u120 (R u112 Z3310 112) 120),Z6576⟩,⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z4909 u14 14) u78 78),(R Z6971 u88 88)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2323 109),Z5521,Z7390⟩,⟨(R u93 Z1292 93),(R u120 (R u102 Z2774 102) 120),Z6212,Z7552⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7828,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1604 u127 127),Z3463,(R Z6672 u64 64)⟩,⟨(R Z506 u78 78),Z2152,(R (R Z5062 u14 14) u78 78),Z7086⟩,⟨(R (R Z931 u81 81) u84 84),(R u113 Z2506 113),Z5980,(R Z7434 u80 80)⟩,⟨Z1359,(R u49 Z2895 49),Z6378,(R Z7639 u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1812 u97 97) u100 100) u103 103),Z3591,Z6801⟩,⟨Z546,(R Z2214 u47 47),(R (R Z5109 u14 14) u78 78),Z7238⟩,⟨(R u93 Z1076 93),(R u113 Z2553 113),(R Z6028 u64 64),(R Z7468 u80 80)⟩,⟨(R u60 Z1423 60),Z3045,(R Z6450 u88 88),Z7688⟩⟩,⟨⟨(R u72 Z276 72),(R u40 (R u36 Z1830 36) 40),Z3866,Z6851⟩,⟨Z576,(R u60 (R u36 Z2250 36) 60),(R (R Z5329 u20 20) u84 84),(R Z7298 u80 80)⟩,⟨Z1158,(R u113 Z2612 113),Z6128,Z7515⟩,⟨(R u93 Z1488 93),(R u60 Z3072 60),Z6524,Z7730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7783,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1556 29),Z3351,Z6584⟩,⟨(R u65 Z434 65),(R u40 (R u39 Z1984 39) 40),Z4931,Z7020⟩,⟨(R Z748 u47 47),(R (R u109 Z2328 109) u110 110),Z5596,(R Z7409 u80 80)⟩,⟨Z1322,(R u63 (R u39 Z2807 39) 63),Z6258,Z7592⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7844,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1653 u80 80) u88 88),Z3491,(R Z6700 u64 64)⟩,⟨(R Z511 u78 78),Z2177,(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84),Z7092⟩,⟨(R (R Z957 u17 17) u20 20),(R u113 Z2515 113),Z5992,(R (R Z7443 u64 64) u80 80)⟩,⟨Z1370,(R u60 Z2958 60),Z6392,(R Z7646 u88 88)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z1817 u97 97) u103 103),Z3716,(R Z6820 u88 88)⟩,⟨Z557,Z2223,(R (R Z5146 u14 14) u78 78),Z7251⟩,⟨Z1108,(R u113 Z2557 113),Z6066,(R (R Z7478 u64 64) u80 80)⟩,⟨Z1440,(R Z3049 u124 124),(R Z6460 u88 88),Z7698⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R u36 Z1834 36),Z3875,(R Z6855 u64 64)⟩,⟨Z600,(R u112 Z2269 112),(R (R Z5345 u20 20) u84 84),Z7314⟩,⟨(R Z1195 u88 88),(R u113 Z2616 113),Z6146,Z7524⟩,⟨(R u93 Z1492 93),(R u109 (R u93 Z3150 93) 109),Z6536,Z7738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13404 ok13404)
