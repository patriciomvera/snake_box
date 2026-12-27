import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s16840 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855247895680004816936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405331) (lf 114362364133444) (lf 3691405331) (lf 3691405331)) (lf 16980353237) (lf 3490125)) (node (node (lf 109960357789828) (lf 1135002771931004974) (lf 109960357789828) (lf 109960357789828)) (lf 125908377247941) (lf 16443613413) (lf 1080953531236483100)) (node (node (lf 954862087519248530) (lf 8855392030659290234956) (lf 954862087519248530) (lf 954862087519248530)) (lf 112713566560397) (lf 16040911023) (lf 116561319460928)) (node (node (lf 1368103) (lf 9002983962463372509196) (lf 1368103) (lf 1368103)) (lf 103367511432038939215151174) (lf 1974497) (lf 8264925057125391384604))) (node (node (node (lf 1089541) (lf 8855220876281263800364) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503480342) (lf 1108013064030961768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1827031) (lf 3375457)) (node (node (lf 42334217805837) (lf 1080962874132135988) (lf 42334217805837) (lf 42334217805837)) (lf 963880284776317062) (lf 15638257863) (lf 1135014319085289502)) (node (node (lf 819742003734659206) (lf 936826796945555464) (lf 819742003734659206) (lf 819742003734659206)) (lf 12322920488879339913230) (lf 1085498367919587536) (lf 1080973869248479299)) (node (node (lf 2751782921) (lf 828744804740546580) (lf 2751782921) (lf 2751782921)) (lf 9076798001593970114710) (lf 3277077) (lf 8265060165114212745244))) (node (node (node (lf 11074183301) (lf 900814488306450476) (lf 11074183301) (lf 11074183301)) (node (lf 516123) (lf 1071971073811923014) (lf 516123) (lf 516123)) (lf 15101272273) (lf 3482023)) (node (node (lf 5301985295) (lf 1135007169977516086) (lf 5301985295) (lf 5301985295)) (lf 119310502125765) (lf 1049465172316979368) (lf 1135001675037114412)) (node (node (lf 1286173) (lf 7305793433487435923464) (lf 1286173) (lf 1286173)) (lf 14295916691) (lf 1135041812513849524) (lf 131948912164931)) (node (node (lf 1044936279962452104) (lf 9076897043945958047764) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 119311441764553) (lf 3178789) (lf 8855211861385427648542))) (node (node (node (lf 10134610055) (lf 8855392013067104190508) (lf 10134610055) (lf 10134610055)) (lf 614467) (lf 1925315) (lf 3383707)) (node (node (lf 14161191059) (lf 131948912164928) (lf 14161191059) (lf 14161191059)) (lf 8560262142083443769480) (lf 132507057873101) (lf 1008913530995081268)) (node (node (lf 15100797085) (lf 7969660049559096819724) (lf 15100797085) (lf 15100797085)) (lf 134704738771141) (lf 7986815065) (lf 1080987068958376032)) (node (node (lf 11745411214) (lf 936856485638996004) (lf 11745411214) (lf 11745411214)) (lf 1728715) (lf 3440961) (lf 8855392005370522796062)))) (node (node (node (node (lf 1335429) (lf 1080956277062369320) (lf 1335429) (lf 1335429)) (node (lf 1387137825643986964) (lf 972886383511928902) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16980353181) (lf 3457359)) (node (node (lf 109962438189188) (lf 963865983540903982) (lf 109962438189188) (lf 109962438189188)) (lf 8412634141899923931268) (lf 15369543845) (lf 878296495940796446)) (node (node (lf 3691241495) (lf 1008922871206674510) (lf 3691241495) (lf 3691241495)) (lf 130306960629957) (lf 7584211049) (lf 131948912050211)) (node (node (lf 88859811120685952352403462) (lf 114361558482958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 135804250415315) (lf 3293443) (lf 8855247889082935050268))) (node (node (node (lf 4630585349) (lf 7527082324569524437036) (lf 4630585349) (lf 4630585349)) (node (lf 135801968320663) (lf 8560181070686570725444) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457348696) (lf 3514795)) (node (node (lf 112711552835717) (lf 8855355988668131672116) (lf 112711552835717) (lf 112711552835717)) (lf 1646665) (lf 16577781959) (lf 1008913530189774888)) (node (node (lf 963870386419851398) (lf 7969660047360073564168) (lf 963870386419851398) (lf 963870386419851398)) (lf 132506252353741) (lf 16577880275) (lf 963882483530252364)) (node (node (lf 7046766629) (lf 9002758786880050085908) (lf 7046766629) (lf 7046766629)) (lf 6510288983) (lf 3424537) (lf 9298113862040845713436))) (node (node (node (lf 1543577607) (lf 963864884029161516) (lf 1543577607) (lf 1543577607)) (node (lf 1417373) (lf 1044953874765250648) (lf 1417373) (lf 1417373)) (lf 876645) (lf 3424633)) (node (node (lf 783713206178758790) (lf 918844280247222336) (lf 783713206178758790) (lf 783713206178758790)) (lf 119310502125705) (lf 16040960235) (lf 95662746656814)) (node (node (lf 1279072873654468620) (lf 936857583271591944) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1744981) (lf 7986667575) (lf 1008922877850550356)) (node (node (lf 7315234829) (lf 972878684648833046) (lf 7315234829) (lf 7315234829)) (lf 119311374647496) (lf 3162407) (lf 7822230222052832739358))) (node (node (node (lf 13355901063) (lf 9298122878036193493036) (lf 13355901063) (lf 13355901063)) (lf 1663171) (lf 1876069) (lf 810737553593761820)) (node (node (lf 3557007381) (lf 1135023662652096576) (lf 3557007381) (lf 3557007381)) (lf 15772262603) (lf 132507057627309) (lf 100060054945846)) (node (node (lf 303139) (lf 114361558466572) (lf 303139) (lf 303139)) (lf 134704470204565) (lf 206715971502168) (lf 1135039055815114819)) (node (node (lf 385069) (lf 1062963872275464228) (lf 385069) (lf 385069)) (lf 6510321741) (lf 3178821) (lf 9298239963929923944478)))) (node (node (node (node (lf 1335431) (lf 9298167911833444024360) (lf 1335431) (lf 1335431)) (node (lf 134702591025301) (lf 127557308973160) (lf 134702591025301) (lf 134702591025301)) (lf 6510338127) (lf 3539285)) (node (node (lf 13624270987) (lf 9298239972726016966702) (lf 13624270987) (lf 13624270987)) (lf 47834058006599) (lf 7047274535) (lf 107212987547678)) (node (node (lf 84023517546408279781031942) (lf 9298167936022699835476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8117504253868195217548) (lf 16175194349) (lf 138546787147840)) (node (node (lf 127005875364007) (lf 936856484162600974) (lf 127005875364007) (lf 127005875364007)) (lf 119311441649815) (lf 3449251) (lf 918820090991345692))) (node (node (node (lf 4630683653) (lf 8264952087519248678956) (lf 4630683653) (lf 4630683653)) (node (lf 135252212498582) (lf 1071971073677705284) (lf 135252212498582) (lf 135252212498582)) (lf 193520556818520) (lf 3178857)) (node (node (lf 918828891447050372) (lf 8855392017465150701620) (lf 918828891447050372) (lf 918828891447050372)) (lf 57730333745223) (lf 7584161865) (lf 107213926957100)) (node (node (lf 5972877321) (lf 828752500516749320) (lf 5972877321) (lf 5972877321)) (lf 131956429430988) (lf 8389566549) (lf 1080976068271767619)) (node (node (lf 128105521160359) (lf 936856484565254164) (lf 128105521160359) (lf 128105521160359)) (lf 53332287332425) (lf 3440925) (lf 9298239962830412316700))) (node (node (node (lf 4764852231) (lf 8265042159511796252716) (lf 4764852231) (lf 4764852231)) (node (lf 4362592303) (lf 1108004269548552280) (lf 4362592303) (lf 4362592303)) (lf 1990885) (lf 3187075)) (node (node (lf 95668115988614) (lf 1135017065582231616) (lf 95668115988614) (lf 95668115988614)) (lf 128107668906181) (lf 1941613) (lf 98960543318068)) (node (node (lf 14832345229) (lf 1044949471886901256) (lf 14832345229) (lf 14832345229)) (lf 102762089264516544363790356) (lf 135805995245751) (lf 1135023665269669972)) (node (node (lf 15906218125) (lf 972891878788366358) (lf 15906218125) (lf 15906218125)) (lf 761939) (lf 3326247) (lf 86866653610014))) (node (node (node (lf 73735) (lf 7896017207143898185774) (lf 73735) (lf 73735)) (lf 97926681115943860034904130) (lf 7315693637) (lf 107212853215260)) (node (node (lf 83418980840616371454885892) (lf 1080987063388209216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 59928551661581) (lf 9298240007368015970476) (lf 1135007172595253302)) (node (node (lf 88255274378863047984037892) (lf 8560172032700990390284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9002984002601856041108) (lf 1711436586065756252) (lf 8855193845887406506012)) (node (node (lf 368681) (lf 8707836070477622345764) (lf 368681) (lf 368681)) (lf 6241820701) (lf 3342661) (lf 8855211866882985787432)))) (node (node (node (node (lf 1597579) (lf 783720897457799212) (lf 1597579) (lf 1597579)) (node (lf 65424633159703) (lf 1044953873154637912) (lf 65424633159703) (lf 65424633159703)) (lf 6375989279) (lf 3359067)) (node (node (lf 24740957888523) (lf 98961281515572) (lf 24740957888523) (lf 24740957888523)) (lf 98531217821735768159698950) (lf 7986798631) (lf 1080950779504255006)) (node (node (lf 100615985488007) (lf 936825697433911304) (lf 100615985488007) (lf 100615985488007)) (lf 8707854109071898083468) (lf 16175177961) (lf 954873085252239432)) (node (node (lf 8486322024707295297670) (lf 1062963870799069198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8191327264458147414166) (lf 3383707) (lf 1080949679992602652))) (node (node (node (lf 11074084997) (lf 7527091331768779194412) (lf 11074084997) (lf 11074084997)) (node (lf 101717040857256) (lf 9002983993249698086980) (lf 101717040857256) (lf 101717040857256)) (lf 1843423) (lf 3285391)) (node (node (lf 5301723147) (lf 9298167918430513791028) (lf 5301723147) (lf 5301723147)) (lf 48933166948361) (lf 128108474212521) (lf 954870334929666092)) (node (node (lf 153937533648904) (lf 891813890416492552) (lf 153937533648904) (lf 153937533648904)) (lf 5839151123) (lf 139104664330421) (lf 116561319460942)) (node (node (lf 828755251310133384) (lf 1098992668220751892) (lf 828755251310133384) (lf 828755251310133384)) (lf 6510288969) (lf 3359007) (lf 8855193846986918133790))) (node (node (node (lf 9597689991) (lf 8855355984270085161004) (lf 9597689991) (lf 9597689991)) (lf 21475369022) (lf 1990887) (lf 3441021)) (node (node (lf 106505) (lf 1080976068271767616) (lf 106505) (lf 106505)) (lf 128107668906121) (lf 68727060930605) (lf 954862082686738484)) (node (node (lf 10551960982613777399822) (lf 1107999866670202888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 119311307530437) (lf 135805189939383) (lf 1135024764781297750)) (node (node (lf 7449468967) (lf 114361558663204) (lf 7449468967) (lf 7449468967)) (lf 1810643) (lf 3424567) (lf 8855337962174994251806))) (node (node (node (lf 4899282953) (lf 918829986595995694) (lf 4899282953) (lf 4899282953)) (lf 117111747322053) (lf 15906709733) (lf 963859940924637212)) (node (node (lf 117110136348821) (lf 8265096218100487585864) (lf 117110136348821) (lf 117110136348821)) (lf 114912724082885) (lf 13503521126143666995246) (lf 112163272884288)) (node (node (lf 125905692598437) (lf 1062963870664851468) (lf 125905692598437) (lf 125905692598437)) (lf 65426915254343) (lf 2023663) (lf 7527046286976412385308)) (node (node (lf 532521) (lf 936857585284857894) (lf 532521) (lf 532521)) (lf 15101305045) (lf 3293511) (lf 8264925063722461151272))))) (node (node (node (node (node (lf 1106053) (lf 9297969753449839362088) (lf 1106053) (lf 1106053)) (node (lf 7717969971) (lf 1044942878038360132) (lf 7717969971) (lf 7717969971)) (lf 14832803997) (lf 3539277)) (node (node (lf 900812293645844612) (lf 918829986730311726) (lf 900812293645844612) (lf 900812293645844612)) (lf 117111747289221) (lf 15906676933) (lf 1080949679992627228)) (node (node (lf 954862087049461892) (lf 8855446073854818779212) (lf 954862087049461892) (lf 954862087049461892)) (lf 130306155323589) (lf 1080995317913796782) (lf 117653516083264)) (node (node (lf 88858040197222780681601030) (lf 936830095883141134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103366625961301253300994070) (lf 16980517089) (lf 8855220867485170778140))) (node (node (node (lf 872488965) (lf 9297942734051098345516) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 1108019661100728436) (lf 101717107859607) (lf 101717107859607)) (lf 14967038111) (lf 3408225)) (node (node (lf 81000834017453136196747268) (lf 1135006070465888308) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1035937878814244998) (lf 15638257831) (lf 107213658521640)) (node (node (lf 963857191810515078) (lf 7969633025762309292040) (lf 963857191810515078) (lf 963857191810515078)) (lf 100949364644899552838074382) (lf 7986913395) (lf 1135017068199903304)) (node (node (lf 7046766631) (lf 936831195797438484) (lf 7046766631) (lf 7046766631)) (lf 1777753) (lf 3277079) (lf 8855355975473992138780))) (node (node (node (lf 13221666949) (lf 918828887084367916) (lf 13221666949) (lf 13221666949)) (node (lf 1007679) (lf 1098992671576195142) (lf 1007679) (lf 1007679)) (lf 15101272273) (lf 3252619)) (node (node (lf 43433863667727) (lf 8265060179407863906358) (lf 43433863667727) (lf 43433863667727)) (lf 128106595147973) (lf 1080992019110232232) (lf 1135014320024813612)) (node (node (lf 1279038238836817932) (lf 936856483759947784) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 16309215443) (lf 1103514964915290292) (lf 138546787237955)) (node (node (lf 1417261) (lf 828752501456273430) (lf 1417261) (lf 1417261)) (lf 123709622509769) (lf 3260709) (lf 9297933719155262193694))) (node (node (node (lf 11208351879) (lf 9298113870836938735660) (lf 11208351879) (lf 11208351879)) (lf 680003) (lf 1990851) (lf 112163272884259)) (node (node (lf 115458788458643) (lf 138546787237952) (lf 115458788458643) (lf 115458788458643)) (lf 8560262142083443753096) (lf 132507057873069) (lf 1080962877555081268)) (node (node (lf 1294492) (lf 828752500785184780) (lf 1294492) (lf 1294492)) (lf 119311307415701) (lf 7852597337) (lf 1135030259721961539)) (node (node (lf 15973343398) (lf 936857585150640164) (lf 15973343398) (lf 15973343398)) (lf 122060556353738) (lf 3506497) (lf 9298113863140357341214)))) (node (node (node (node (lf 1597573) (lf 1134999473396121640) (lf 1597573) (lf 1597573)) (node (lf 1387172460461703188) (lf 1044943977549987910) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 9298167940976408625308) (lf 3195219)) (node (node (lf 1138699) (lf 8265096203806836424750) (lf 1138699) (lf 1138699)) (lf 8412670170696942895236) (lf 7449944167) (lf 878300893987373086)) (node (node (lf 5838725143) (lf 1080981565829988430) (lf 5838725143) (lf 5838725143)) (lf 121509793800333) (lf 7584194665) (lf 131952334995520)) (node (node (lf 100617059377319) (lf 972878684111962126) (lf 100617059377319) (lf 100617059377319)) (lf 122610110881991) (lf 3326211) (lf 9297969746852769595420))) (node (node (node (lf 1409392645) (lf 810742496161595436) (lf 1409392645) (lf 1409392645)) (node (lf 101167352037526) (lf 972891881875374148) (lf 101167352037526) (lf 101167352037526)) (lf 1585320401457348696) (lf 3539297)) (node (node (lf 112711552966797) (lf 9298077846437966217268) (lf 112711552966797) (lf 112711552966797)) (lf 48933166964805) (lf 16577781927) (lf 783720904101576748)) (node (node (lf 7896026205551422750854) (lf 9002677715489687502856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132506252353737) (lf 135256306770130) (lf 1008918477656555596)) (node (node (lf 7046766601) (lf 114361558532116) (lf 7046766601) (lf 7046766601)) (lf 6510288983) (lf 3490073) (lf 8265105201110486532124))) (node (node (node (lf 2617319431) (lf 1008900880973955116) (lf 2617319431) (lf 2617319431)) (node (lf 2072749) (lf 1062968273274765400) (lf 2072749) (lf 2072749)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 86871016292486) (lf 109956397858880) (lf 86871016292486) (lf 86871016292486)) (lf 128106595147913) (lf 15906726091) (lf 1008901980485607470)) (node (node (lf 10537312397) (lf 7969885227341442498568) (lf 10537312397) (lf 10537312397)) (lf 64327403610181) (lf 13798700558169410289718) (lf 1080980469741125716)) (node (node (lf 59926403915789) (lf 1098979474215436310) (lf 59926403915789) (lf 59926403915789)) (lf 123159866687688) (lf 3211559) (lf 8855247890182446678046))) (node (node (node (lf 13356032135) (lf 8855446056262632734764) (lf 13356032135) (lf 13356032135)) (lf 1728707) (lf 7852597349) (lf 819744752848519196)) (node (node (lf 5704491029) (lf 1008923970718318656) (lf 5704491029) (lf 5704491029)) (lf 13758980235) (lf 130307497500845) (lf 100060793167926)) (node (node (lf 319523) (lf 1062950676525318156) (lf 319523) (lf 319523)) (lf 9003002018649834406084) (lf 1024123) (lf 711654507326717980)) (node (node (lf 385065) (lf 1071971071530221604) (lf 385065) (lf 385065)) (lf 8389402717) (lf 3195205) (lf 6641602578033813061672)))) (node (node (node (node (lf 1597575) (lf 9298239969427482083368) (lf 1597575) (lf 1597575)) (node (lf 16443154581) (lf 129756332228716) (lf 16443154581) (lf 16443154581)) (lf 6510338079) (lf 3359063)) (node (node (lf 111060205011083) (lf 8855256909476329340980) (lf 111060205011083) (lf 111060205011083)) (lf 56630687948871) (lf 7449927751) (lf 954849988058832926)) (node (node (lf 100615985488019) (lf 9298239993616737894484) (lf 100615985488019) (lf 100615985488019)) (lf 8707800064226900869260) (lf 132507192107217) (lf 138551552344128)) (node (node (lf 6715398561535624495238) (lf 8560181040999756775438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 135804250415255) (lf 3482023) (lf 85767141982236))) (node (node (node (lf 4630814725) (lf 8855247897879028072492) (lf 4630814725) (lf 4630814725)) (node (lf 101717107974313) (lf 1098992671441977412) (lf 101717107974313) (lf 101717107974313)) (lf 193520556802136) (lf 3211625)) (node (node (lf 918828892453707914) (lf 8265105214304626065460) (lf 918828892453707914) (lf 918828892453707914)) (lf 48933166964745) (lf 108807456308923179341512744) (lf 918841537910636588)) (node (node (lf 5972860937) (lf 936838891573641224) (lf 5972860937) (lf 5972860937)) (lf 131956429430984) (lf 8389566517) (lf 1135019267223158860)) (node (node (lf 128104447402121) (lf 9002893894868871446548) (lf 128104447402121) (lf 128104447402121)) (lf 6510288981) (lf 3473693) (lf 6420223629252828135454))) (node (node (node (lf 2617434119) (lf 8855337969871575646252) (lf 2617434119) (lf 2617434119)) (node (lf 4362592287) (lf 1099008065410072684) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3219847)) (node (node (lf 1006739465) (lf 112155421147200) (lf 1006739465) (lf 1006739465)) (lf 119310502109321) (lf 68726792478765) (lf 107214463828020)) (node (node (lf 1302559) (lf 1062963870396416008) (lf 1302559) (lf 1302559)) (lf 102762974726248130400632852) (lf 16577781975) (lf 1135023667417153620)) (node (node (lf 129753983254668) (lf 1107999867609726998) (lf 129753983254668) (lf 129753983254668)) (lf 778315) (lf 3391797) (lf 954849988058808350))) (node (node (node (lf 4899020807) (lf 8264952088618760306734) (lf 4899020807) (lf 4899020807)) (lf 97926681079912863791333380) (lf 7315693605) (lf 89620667285532)) (node (node (lf 117108525670547) (lf 1135030259721961536) (lf 117108525670547) (lf 117108525670547)) (lf 12249124504285601153092) (lf 9298226494919463764140) (lf 1135007169977540662)) (node (node (lf 88255274414894044026257412) (lf 936857583540027404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9003002017000365523092) (lf 1711436586065690716) (lf 6420241642551826022428)) (node (node (lf 532525) (lf 114361558679590) (lf 532525) (lf 532525)) (lf 8389369933) (lf 3162439) (lf 9297933724652820332584)))) (node (node (node (node (lf 1335443) (lf 783720898397323308) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 1098997068683182168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321431) (lf 3391835)) (node (node (lf 3020136461) (lf 954862082686713908) (lf 3020136461) (lf 3020136461)) (lf 127008023060679) (lf 6912794663) (lf 1080971123556745246)) (node (node (lf 118208171532423) (lf 7969624018563054534664) (lf 118208171532423) (lf 118208171532423)) (lf 61028197523471) (lf 132507057856721) (lf 963880284506996808)) (node (node (lf 1384489) (lf 1071971070053826574) (lf 1384489) (lf 1384489)) (lf 9076798002144061571222) (lf 3244301) (lf 1134992876326354972))) (node (node (node (lf 13221568645) (lf 8264961094718503436332) (lf 13221568645) (lf 13221568645)) (node (lf 12416630952) (lf 972891882009591878) (lf 12416630952) (lf 12416630952)) (lf 15101305049) (lf 3309935)) (node (node (lf 5301723143) (lf 9298239976024551850036) (lf 5301723143) (lf 5301723143)) (lf 57729259970569) (lf 132506789159081) (lf 1008900885470511148)) (node (node (lf 153937533632520) (lf 114361558433800) (lf 153937533632520) (lf 153937533632520)) (lf 102158438002440724053245970) (lf 134705544077493) (lf 117653516173379)) (node (node (lf 1044936279962468516) (lf 8707836061681529323540) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 794713) (lf 3440927) (lf 6641602572536254922782))) (node (node (node (lf 10134560903) (lf 9298077842039919706156) (lf 10134560903) (lf 10134560903)) (lf 1597507) (lf 1892547) (lf 3473789)) (node (node (lf 149534520999944) (lf 1135019264605519936) (lf 149534520999944) (lf 149534520999944)) (lf 8560262142083443769540) (lf 62129722466349) (lf 954870335466537012)) (node (node (lf 10671546511) (lf 8560262102494514708488) (lf 10671546511) (lf 10671546511)) (lf 119311307530389) (lf 1112522164304265398) (lf 1135024762163740739)) (node (node (lf 7449468943) (lf 972878685588357156) (lf 7449468943) (lf 7449468943)) (lf 1810635) (lf 3350935) (lf 8855355976573503766558))) (node (node (node (lf 110512261111943) (lf 95662746632238) (lf 110512261111943) (lf 110512261111943)) (lf 125907840344261) (lf 16443580645) (lf 1008895937198424092)) (node (node (lf 117110136283269) (lf 8265105225299742343240) (lf 117110136283269) (lf 117110136283269)) (lf 130306155323595) (lf 16175194347) (lf 5235040320)) (node (node (lf 8412490009117514285188) (lf 1098992667683880972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48934106488855) (lf 16510730462) (lf 8264916049926136627228)) (node (node (lf 925737) (lf 972891879862108198) (lf 925737) (lf 925737)) (lf 15101305037) (lf 3342663) (lf 8855220874082240544808))))) (node (node (node (node (node (lf 1138821) (lf 92364211748904) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1098986073566904388) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3359055)) (node (node (lf 900812293645844612) (lf 7822338317239982850094) (lf 900812293645844612) (lf 900812293645844612)) (lf 8412670172896167502018) (lf 16443547845) (lf 1080971123422527516)) (node (node (lf 954862087519248516) (lf 9298167931624653324364) (lf 954862087519248516) (lf 954862087519248516)) (lf 114912724033677) (lf 1974385) (lf 123151745310784)) (node (node (lf 88859811084653856798556166) (lf 936838891976294414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103367511432038939215151126) (lf 16913400032) (lf 810733699129049116))) (node (node (node (lf 1409359877) (lf 6715425585324827770924) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 936857587298123844) (lf 135802102669479) (lf 135802102669479)) (lf 1826975) (lf 3440993)) (node (node (lf 112710479093899) (lf 8855337974269622157364) (lf 112710479093899) (lf 112710479093899)) (lf 8486466154191170060422) (lf 16040911047) (lf 918841537642201128)) (node (node (lf 963870386419851410) (lf 828743704423596040) (lf 963870386419851410) (lf 963870386419851410)) (lf 123709085556937) (lf 16577896691) (lf 112163272900684)) (node (node (lf 57727112241161) (lf 936838892378947604) (lf 57727112241161) (lf 57727112241161)) (lf 5973401685) (lf 3375385) (lf 9298077833243826683932))) (node (node (node (lf 13221798021) (lf 94563235004460) (lf 13221798021) (lf 13221798021)) (node (lf 1482925) (lf 1107999870830952518) (lf 1482925) (lf 1482925)) (lf 1843417) (lf 3342711)) (node (node (lf 96217938911371) (lf 9298167919530025418806) (lf 96217938911371) (lf 96217938911371)) (lf 110514274869385) (lf 1080992018976014504) (lf 95668450885678)) (node (node (lf 10478164980977407000588) (lf 7969876220142187741192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14430134419) (lf 1135041811574325428) (lf 138551552344142)) (node (node (lf 3020201997) (lf 936838892513165334) (lf 3020201997) (lf 3020201997)) (lf 123709622493385) (lf 3309861) (lf 783713200876404766))) (node (node (node (lf 13355835527) (lf 8265105209906579554348) (lf 13355835527) (lf 13355835527)) (lf 1614019) (lf 1990819) (lf 734173611149213724)) (node (node (lf 1220629) (lf 1008922871206674496) (lf 1220629) (lf 1220629)) (lf 1663051) (lf 130307900154029) (lf 1135006073083625524)) (node (node (lf 1835166) (lf 936838891842076684) (lf 1835166) (lf 1835166)) (lf 134704738771093) (lf 206716105818200) (lf 1135030264486920288)) (node (node (lf 15973343374) (lf 972891879727890468) (lf 15973343374) (lf 15973343374)) (lf 1810525) (lf 3522881) (lf 8855401012569777553438)))) (node (node (node (node (lf 1138823) (lf 1080956277062484008) (lf 1138823) (lf 1138823)) (node (lf 12416622741) (lf 1098987173078532166) (lf 12416622741) (lf 12416622741)) (lf 1826911) (lf 3391829)) (node (node (lf 9597722763) (lf 8855446057362144362542) (lf 9597722763) (lf 9597722763)) (lf 8412670172895966150788) (lf 7986815079) (lf 86865915412510)) (node (node (lf 5838659591) (lf 1135039055815114830) (lf 5838659591) (lf 5838659591)) (lf 130305886822541) (lf 1657386792662171752) (lf 131948912074816)) (node (node (lf 96218610196615) (lf 1044936278150021134) (lf 96218610196615) (lf 96218610196615)) (lf 135804653084887) (lf 3350935) (lf 8855256896282189807644))) (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 135252279746726) (lf 1044949475913433156) (lf 135252279746726) (lf 135252279746726)) (lf 1585320401457348696) (lf 3195235)) (node (node (lf 774704907278172292) (lf 1080962874132250676) (lf 774704907278172292) (lf 774704907278172292)) (lf 57729259987013) (lf 15503777959) (lf 819749701120606252)) (node (node (lf 1543675913) (lf 828744803935240200) (lf 1543675913) (lf 1543675913)) (lf 123159329734856) (lf 2007157) (lf 1008918473160097859)) (node (node (lf 92919941079177) (lf 972878684514615316) (lf 92919941079177) (lf 92919941079177)) (lf 5973401673) (lf 3375389) (lf 8855401011470265925660))) (node (node (node (lf 4764803079) (lf 1080958476085624876) (lf 4764803079) (lf 4764803079)) (node (lf 2072733) (lf 1071975472529522776) (lf 2072733) (lf 2072733)) (lf 1892581) (lf 3506553)) (node (node (lf 95667109314694) (lf 1008916274136809536) (lf 95667109314694) (lf 95667109314694)) (lf 119311039013061) (lf 16040943819) (lf 1135002771931029550)) (node (node (lf 1286293) (lf 8560181037701221892104) (lf 1286293) (lf 1286293)) (lf 64327135043605) (lf 16577880279) (lf 1080980466318344259)) (node (node (lf 11611185293) (lf 936856484699471894) (lf 11611185293) (lf 11611185293)) (lf 123159866671304) (lf 3260711) (lf 9297969747952281223198))) (node (node (node (lf 7305658333200028598407) (lf 9298239971626505338924) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1613893) (lf 7047258181) (lf 89620667170844)) (node (node (lf 5704687637) (lf 1080981565829988416) (lf 5704687637) (lf 5704687637)) (lf 1053954476615417994) (lf 9298240007368016167116) (lf 1008906378532118582)) (node (node (lf 1351843) (lf 7305793435686459179020) (lf 1351843) (lf 1351843)) (lf 8117540287063797563540) (lf 2072701) (lf 8855148809891132719132)) (node (node (lf 532527) (lf 1098992669294493732) (lf 532527) (lf 532527)) (lf 6510321693) (lf 3227973) (lf 774711499179786280)))) (node (node (node (node (lf 1204363) (lf 6641611587432091074604) (lf 1204363) (lf 1204363)) (node (lf 1098979476296204436) (lf 130855843856494) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6376054863) (lf 3424599)) (node (node (lf 1155085) (lf 900818886352961588) (lf 1155085) (lf 1155085)) (lf 47834057990151) (lf 7449927719) (lf 954870333990141982)) (node (node (lf 118208171532435) (lf 9298167937122211463254) (lf 118208171532435) (lf 118208171532435)) (lf 8707854109071898132620) (lf 16175194345) (lf 918844288233209928)) (node (node (lf 8486285992611741450374) (lf 972891878251495438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 135804116066455) (lf 3514795) (lf 954848888547180572))) (node (node (node (lf 9463472261) (lf 9297969755648862617644) (lf 9463472261) (lf 9463472261)) (node (lf 101717040857256) (lf 1107999870696734788) (lf 101717040857256) (lf 101717040857256)) (lf 15101321433) (lf 3309929)) (node (node (lf 918828892453707908) (lf 8855401024664405458996) (lf 918828892453707908) (lf 918828892453707908)) (lf 57729259986953) (lf 132506789404841) (lf 954857689941966892)) (node (node (lf 153933104447496) (lf 936839991085285384) (lf 153933104447496) (lf 153933104447496)) (lf 1728595) (lf 7852433461) (lf 1135019269370642508)) (node (node (lf 128104447385737) (lf 936857584076898324) (lf 128104447385737) (lf 128104447385737)) (lf 5973385289) (lf 3490077) (lf 756691603112132638))) (node (node (node (lf 4764917767) (lf 7822338316140471222316) (lf 4764917767) (lf 4764917767)) (lf 4228309023) (lf 1876131) (lf 3391869)) (node (node (lf 122893) (lf 954875276826345536) (lf 122893) (lf 122893)) (lf 128106595131529) (lf 59930564993069) (lf 918841538447507508)) (node (node (lf 10551960965571011592206) (lf 1071971069651173384) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 102762974708232082422267924) (lf 16577781943) (lf 1008923970718318659)) (node (node (lf 1433647) (lf 828753601907441700) (lf 1433647) (lf 1433647)) (lf 680011) (lf 3424565) (lf 1080950779504230430))) (node (node (node (lf 335881) (lf 8855247898978539700270) (lf 335881) (lf 335881)) (lf 97926681115941660810297348) (lf 7852564549) (lf 954852741669879836)) (node (node (lf 117110136283283) (lf 1135039055815114816) (lf 117110136283283) (lf 117110136283283)) (lf 12249052438445024641036) (lf 9298240007367613317292) (lf 109955995164736)) (node (node (lf 99517413531813) (lf 972891878117277708) (lf 99517413531813) (lf 99517413531813)) (lf 9003002018649834291348) (lf 16980549869) (lf 6715389547731715719196)) (node (node (lf 7583834157) (lf 1044936279760633894) (lf 7583834157) (lf 7583834157)) (lf 6241755165) (lf 3211591) (lf 783718698434543656)))) (node (node (node (node (lf 1597587) (lf 7895990184446622285868) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 1108004267937939544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843423) (lf 3539291)) (node (node (lf 5167620109) (lf 963869282075672628) (lf 5167620109) (lf 5167620109)) (lf 118210990497927) (lf 16040927463) (lf 1134996726899245086)) (node (node (lf 118209782210711) (lf 5534662808028219293704) (lf 118209782210711) (lf 118209782210711)) (lf 12322848423038629232654) (lf 16175177937) (lf 1008916274136809539)) (node (node (lf 2751782949) (lf 1098992667818098702) (lf 2751782949) (lf 2751782949)) (lf 9076770979996205891734) (lf 3457297) (lf 8265042150715703230492))) (node (node (node (lf 10000375941) (lf 8855256905078282829868) (lf 10000375941) (lf 10000375941)) (node (lf 12416614568) (lf 1044949476047650886) (lf 12416614568) (lf 12416614568)) (lf 15101305041) (lf 3342703)) (node (node (lf 3154370575) (lf 1008906378532094006) (lf 3154370575) (lf 3154370575)) (lf 57730333745161) (lf 1080992019110461640) (lf 1008913530458210348)) (node (node (lf 237595) (lf 972878683709308936) (lf 237595) (lf 237595)) (lf 14430150867) (lf 1135041812513980628) (lf 117660831105102)) (node (node (lf 1044928033423917192) (lf 9002983966861419020308) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 729161) (lf 3473695) (lf 774706001621647390))) (node (node (node (lf 11208302727) (lf 1080958476085739564) (lf 11208302727) (lf 11208302727)) (lf 565315) (lf 1892515) (lf 3506557)) (node (node (lf 1543675923) (lf 117653516173376) (lf 1543675923) (lf 1543675923)) (lf 7969930299079227113608) (lf 68726792429645) (lf 963869282075697204)) (node (node (lf 14966579343) (lf 936826797213990924) (lf 14966579343) (lf 14966579343)) (lf 134704470319301) (lf 7986913385) (lf 1135024766928781398)) (node (node (lf 61026049777679) (lf 1044936279626416164) (lf 61026049777679) (lf 61026049777679)) (lf 1827027) (lf 3375425) (lf 963857187447881758))) (node (node (node (lf 110512261111941) (lf 1008901980485582894) (lf 110512261111941) (lf 110512261111941)) (lf 112713432342661) (lf 15638241477) (lf 1008892084880957468)) (node (node (lf 810733704834072708) (lf 9298239987019668127816) (lf 810733704834072708) (lf 810733704834072708)) (lf 114912724082829) (lf 16175194287) (lf 13086867520)) (node (node (lf 8412526037914533249156) (lf 8560262104693537964044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 65426915254295) (lf 2072817) (lf 8855211860285916020764)) (node (node (lf 925761) (lf 1071971071664439334) (lf 925761) (lf 925761)) (lf 15101304989) (lf 3391821) (lf 810740296198815784))))) (node (node (node (node (node (lf 1204357) (lf 1008898681950699560) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 114362498351174) (lf 64324987297813) (lf 64324987297813)) (lf 14832738461) (lf 3408207)) (node (node (lf 109962438189190) (lf 9298077843139431333934) (lf 109962438189190) (lf 109962438189190)) (lf 7822338331541218279556) (lf 16443547813) (lf 1134996726765027356)) (node (node (lf 1237015) (lf 9298239989218691383372) (lf 1237015) (lf 1237015)) (lf 130306960662733) (lf 62129856946281) (lf 123158389325888)) (node (node (lf 88859811120682653817520134) (lf 936839991487938574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 119311441748167) (lf 3162371) (lf 7822230220953321111580))) (node (node (node (lf 2483101701) (lf 810742495222071340) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669463) (lf 7969885260326791331908) (lf 135802102669463) (lf 135802102669463)) (lf 1843297) (lf 3490145)) (node (node (lf 112710479093893) (lf 8265060178308352278580) (lf 112710479093893) (lf 112710479093893)) (lf 1035945575395639430) (lf 16040911015) (lf 1008898681950724136)) (node (node (lf 963870385950048390) (lf 936830095480487944) (lf 963870385950048390) (lf 963870385950048390)) (lf 132505178579145) (lf 16443662547) (lf 954875284275494988)) (node (node (lf 2751766537) (lf 9002749779680795328532) (lf 2751766537) (lf 2751766537)) (lf 5973401685) (lf 3408153) (lf 8855392004271011168284))) (node (node (node (lf 1105927) (lf 954857684640202796) (lf 1105927) (lf 1105927)) (node (lf 1482909) (lf 8560262136579375169606) (lf 1482909) (lf 1482909)) (lf 1843409) (lf 3375481)) (node (node (lf 96217938911367) (lf 9298239977124063477814) (lf 96217938911367) (lf 96217938911367)) (lf 128107668906183) (lf 7449976939) (lf 107214061174830)) (node (node (lf 1279072873654468628) (lf 8560172030501967134728) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16309182611) (lf 2023543) (lf 1008922871206674499)) (node (node (lf 7315234853) (lf 114361558548502) (lf 7315234853) (lf 7315234853)) (lf 123159866687700) (lf 3326245) (lf 810734798640676894))) (node (node (node (lf 11208417415) (lf 8855401020266358947884) (lf 11208417415) (lf 11208417415)) (lf 1630403) (lf 8929278100447367282850) (lf 774708756574732316)) (node (node (lf 1946329107) (lf 1080980466318344256) (lf 1946329107) (lf 1946329107)) (lf 5302231115) (lf 132507057823949) (lf 1135014320561684532)) (node (node (lf 1835164) (lf 7969732107153134878732) (lf 1835164) (lf 1835164)) (lf 134705007206597) (lf 206716105719896) (lf 1135039058432458864)) (node (node (lf 130853629116558) (lf 1044949473765949476) (lf 130853629116558) (lf 130853629116558)) (lf 6510321749) (lf 3547567) (lf 9298167906335885885470)))) (node (node (node (node (lf 1204359) (lf 9298113868637915480104) (lf 1204359) (lf 1204359)) (node (lf 16443187381) (lf 118761215950936) (lf 16443187381) (lf 16443187381)) (lf 6510338135) (lf 3424597)) (node (node (lf 13624254603) (lf 9298167915131978907694) (lf 13624254603) (lf 13624254603)) (lf 1630279) (lf 7047274567) (lf 918841536971112478)) (node (node (lf 5838921751) (lf 8265105231896812109908) (lf 5838921751) (lf 5838921751)) (lf 8707854109071898132676) (lf 132507192107241) (lf 138549404860480)) (node (node (lf 100616656707719) (lf 1098979473678565390) (lf 100616656707719) (lf 100616656707719)) (lf 135804250415303) (lf 3416479) (lf 900805692213428252))) (node (node (node (lf 4630618117) (lf 7896017206044386557996) (lf 4630618117) (lf 4630618117)) (node (lf 135252279746710) (lf 1062963874422947908) (lf 135252279746710) (lf 135252279746710)) (lf 193520556818524) (lf 3309923)) (node (node (lf 918820095354028164) (lf 8265096207105371308084) (lf 918820095354028164) (lf 918820095354028164)) (lf 40136939708425) (lf 1908841) (lf 94568939257900)) (node (node (lf 5972877333) (lf 936831194992132104) (lf 5972877333) (lf 5972877333)) (lf 131955422757064) (lf 8389566579) (lf 1008918479804039244)) (node (node (lf 101716168335497) (lf 1098979474081218580) (lf 101716168335497) (lf 101716168335497)) (lf 729175) (lf 3391773) (lf 8855446047466539712540))) (node (node (node (lf 2617368583) (lf 1135001672419377196) (lf 2617368583) (lf 2617368583)) (node (lf 4362592311) (lf 1098997070293794904) (lf 4362592311) (lf 4362592311)) (lf 1925349) (lf 3539321)) (node (node (lf 95668115988618) (lf 1080973869248479296) (lf 95668115988618) (lf 95668115988618)) (lf 114912455598217) (lf 130857723322570) (lf 98966985769012)) (node (node (lf 1286285) (lf 972891877848842248) (lf 1286285) (lf 1286285)) (lf 102762974726248130400632900) (lf 16577880247) (lf 1080980471888609364)) (node (node (lf 15906218149) (lf 936857584211116054) (lf 15906218149) (lf 15906218149)) (lf 778333) (lf 3309863) (lf 918821190502973470))) (node (node (node (lf 1122313) (lf 810743594733699118) (lf 1122313) (lf 1122313)) (lf 46734412161093) (lf 7852630117) (lf 85766403784732)) (node (node (lf 46732801187861) (lf 1135024762163740736) (lf 46732801187861) (lf 46732801187861)) (lf 1679437) (lf 9298240007368016167084) (lf 1080963977066709046)) (node (node (lf 1368227) (lf 7969876222341210996748) (lf 1368227) (lf 1368227)) (lf 9003002018649834406036) (lf 14020088513050675347548) (lf 756690503600504860)) (node (node (lf 925743) (lf 1107999868549251108) (lf 925743) (lf 925743)) (lf 8389369941) (lf 3293509) (lf 8264916056523206393896)))) (node (node (node (node (lf 1335435) (lf 6715398563727063498796) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 134154378739828) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3539287)) (node (node (lf 1946263563) (lf 918833285130879028) (lf 1946263563) (lf 1946263563)) (lf 98531217821732469624815622) (lf 7986798663) (lf 1008893184392585246)) (node (node (lf 118209782145171) (lf 9298239994716249522262) (lf 118209782145171) (lf 118209782145171)) (lf 8707854107422429315212) (lf 16175194321) (lf 109964249645128)) (node (node (lf 8486322021408760414342) (lf 1044949472289554446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076798002144061571270) (lf 3547567) (lf 963856087936139292))) (node (node (node (lf 10000343173) (lf 819749694476828716) (lf 10000343173) (lf 10000343173)) (node (lf 12416630964) (lf 8560262135479863541828) (lf 12416630964) (lf 12416630964)) (lf 15101321425) (lf 3342697)) (node (node (lf 1171471) (lf 8855446060660679245876) (lf 1171471) (lf 1171471)) (lf 57730333745221) (lf 132506789388457) (lf 954857684640227372)) (node (node (lf 153937533648916) (lf 882806691161735176) (lf 153937533648916) (lf 153937533648916)) (lf 5839167571) (lf 68727329169461) (lf 116553870327875)) (node (node (lf 128105521160329) (lf 972891878654148628) (lf 128105521160329) (lf 128105521160329)) (lf 729173) (lf 3522845) (lf 756691604051656734))) (node (node (node (lf 4765048839) (lf 8265060173910305767468) (lf 4765048839) (lf 4765048839)) (lf 4228243487) (lf 1925351) (lf 3416479)) (node (node (lf 122889) (lf 1008918473160097856) (lf 122889) (lf 122889)) (lf 119311039013001) (lf 68727060930637) (lf 954862087988478004)) (node (node (lf 10551960982613777399830) (lf 1098992667415445512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 102762974726248130400518164) (lf 16577650871) (lf 1080981565829988419)) (node (node (lf 3154436111) (lf 936839992964333604) (lf 3154436111) (lf 3154436111)) (lf 104576584825608356753915930) (lf 3359031) (lf 1134993975837982750))) (node (node (node (lf 598025) (lf 7527091332868290822190) (lf 598025) (lf 598025)) (lf 97926681115943859833552900) (lf 6778560549) (lf 954848888547205148)) (node (node (lf 117108525670533) (lf 1080973869248528456) (lf 117108525670533) (lf 117108525670533)) (lf 12249124504285601153036) (lf 1957999) (lf 112155286855744)) (node (node (lf 95119098552453) (lf 1044949472155336716) (lf 95119098552453) (lf 95119098552453)) (lf 1761367) (lf 16980549853) (lf 774704902110019612)) (node (node (lf 925741) (lf 936856485773213734) (lf 925741) (lf 925741)) (lf 8389369885) (lf 3260743) (lf 783718699374067752)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264925065921484406828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 1099005864776204392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101321375) (lf 3318163)) (node (node (lf 5167751181) (lf 1008905279020466228) (lf 5167751181) (lf 5167751181)) (lf 1035945575462789314) (lf 16577798375) (lf 1134993975838007326)) (node (node (lf 118209782145159) (lf 7305550239107557474312) (lf 118209782145159) (lf 118209782145159)) (lf 12322920488879339945998) (lf 16175145169) (lf 1008916280780783688)) (node (node (lf 22542605918217) (lf 1107999867072856078) (lf 22542605918217) (lf 22542605918217)) (lf 9076798002144061472918) (lf 3522833) (lf 8855337961075482624028))) (node (node (node (lf 13221601413) (lf 9297978762848117375020) (lf 13221601413) (lf 13221601413)) (node (lf 516147) (lf 1062963874557165638) (lf 516147) (lf 516147)) (lf 1843421) (lf 3457393)) (node (node (lf 5301854223) (lf 1080963973643763766) (lf 5301854223) (lf 5301854223)) (lf 114912455614661) (lf 1080992019110461608) (lf 1080958479508570156)) (node (node (lf 253979) (lf 1044936277747367944) (lf 253979) (lf 253979)) (lf 16309199059) (lf 1135041812513980596) (lf 123151745400899)) (node (node (lf 1044936279962468488) (lf 9003074038853966594068) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 123709622509781) (lf 3522847) (lf 7895981169550786134046))) (node (node (node (lf 13355786375) (lf 1135001672419491884) (lf 13355786375) (lf 13355786375)) (lf 581699) (lf 1990891) (lf 3539325)) (node (node (lf 10134659219) (lf 123151745400896) (lf 10134659219) (lf 10134659219)) (lf 8560226109437932765320) (lf 68726792233005) (lf 1008905279020490804)) (node (node (lf 122056462221454) (lf 7969633027961332547596) (lf 122056462221454) (lf 122056462221454)) (lf 121510599237781) (lf 7986913369) (lf 1080987063388209219)) (node (node (lf 131403384938639) (lf 1062950678135930916) (lf 131403384938639) (lf 131403384938639)) (lf 1827019) (lf 3408193) (lf 8265096195010743402526))) (node (node (node (lf 92368171745412) (lf 1080959575597252654) (lf 92368171745412) (lf 92368171745412)) (lf 117111478853765) (lf 15638241445) (lf 1008913529384468508)) (node (node (lf 954848892909928580) (lf 1080976068271784012) (lf 954848892909928580) (lf 954848892909928580)) (lf 130305886871749) (lf 16040943791) (lf 116553870237760)) (node (node (lf 8412526040113556504708) (lf 8707836057283482812428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 65426780905495) (lf 2072801) (lf 783712101364776988)) (node (node (lf 3691421747) (lf 891820490707484740) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3457357) (lf 7822230227550390878248))))))
set_option maxRecDepth 524288 in
private def p16840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e4f28133026226944e2814b02b6058a168c0d912ca035c4c28075004a11a44ec81b113ae04144f7812585a2278423a89ed0a4a2c944d2812d138a056c1c9822702492c9610883650a852bce06c896501ae2bcc4c24b21829602ba012c075004a2c7606c8964804b0094587c0d713092b7e0a58162858f128413382c6887710ec1af83cc858f0b1c56f402595e6009255dc15b019500964e2802513c60d9e250826702622c744f24025804a0d9c4eb4aaf84be0a5c1bb8aba892f097c10c8ae516360e7e57d85f886cf0d9c4f7810582d6125c02680d701b226144b28b210bf2187c2e78b1b030a085c10c81d5155e2712012c36713de05bc02680d701b226144b2808d164217d432985eb020a0084014802513c226941328aeb003e0c2c18080e107c605741cf41058946097c58784a313b22afc4e2812d134a00f40a58b15041a0412590c25f15ca2714579c15b14450b0e1338479007e0b0c18682888bf70c2c18083e286cf035c4c285fb13c60d9c4f289d9026227141ca822715e517ee59089d7164a279402580d701b226144b285fb13b12b0e56183e2964b2c844eb8b2f13b117ee598849b04be012c0b58b2503aa06142e885db0bf60a5c1bd85c713892cc624d825f042e089c58d89c50ba20dec2ed85fb052d2cbe06c896501ae2614046849b009605ac24f8b1305a2278421a8aef160706140ea80cc95df03644b2825f0b96174432985db0bd617ec1398275052e0bbc1bb8aeb155a2c0a21ac25f0096085c1138b1b138a172c32985eb15de04b401e89a485a3099423e82d1007e0a24145830b06020d641f1838d086a0f2a1b3c267093e0b1c1b34b2182de127c5904aeb807a035c5758984965b052c01e80ae965711d44f64b29829608442a0419782de065a587cb0f13c92c9e23e84c0964b02340664b2382622792590c9d90362089611281968a1f143c24e8502962309945884af795ee13b258fc39315692c3e58789d8963b0b1c1514b1180862c4258dc16b0936061a58cc4a3157d2c5e2bc89ea962b0d241b1827513c12c4e0108029004a26944f0836304ca11f4588c2d105152c3e55f813113892c360a58003001e0d8c07f4b0b888a0f1a584c393160f11141e54b05821e0a5a581c9ed069a2692580c003001e2bfe1b28afd8422040a57dc61f0b9d2ba6574857913dd2be60ec818495ef117c29e4af584ba11d41a5827495e7056c092439f81ae288c4c2439d873a0f741cf4a9580d62a52578c33d07350d86242836105a52bbe014827305de04b406b80d9134a2614575896495db00f4575c14b15ad2ba610c8ae095cf158c4ec821113d9008e013802312c92b9624b837f052d2b8e254805f05492b860b58adc95bf0e441524add8922014c0c3429f84ce0a7a16cc1b705b2021a2a2c065054504a61c7829e824b04a400781248a83037c07e44f58a8a11442a044f189ea113c2784adb864a0fec18c4a158a6614d4474498f891205fa4c6c08d0159262e292853e8a0f1494242853e8397262c4c68563131d05c656d8a1082d3284450a8507142500b60b4802d039605c256dca0f0ac6285a4cbc9990a16265a56cc16f033312ac0cc45d98c96176256bc08d015d288e04680ca943b288c2b18a1c9433157c50c4ad589660614569c0d10c612ae60078ab8869f0d3c568c6590c1f192c30742d384ca0b4c01d828a8cab097c0b585c90be6061c2a4829682e705a454181728c9319542c7c58f0c4610b22c8c5910c912b3e1f5856e959b09741394acb82d205c205ac52707c502ce059800501692b261ff827906212b1e09f82550212055a061c13f04ae030c0ac410189be15ca044c101000e0412043c0890006021a562c043050d2b0e00a800f0846032a153c069054d16a632585a8854f099c1ca84a9054d2b0623e8284957f05bc11181b1032d0d9e1c782a486bb0d741b383e2957b056c55dc123157300540654ab7888a059255ac0df024d2ace19e83e29563122402282888bdf187c2f74aaf82b6048400a80c8955b14942ad4a9f89422a9a2e3c15b153d16362c685c6955702440654aa984ce0a82553c26705452a962ba85849537129425681e2952b099c54d45b9952a16e2551c31d1543164c2de456f8ad615ba54fc0cb002a048254ec199094e12ac2bd4a9b895a0a8a54cc16f03312a5e0a081668c0b181454ac6610c412a4e07b80f3003d2a461ff836c951f099c1534a8d84ce12b4153464387f60c94188459b8c86166a545c8d70b022362482c9050afe16044834905920615f44824a898cc218122d0c6390b412a1e1fd83108c27198430946098b5e188a2c9c5930c112a1652d86228c2b164430a4a838bde187c2e24a818baa192c2d84a7f8baa192c32c44c5893e12f2261c4c3089a131253ec5950cb918fe2c9863e90a707f40f9885294f70bac1f14a5f8ad6297a53cc005019529de2b583f714eb14cc2b84a7394c60962538c5df0b5f195c2d745d38cae174a537c26904d60f8a536c3a5066e0d4a535c0e50a5a0dba534c0690545299e1fb84d90ae5299609e83f7028d298e52d85de8b331664309838494c307fc10e4a5f87ee15c22f2c5c101a319442e440cf819e003406845978b2e179252ec33d06dd296e32b865494b301640654a578bba16d633085b88b2b16542da4a55882210ba219c2e9061d10c621983cf0861) (ReplayFast.packedGroup 6 0x125c16989ee83bb276401181af044a0772285c05b00fd0c6e011822513de06bc02e802513c6123c12f829715ca0ddc4e2822306350d8e011802508d611b44f6836113c101b64f0836300d9089602e81af04490b4e012848f0346122c4f58ae905a6176c2e840478346011a284c023006e009402d80df15fe27b42ae89ef044e2c7a168c023004a11a423682d0889300942bc89eb02d6123c0d1850903b2122c0c284490ba2176c31e84f8898f0164040448d800a0332169c025091e18dc169448b82d607642848ad487132b4c259431b8046049c003807e861b016c55e430b94f201fa169c28b096508960b7822485830e445834129895204a2114c25d04e9061e0b581868333019c0b782290331008e49982c100450b1e012857913d6122c28484f9089212ca160c025026204cc4ec89c5134a037c2b189ed042203644b2803d0533052c07e41258ac227ba014c16b15f1008e49980230052269409689c500d22bca014c02313ca00a44ec8125071e07764f780250aba27b4108823c824b27944ec8023126600940ee8459089a12a4592812513dd077606b898503570194547402380462792064c58f0c19008e49989e3009a009415a848f04be00a40d5802313ae276414c8377052e17e430f85cf05a62c6a011c93303ba00944f18933009a0a642578107025a269401180c905bd08962558224853324cc14c81dd83ba271214cc933004a12bc09689a5160e0b7c1b18b0a851700942848b168473132c1f140298052271449981dd81ae03644c2896500d7056c0a7816280932c244f74029804a12bc0de8933035604b44d2804900d612b455382a905822784236818907860e3c4f7848d005212cc2ae85050a1627b455289e8805300a4012846d04ba18cc32985eb04e60bbc06c8aeb12c906260358a8c824b15744f64049926604b44d28049020e009425781bd00460b7c1b18b0b0193010c132816f01ae03644c2896500c60234575801f06160c040708ac2804700944f182b5091e097c0d5843b160e0ddc14b85f90c3e18d409280c9004200a401189e104ca0d8c562828b061a11a402389e8819300944f1848f04be0ad41bb82970bea194c2f5816f01920f3406b80d9083626144b28a6f0742018c046803d068a007a092cb0708760e341c48a6f07c60494014802313c20d8c1808ac4824b0094247825f056a2c1c1bb82970bea194c2f580c900d9041624084c9155d011e28584b2804b279c02384a104ce00941548105053224ca082c1050342279c02384a104ce00941548239024a041410c831b13dd060e03482c6824b00944f3812508f627b4082804b02d6011c25082a9031201944c281d7030617442ed864503ba27bc24c8523053e0ddc2a5435b86b60f8a0eec9e7024a11f44f08025057207744f2412593ce011c2508267004a0aa409289e5026208e653489c4824b04140b5804b098e27bc24c81870b96194c31680250552279c02384a1097a27640c48069138a04b44d28b01047227b44f0852308ea097409244c7804a0aa44f3804709420b644e2831b83ba2c8a16cc26700d20e5415241dd93ce011c250826703ba0092082c9e7008e12841338025055204144eb42a387fe0dba14cc05f0545077615481288313011c01282a9153e279a082c06b0545011e263804713c6097c4f382991266016c02e8059138a275c4c2816b0936041424e849f13d627bc0ee831b06fe08640c44105804a279c14c893313b206dc4f1810513c20aac16c89e4873f054c0a0816286eb145425e41258896145428c81248533278c01282af13c20acc4f284c713ce08e44d2812d06ea27120c4c189073e0a62263c9e3004a0aa44f389d9098e279415982ab126627840db803b0109131e4f382d912662bcc4f38025055e278411c89a5025a271211cc47d0471048e0ad8122886b001455d434b8726269211cc363162101b622283cc804b00940368065130a017c06b893280db00944f389e313b201b402e89d700b226140eb804700b6271424d816b036e097c001800d05b227941bd82970bea17e4329861f0bd6173c0c48217043208e44f7849f020a278409789a5042227b457a834b08ea00bc138896505de2c82169c21704750b4616882d313c101b64f38025126601b41bac061161d04964f584c713d101b61ba89d7008e27144f1893300ea125c4f7849f02622794589812d134a01b424d89d904be000c00780d912ca04940a58b0d01fe278406484350bd22bbc3288b1b0be62c121bac93300c62c3a064c2d1162900964f3802512660dd40644393806e0202064c0251266279c4f189d9036e01fc1c98b190192275a557c57509d90e4e012893313ce27640db807f006e269416c89e5025e2712064c49b00ae05ac0028007006a259406a898502b603240908aaf03aa085c1c985f886eb099c25082cb05450dc61b883d906e92afe0978abe95f709941454abf934a128e01b807e87272bec0c44367889e140a1b2c03500fd0b0e01a8080820b0b54593402593ce2c7408289d9004a0d944e282c713ca04cc4d2803d05862ca44f642c388de11d44f482c313c10d961b38105820a278a168c36306ca2cac4f0410581ae03644c2896507260b4406c896501ae261403a802513b204944f7810513ae128c55f89c5025a2694106823c824b11a409242d181b2259406b898505a2)) (q (ReplayFast.packedGroup 6 0x2a8c0aa4111808604424eec05b156923ee1de83bb075e23ea4ecc48115ed275e0018aa687130e240b549d5806611dc56549c58aae08c22f2c5e51595269601a80ae931f295c12c498587ee0d8a4b2c34b0cbe0d8a287c4c90a1d18ee0218540809b01340c242d985b218ea499c25304b1139e0858154814302840a444e189c2139c2334661890612041b546578bb2178232ac3ed0bd5194e08a811b003d19461ce83a1067a0f32327c33d07820db2325c26504d20c3a322c3e905ed190617182dd09422a3a31ec41107da18d4304842e8c7302fc0ac85b908610cee19d862a8c6f0a6c16d43df87c20f7c1cd463581360522319ca2d12a20abc51e46318316079a317c48702fd18b61f583948327018c0c942a185421962314c3f306c5189e0c581e28c3f0f9c1d9842882030fcc080461d847e082a17bc2e705ed0a863078352850b0a14150461b8cbe175230cc5370719172e2b285cb0719183618682f28bcf179c1c6460b890a0142300c34b0c2117fe2cb864e87330cf41cc45fd85ce0c7a2fcca5b159d17de1d484308be712a414f45eb81d2051a2f3ca7f0415176e1f785d78a620e322eac53114bd174626f87b08b9f043c10e45cd8b920bd22e5c5910cb1172616885b2861b0c3432e45c78cb216442b445bf835e0f8a2dbc65b05a20bda2d5c5af0b4d168e021846c89130104244459f890214fc22f84ec8b3b062c0f0449b893605aa1a3c063068d048e03081228913038407e406d80ca01b20cac06303290e2e244838a82f71224022817a892b00fc092438b808a2bea1c3c38b070e0f8a014c4950051163e0348a9e899f0ba4267458b891a02022c4c48702f9161e02b849b00510dd624e83748ae700e4040457188ee2b2c541822882f705f4122817a8ac712240be454b807201fa18cc44706650c4e18983db06310d7e2748520868f077c2538a98832b077c0ca40e3868e038a1adc35f06b50da621682890c4504461b481108a8b109c0b2454388f212fa292c4a5151d148e1fc836c8a130fec18740f581ea038a259c1d702d512b601d805f0101068e4ee81a313a9125e1b683e10621123e02f8aa8891710940af409385d6024a02ac4a500a911b62418050889714542614195894e0652224c0610b8d10d60b78a9c852f157450c41018ad604020a3c13d028d056609f8158829304f40a44143827a050a0a2c13d028909c612e827084ef097413b4157827e055a0aac13f02a9061612f829682d705ac0c243d78ad6299a1cac56b14e90e362b5857086c715ac2b943618bce16fa1a5c5e70b6d0cee2f3859e863718a4313430d8c521802176c6290b5509d62ed8274850b187c14242d98c3e17e2168c6410bfd0b26320859c858f192c2ea42898cae0a22160c6570bf90a2e330828a854b19842eb42878ca60a1a000c65100010a86317844a851b18741eb428b8c320f5a144c61b07ad0a1e305833a8003161c00042858b12000213ac58b000109ce1338ae2844f099c2a2422582da263a016c4730059030e20c80c284470994560419582de06520d7c26905d905fe0b6817e82fb05b40be417b82da05ea0c9c16f03250496132828682230994146405584ce0a92028c265051101261328284808f12a416c402584ca2ac2011c02513c6011c011804900b601540288985086a01fa02ac02513c6011c02b89d700a22614011804900b601542e3811d0316033a02ac023004a278c0238051130a0c340244053867a0e5a012c023009200944f282c90581009602480250ac2158c4ec89ef13da0e542548227155901264ec80230092017402989e500aa044402340558046014c4f2804900ba271402a89e3022312b41648aa680a7008c02481af00ba2afc4e24049938a008c01289d702d6014c023805f13b201244f2812f134a068c0928add0ba2176c31b8111004a068c023849100460aa416289e108da12cc2b0828b13dd0496012802300a6011c02f81a300922794248816b043227bc2548125130a075c0c285d10bb618dc31e8aa705520b1a092c047004600dc02f8025092205ac04081a305520b144f0846d051612cc31986310ca619442f585c91606008c01b802508da097400a808d12ca00bc13a8af506922bf44f64111954e009425481248093008c029804700be0094164804913de08640d18ae10b9a18e42d18223069603740888153156d088e01182c900be099c1bb82a0820b017c553406d894a2a9a024c2c904ce0e3c5714047804600944f1806d008e0aa415882ad13ca27841b089ed0aba0122023c9e3004600944ec804713ca15844f782250892275a023c06d13b214244d28363004a278c247825f00460b444f7855d13da0d844f080310446275c0d1848b0caa27ac32885e90c6209cc02384b305de27a4282810485a71324276422380da276401181af044608ea168c36313b200944f1848f004608944eb81a309162c5a036c02513c6008c4e2806d134a04bc4f282d105520ab44f0803b06c227b42ae89ef088a0f2c1c6808102ca01640af42d1938a01b44d2812f13ca0d8c4ec80dd13c6008c16989d7063608940d785f713de18e41bf85a3088a08ec10b811103bb054c0b2406d93c600940ee82a905620ab403689e483bb27144f1802503ba275c0d1849713de0b4c234846b08da0b444f689e113ca0da42928ae70a850b4e4f180250346) (ReplayFast.packedGroup 6 0x25426888f9173f27a438c464b84d20994325831109a22ba604a8ae8973b099c13282b314492b361a682768aeb12042ba898a92cf11c44b3460b86da182c1b74389834a012c1c4405d80ba01fa4b3c02f12cd048e55c812292cf0bc456645b9838e2b2a248c00d035d06b60e389668107017401c81ad01050e26248838888ef02fc2dc417388ee05ca5cdc5af14c92e661fc836a87b70f841ed836a9203218426f8900966f106c1cc4a6d87fe0daa0b9c17304ed0f9e0078b3681930f9c20780c914d929761fc83bf14b92e5e1fb8429150a297a5a2c6230b5e296c4f18985012a2d1211cc661047213b25caca1d0c552e4e18d8b91877610c25c7c259171b2dc42f14b8b89420a7a29bc40f075210b2150c55d0a6e0a820a2c3f502892e260138022941709fc07a801e93cb29c40a4495f8b5e27aa49cc25313c9248e06b80d51231246e48d892301b2257a49bc937055a24e2501ca03055e282a5b9cb7313292e0e4a28b8312b5246e06a80d712352e1e1f083db06dd03d61a080f482570d040954a4780ee04e251bc2bb1455289e5138a37055e291a5c2ca27128a2e0e156894a944f0ad415d8a268ee72e0c3bb81ed0ee52e0e0f981e90efd1aae0f981ed0d552e061a1854d073522162ed888496ff28ec52482b5129d2df6241804896f7153c1164b79884e059a5bbc09d0eed2dd61f583e911b52dce06b894e8b73104c129842f0b7205625b8c31b0861191e323861307012dbe1dd8566954700345514b3b8a6a2cea5b3c3f50bd52bf612a8afc890f121c29f4b5b96ce2d6c45c4b678a662d9a185c05906152db601a8ad68197001400180ca96d72a9403f4b6988462bc25b3c531115d2d960ad839a95fb16ec2ec81ff15f9195e57c8657043d086e0ff824f15f2195c10d4b3b96762d025b1c091035d2d8600a800f01992d7e29a8a6c96bb113c29f4b5b8a6a2442561c3af15852a0654085ea841303a410485ea96b300f407e4b57802a001c0574b558a6e0fbc07685e694fb2d0453e855c96a729c42f54b3b81de2cea5a8c3230e7d18be0dd862f037d0bde1fa82f6969f02dc58a4b1f963e16c2317c0390c5d2d3653b8b4295a72b4c32d4b4b88f612fc22c853e969311fc0e94b4781d2050a5a2c4d1062529a61938a6894ef0d2c32f8a7696870fdc2f54b4187e203bc0a34b3f806e03f22b1c22114fa1862163c44d0a7d01160228562841316c41638208967b11ec29f4b3b9502082a00bc017001202ba59cc26b04ca0daa069c9691276034c4c44a7989fe29e259bc00301fd2cd619f83e28163003400180b096670a0c07d8a9091f30ffc18b83e106e502961de83b711f1024e052809295c72b8c425455b88be115c2ad4b3187820cf4597c27915212c9e59388de965712042774b2989fa0792593c30d11ad2c9619e83c107fe09e41b541978232044c00f4067832e019c0f04a1f890a287a253c4b90665065e0f281e1094e065a559c3ff1565243e1db890e95bb041c56e4b23953a02022e7c5490b9d2c861a283e2963f16a409b472b8e561cbc00f481f903e2af2090c06102412c7603a813a9637016403f4b1994c6297a58bc0eb0c352c56211811d02bd2c4e2128a6e961312745844a7194e209622d5c5ab02752c061b28035160127a61f889e8954b016402e81e08ff31fe45524b118846046c0af4145813a05122b7c3ef0add2c3e4e3893b025a26aa586c2ad12912c1604a8b0495d30fdc5744b0b94da2b442b74b09893e15ea54ec05b1539186e532834b0c352c1e32e859513d52c162ca89e2960707940f084a700ba065a580c00d015d2b660e081bb00ba2b6257fc4d106292bf6084821c95f701dc1de813a95f3093c12c4199884a066257bc5570af52bd60ba81d28a0314042bd44ab8a02078c1a3c4ab14fd06660cc834714fd2bce2a38a7e95df094c5414aeb853a0e72574c36314fa278a573c2b514212b96148831c95c30fdc57081469583031c560430d82020c3421a4ae383e2201a570ca7d14bd2b7605b848a95ab049c0af4ad3813a0b4417b4ac584a6263c4f24a6984f20c4a21ac3f309be29a20ccc199086a018c245488d83da07f44464367889a0d9a1a3c347086a019c0af4ac3821e04da560c0c5003d1aee35d86bd08cd0b3618b82cd06292afe1ff8279061e0daa55ec84b03d221f24b2c3f712ca182255bc531076e159253ac55514e906360c680c703cd207e0f681f3103d2ad612381669563093c557ca730bb52ab603181968fdf07e40f987ee954b21f40f5880688a31144226855a9547005409347f983f207b43fc4a9d80b2122a54cc42502c92a3617182db00be2a3a541c0bf0832056253fc4250af529e6280846694eb153c2334a69813e0bda533c24f14e528762cb82589433297c072852d06e127be27e84bb0a4127b62d782208c7313fc2674635820e04e2187c3e1061d186626b86288c130fdc31a457184f20dc21ebc3d707ee29f431a4561882218e2273c41709cd12ce0198570809f013c259428784c60a1a24dc057093515761f786188253099c0944485943a15742b08a1a822312140884225808a0892050c3f504b229c405043ed87da0eec21686090ca9063e0c78059037927ae1f789e981d6051a110c3f50441279e20783ed0859279620b810b02ad278e1fb8148844302740a4421f844208fc10f49e18832))) (q (q (ReplayFast.packedGroup 6 0x164455b41518dfa104421383bb02ce059458983e502a2101c204840308561be438987010c4614c452d830d159e0e5435884d115ea1b4a134c3eb07d21cd2133c40714dd08161ff837282fb0fc45af400b82fa15f40054071968218041a9400b80161c7a00cc267140624fa005c00b0409004e134826509d20062005c7070eca05f4038826904ca004c33f828507ca0fcc39784e900150a1629983950bce197c11f8a1c840b1c1c0f986bc82fb1d840fe870681cf298c499407181ca01c438f80e508a6118c132826b040a03b43a4840306e614fc54c817480e319fc07380e90dc205f40384267926e0ad415d89fe82fb0994135853908020dca0bac40914dd05ce29885330db5051621684110e49039e0758748805717f454485ac8033101c005c0ab062d00060008671003205440054019800219c42018409080e1be421f87070dfa10443898701087e1c1c229846304ca14f41d985310c3e28e431182f10bf1002e00086710812100c3898701087e1c1c22984630a7a0ecc2988980800310fc383802b00021c4c20087010766101437c81410016099400c80af013a10c44b786230aee16bc4c0834d028901e60da817c80e301c43b2403188e616e2015c295005500b60e2897e80570994133803100f200ac28f802c812f2dc432e402d84ca099c018802d00f3289c15982bd057228a2018c02b0062147c03c8096810b10841f1407984ce099404282ab0562251a015c02b00f102660198172812f099c1328b828063099413382a908b6114c0188b85097a256a018c45308b60aa4133803105560adc25e894c80630aa41328945005600c4199408592820adc4a64031810a00c4015408580f200c6134826b006101e64a7826704ca28ac1578a3a80e310fc0094031887a10dc1f140138026025c1d183b9172d00b6154845b08a612f2015c30704ce09941d84013810a01c403c802b002602544f1834b0cbe27b200ec2bb1619004e0388097003a004c0058265003200b4137872b0626134404c402d80e201e404b846108b6114c13384630c9600b41a5865f130a040426882f10d7625cc15782ad03a624640da8976805b01c4110864a8057066c13284310c4616bc52d803114ca278c52f89850056025423a84d106262b342f8858d005a008c5a186d502ea1824359408580e2025c1548265050a250c04284310c4616bc06c89e2810b15b4229846304ca1c7c55a85330a7e28ca03cc0970552004c005808500e2025c03c80e68763250c155894881cf0aa422d845304ce09944a18949055a039a03cc071012e0ec403c862308620c1e15c8b9c80f3025c13285af14b60c1c4f18985012a134418980790d490ec604b80790d510c1e04b82a908b6114c13382650062289415a80e7898218ca038c0e700e10a56154828481cf039c1328295060e188c2d78a5b14ca278c52f898501ca025429684d111f2182435c82450caa1b6a183c097077210c214ac09705520cb2142c01300160202073c09701ce0ec4142843084b70fdc3068984821b18fc2864097800210fc04b89e681cf29f438f4099960e261204bc441012e0f1438b4097800201c65a6871e80032e4403880010132110413286230b5e296c38c8a6513c6297c4c280e5012a14b426888f906260c9c3a781fd0e0101c604c8b910c4600c62d78a5b13c60bc44c240019722026422082650c4618942d78a5b0e3216a453289e3130a1c9c01889670e2a17a41d183c10e52299407389e30cc6096c04b800100e2043409c4293813a1732142c95f0c45026621f8b4507da025418384410ada114c134846304ca027404c8725159214f450c8738813310fc5a28307012a02741338265144a11041fb825b082210bc31185af14b6299452f89850bb60e54015846f0a5e134418986630e4e1b5438a83c10e52039c1498295048a1acc04c84d305090c1e183843f168a0fb64f185af0c462e42183c095087e2d14183809d01360fb2183c3f70ada118422984d10a3a2614276865d060e0c6c217840d14dd0fb621f84410ada0fb4193858487db10fc5a2861b088205042b6826508161acc5c886230e2a0f04394840f07da091436a461b84d2099418b8b9f01ca186c53287270b5e0d2c311865f0862297c1d1852d16712e7e132826b173e197418d843107460ecc1b68726973f09941358a5f0bb614b41b98726968b2d145cbc3f70ada114c23182650e3e2ad453e83950a7e1d2432e83710b2a03945324b458ada114c23184450e3e2ad4299853f02820074005826501d203f44d94a198a6228ca4f6c3f7072a1c7a4f3cb170e91192e3a4872f07fe192a38fcab50dc110fe21c843f14dd1c6e1dd842c8e2b16bc52d8a1914c9110638a871f1722110413286230b5e296c5328a5f01ca14b41b88b9e8e3316bc52d8a65069a297a38bc26504d60fe438b871b06d91c5638c871507f6111c325471b8a5a03945704719888208841a5865f14be14b438b85db0e311c5e132826b173111061d184410e2a1c5c11085af0c46279c222871e8e2f0e8c22087150e2e0fdc38d8b970e3e10b44f686228e2f1c5c38d8b9716891c5e20a8716972f0efc58b8718888311045cb844316892e5e32583fb168b1c7c2088716888311041fb82650c960fec38f8b45085911065cb84410e3d2e5e1328431172e188c29685af14b629944f1898501ca) (ReplayFast.packedGroup 6 0x118c37f4465817e1bea22ec41d088a094c22e80bf158a2abc0ab810702121cdc39d86eb08c7155c578445d84a605664c7815884b7135c12d445584ba098c29883ef069e176a21ec26304be042c1c1435788460e621aac35507a20d5a10cc219004d10a61dc815e880b100c1998372880303a4538814287db0ffc5708a5f01ca19745828496821b043432d43e58902132c15a4009801210f20b9c00902e500060048000832f00240cb43c9801210021dcc00907d90ece00483e4876300241dc435980120eca199c00907610ad60048332803f002400f429986b20f22146c24902cd09ae19e83bf073508b61f982e7051908561f580ee824f001c0018126842726b4096893c8097101c2024029809600a2108c0370a15014e1df8052841f0fe4135420d807a0a620bec47b131505be214878c80f311fc03c416d89ca133a07ec41515c902865ca842c8013002423b80a104961c3c1228b4d0d9d02860048477049219b2004c477049602840a0800902cd028600b82490aed006e20c8156802f15fc2dc4011842208da004c445002e15dc0be8011014200240b780fd02da006c35681f50b021bba00dc24f15f208542f240098022005c2bb84550012006c232820e8143004400b857708aa002400d8465048a083a008c577002e05f4050816f048a1b0400886f101fb155c11640a188aa002400d84650a7e03f43728a5d01d213844d74011802e118c0be841b0aee11740088af90142061c2f087330ea216a41fd833d07c6084c553872307320e5c1de81070a8e13bc09c82b5141105f600b857708aa002400d8465041a14fc07e8a5d02fa118c0c38750841b15dc00b8581048a083429c446384a6093c34e858d0de11036296853c841f14fc07e8a5d02f90836122820d041e297420681f5162e1ad2206cb170e95005e2bb8017169a1604206824503fa1b8a206c58108e905f6269846315c1005e00b840d0dca1154232853f0eb215dc004801b01fa1434074817d0bc60f142b845e38dca13843a8833700e105f62868723001200440408077088a24a200bc40d0dca15dc39983f50bd615dc3ac840d0dca1ccc004801b0b6216a430780fd0a1a03a40be8751002e027457d8961078a1c8a206c2450d8207d42c08766842b14b42ef840d0429084e004801b04f22cbc1ed821301f915de2bb858103fa1a022bbc6870cf60fac2bb86790a6e188c52d83950cd209140f986668aef19ec0b785770cd616342ab86650462094c08385f88aef1a1c33d83bb07d62be42f1831b0aed17fe533838c8b970fbc29883a50b9517e6209815681cf039c1ca45e9950a14da233c467047e2d522f3c3eb0719179658c82588b9b0ebc2a485648b7309340b3458d82de04744e24577885a1044339455d94b618b229ec0e514b914e60f986c08a5f0b740db82da8a1b0ebc3ac44ed884e2ad223bc16f0a1a1abc0f484ed0d89118e23184770dad099e1dd83eb04cd14360b786ab09db13b427e81e289df09642ff856689db11d438581f70d5d0b5e16782d706e1138626986e50a6a1d42269c5330a621b5a0e2c9df038a25aa23bc0e90ce911d60f981fd0d7d11ce0a9816288df02040de446794e61572231c0eb01da19a2230c927136a0abc4d8445b89fa15ea22bc923124203644ae40af801a000c0574157931e055a229c3f904f2190c1e283e106d911061fa809d13c910fe2b583ef051100ae0158220864310541488320885310a445f443d8aa61534199442983e6092441e440d81ca2e6a205c36f0c760daa0d0c3f716a5067e2d78a5b14ca29ac1c6418794e227a2077c5330b9501c61f880ef00e1009e013819f009617940c34029834200a2204c0651551101613e80a70621014e20d80528003000450541978002065a200c00114f10fb60008ac087cb000453a43b98002194a1d9c00109c10ec60008a9286670004233401f8002007a18bcaa708ae06ba03cc03900f10c1e01d81248533037c14c42a188f21464277426b867a0efc1b5417380022dec53c400b949625d41788a2a800309ac1dd8001084e05cc338800b02c900060b982a1000207f434242a18002109c00584310c56165c49981fd0d3505ce2138a968017002c000817283472e4c32e419d834606a40ce89f4852b0fbc19b80ed054109ae21f800a84d3284450082ad140d099e208842a82eb109c2c24173884a05d42c2414594ae24ca04bc2b51285004e4f480eb0b5500062be8b790002025c20382671626108400983eb0d421d143ae825307521582009cb79012e101c58982670842004c0b9800108ee00040f98688812f2de413480970e6a09ac3478b1308061c9c1d985db0cba0c6c0a2426b8002104c13584030e4e0ecc32485da84d729bc2108ac50e5105ce00086910e7a094c5ca8536812f09a40b98b7904d62c4c20187450e720ecc04b85da84d700043488413052909965ca871a82e72de40b98b130002099423b86a084cb1044217862314b6099413585db071a0e5429684770d2a1a2c07c8372852b0a54217417396f2100c2088001085e188c31585d314b6165c183831702e60e3218bc7530dce03b429a861d04b10c1e122830703e61b0a183c5db02021ae214ac2531729054604b8394800315140a886a3000207ac363400196262de4204871308061c0400083a30dfa10441f2842509fa15ec21485470c4a)) (q (ReplayFast.packedGroup 6 0x29b2007c00f091a040a286c015068a16fa273c065003d003e0078003020513861dd890e89a70c94267c279078a0b7224bc5350ad109d60a2857d04ea092c0a244818a6a03b4105427584ea07cc0fb88ec84eb09d44244477815e288a231c3f709ae2b4c30c42678826099a22ac3eb085e2a14080426788221f720a2c267028a11540fe88ee88ab160448b43cf864a0f1455f414584ce051422a81f30b0209d60fe8866828b115413a82670b0207f448587e504a6051213ac2670b02099c22a816103fa1eb412283ce8037006c13a4145828a2a0a22ac2670b02118c3cb88ed07ae2124122845488c7118c2c0826688c723b412481f710910a1616d84a91519099e133891511d62ad445984630f560fdc074828488c723ac12481f310c90e8627480ab14d1099e22e816702ca118c23b81f304ce09241f5842508b60eec2a380ef048e20ba133c26703da2072133c3eb03da2224133862314b609141d0447788c607cc22e846307d607f4485886704ce188c52d8245072a22d2231c45d02ce2374133862314b60fac1ca8247113911760b388ef03e609244344455969a227220bca770bd50f3e5a688b4876309e41e58b8687430e544384383876e14c42e385d486d32bf4563434f8bb62a1430f42a789520a9a130c00904c1006e00d814107050a9e54782a704bf019424542438a9e15ea0abc1ff1675051e53f833d084a097a061c55708b5006e0a380c304860da4121814701860e841218147084219f4201833d07c6030c1d1834f0d2e006c2ab83df0e7e041c20c81570e09006e1a7814704861a5c38286ed0212095400d434f8486051c06183bd0e3a108433e8403067a0f8c1d18705069e1bb41d8826305d6053412181470cfa0544126852d0ec6105c2ff43b181860e8c1218147069e19f421083bd0e3a100c19e83e306ae122c22e829d012208dc199864f057e0b1458743a1875e1d521b4c3b70e8d0c8e550832286a3108c1d8815e86230f6c18842638806046c1d8833306a1090e1dd80c282b314cc2ff415188060cf41b440c38706098c0a38151018611543b1401b80361cfa061c1590706090c1318151049a030a130c421067a0ec453f825f82be2da41d083c100d9030e1e787110e8610840a3825f04c2118c379855715ee161422d84f70d9a094412c85dd0b6a2a240618323169e1a7a231c24f171d090e131838302a2118c388824308221d0a231c24d07050da61e0836e82b3098c1c181510eb61c0c2be81fd0ead05460ac81470eaa054412386dc8637104412780a082b305641b483eb08c60e5432e831b04ce1bea231c2470da10da60ac836908222e34210856d15f207b423185570dd5118e0a3858508b61b220a8c3eb02a105662b6814708421c1423183cf0e7e056434b8ab50dbe14cc23b8af903da1bb436581fd0aae116c3af4477828e097c13085dd0bc22a242c885650a8e29fc2c284f709fa0c8c06086ca82b3051c231873f079e0564382446588b616120acc253017e0562231c421028e1c142b68ab50dbe03bc2a3857b0b0a13f4232431d88220c7220bc14707d60fcc3964383828e059a1b4c3eb0485098e20b8383020e098c1b4846288eb0fac2f4839488c7103c12f8261091602dc21884630df50da61b483eb020e103c12f826108ee122c05b84750e8511de083840f04be09840fe857d091602dc23a874086d3103c1214263828e0592121c26304c20284120824306d111d623184308707105c12f8263081e0e0c30a86251721105e0a384170d2e1c1423a85dd1512184c23b84150e7d11de0a3826304be09841c18381020e151c2458a7f016e13dc5a84475828e07e435381fd0ebe051c57c86ed087a11960f686ca887b13f43134417828e105c21e861706c2139c05f873e88c7181418e445d828e2ad222ac57d0e0a07f43af443f81d211820a3c445028d097608489d0828f10fc0a386f500ee0ef412e4453961212f221fc1fd087d103652d85af14ca103452f443f828e10fc2c08720887f051c1de8077088a0976223825c84d7106c135425d84ba097c4a78a3b095a28aa1f8c29f15521134001805087db014410742938952089a12dc5470701051e229825b0656051c192873105260584341414783fa051a1a8c27f0c9d0d3e08e855716d1096e0a3825b0afe1172038c53500e1096e1a883a3078a0d3c22a843f04b50d3e1e283a3028e0d3c5a681f30db2091435b435186a2051c229816107e10d461a88147162e0fb2229c147087e16040fe869887e316040fe868287db16040fe874c86a3051c17982930b0207f439842f384f20fb42968abf07b613445748ac884b719dc0b08692828f0bcc229866f06a215fc38883f707e21bfc2c0870d04b61bdc0a3827906960fb432f852d06c6134455f43f1876e0d3a1a8c4530cde097413183a3078a1bfc1f880eb06a218441a589eb0afe1c42229c43f02c21a321a7c3f704ba098c2ea8531069d051e1fb89e3028e025407280eb08a5096e12e826104b50bce1958325087e15fc12e82610e221bdc386868d07e6135c1798603069608840b0866e887f15fc21f429384ba098411083f5052510fe21f871108bb16040fe876882af094c0ab44538dfe114c37b443f887e106437d858103fa1d0221fc41d088a04fc131825f04c2117423286fb063a278430381070212042c21f86e90e06) (ReplayFast.packedGroup 6 0xb1a235c57709da0f4c0f4882687ab14c43c3425b854e149453f40fd85220c8407e84f707aa096c53f437387fe0a041b943b187c20ec2215c10f0a920e121d8c3ff07620dca130c2e904c10fa6141828104c10f4e0f684ed03e615dc40a4035806a26321d3c94f07131634120436392a22dfc1588948866f010c028431d875e13820bac3f50bd616b454483af082a05d456e85fc83b3043c0ec431b876e125a16bc33d0109076607483af1586152420a817503b21692112c2eb003d0066112801880e30cdc1d2807085830fcc26b85311615025e19b8096853f0efc1cc402b80560512144c3f906dd00ae20a802a84cf032c26341e783ce0a7a132c3b30af509065168a49057225420f3c409094a2a540f3417582ea17aa0ecc3d10b3106360ff824f15f20c742ee404d96f2091c02640c98a6a03b4064404d96f2093402640a187d60d8a026cb790142013413a818d049207640f9885a83b311d40f98828831b225c23a88da80f301e40e9417581d22c7a09bc52d041503de0fe890c81432de412680f703e615dc5bc80f707d2013421383bb01420514207842d0c56165c0ba81370b0905d60ba8af9107d05d623a8af9058104de09b8175104613f40fc86270fe505d61f4840f085a188c52d81370c4a1644212842708ea0d3c1b1842f09a209040ba84fd08b6151c2b384af0a420cb412383e9081e10b43118a5b06c6134429085e70a5a15ac31285a9105620b40fc82e701e60c6c14482d7031606343188335037a0314112840482eb091c40a413787d2103c128826481430fa4050840f085a188431185b514b624e412383d2814321a43df8267014103de5bc85450aee013413a83bb049a10c43118a5b084e05d42c284310c4a16442d4862314b6188415284250a0a03dc0ec845b0a8e04dc215810f0b9a04e45238b6f043e11ac1c4413789fa091c1f4855d109e07c4313880a81ef0fa40f4884f048e1572079c0e501ee03cc09b810708510cee4808912863b0a942e741d98a5622040ec8818863711d41d3417591c60404422404d82ea01342bb831b077610c4315859715f207cc41c431b96f2093418d8427042b030c2c24175809a15dc30b857d009a0c6c5bc854508460eec46d845b0a8e085430c404d96f20934026817485b3136c47a404d8a8a108c18d857d0186116c2a3804d03e60eec21886230c5616bc2cb822115f215dc3ba883f042a0b061238824809b108c22d854706ee12b427e857d0a0a0754213809f03b20eec21886230c4a0b042d4859116de12bc471864509a21354290832d0552013405b80d70c6a122a026c2e7082210c43108a89063a17f419d8493009a0b6427c44ad8846116c2a3857d0aee213c1dd8431042a188c41385af0442091c3bb445583fe120221ac85f09ae21721e9c7c3072a1eea1d5c5c70729076e26d85d08037006c2f841d987d20f4a0ebc1d703b607644c343a78fd60404401439189ae136c41f41d793fa075c4cd422d8ad608b21c7c391071d0a561d38294858b0b14256436580b20d92064c3ab019110be1f5826481430eec12983eb014110ae4608101106d0c6e18d854487a7115408084df07a616da18dc4350c2a0c6c21588870bc6220c208842f0c4618ac52d859715f221dc1cb8884886b15dc18d8615085610d40f9881a886b0fa4208842f0c4218ac5448597086a187422a861a8c3b07cc411461b95f2205a2ebc3bb171d10ae0f6831b8c2a0c6c46983bb11c610c43118a5b020215dc422431b8c2a2dd4208842b11b610bc3118a5b0636175c46a442b8c2a10aa2aec411085e1154311855d104d0c6e1cb831a88572dd420883bb08561884544831b086b108c57b8b1509ee10d230ac24d16f11836075889a886b02dc306431b8aee0c6c30e857d16ea185452a86230b5e0b0452d861b0c3e07a421a88808c3f213c110862d0ee6091c413461d8c3a21fc0fb88188c3b07bc0f4884c8c37210c46d863d0c5a1e4430cc247112d14ae40c809f10f10c6e295857d0635185e46c81f71085185630a887a863707cc0f688170bc6206c1dd831a8c2b07a44224611884e2de42b9c24d0b0914ae0fe81ed03e620820ddc1bb0ae606fa250c3c115e10e5e08e852a80ff12841cb405f80be00dc03f421989320862283c5070c9d183620885fc856b12dc15a412d936204b44e646098a6a1f8a302c0c10f6d127e23c8b4885370a6c24f839c81ab262406a89688c07108457b46018b522c722ffc98901ae24ea19dc4310676036a295c557028d0db619e803700be020201bc03b006e0db202fc05b00be0e621a1c3430aa214aa1a8c2b90965001e00a800716c20d422fcc94f01b225d2031c06300b206fa2f4c0af0585162e02c858a8bcb26dc4a7812d13a1178e1f583e9110d082e0ff80e90415163615e82b7128516262c685890fa1163605f80c10f890f6616d803b05c10c3e1ec830e8a7715e42c6448d8a7612322eac33d072e01a457845bf83fa07b40fc87fa8b7307b43c1458d82da0022061c4210185162605e887a8a9f0a0c054831287170e2c0e9438f871e153a2bbc24916f115c625d85790a41153e53f806d091513362668b62823f047c08b801e89cb2854451853111350546327850702a10d4e27584e50569025e2988352803b18cc00e8097144914f61288aae8a7301142c4836a862f0c5c1f1448d8502)))) (q (q (q (ReplayFast.packedGroup 6 0x11140a4860703da07e443a88010c4e167401288ad09ee02dc17983211149052611f83f907ee16bc52d819f029208844c283e1012a2bfc454403d807e1f2c11f803d1162176c32e859513d2061a01ec23f114200fc3e583971126093c0b0803d0f11061e0b08788807b08fc57c8187007a177a026c04d16b50ea602687f8874f013454543a5809a24121cdc04d111d0e5602688c2871b013445e4389809a23121c2c04d0fbd0e0e02688e4870301344454373809a24421b7c04d11e50d6e02688d686b301344664323809a23c218dc04d10610b4e02688a684b301344574253809a227a11fc04d116d08c602688b8842f013441d4209809a215a0efc04d10950746026886a839b013440341bd809a20420c7c04d0ef5062e026879c82f301343d04177809a24220bac04d11bd0436026878081ef013443e40e7809a240a071c04d0fcd03860268850807f228449985dd0b6a2bbc456403d881a22c2015c79b013a236a013c3c506e100963138027087a062c012803d0b3a00ac062819701c500f60bb807d007900ae1248162804b009c313843d004a127424f84bc804b00fc2ce818b004a073c0c7846e804b009c0e9802502f2189c01f8249048a1674266818b02c6059c0ae80c50772065c118898b00560224070835b173100fe2ce8627031600fc071c579046100fe0028003157500f616981d28057038c1e440278492070c2ce8627048a07440e6818b16da06f41b78027095e025401e803f07ee279412981fd00562d34454402b8c4e13dc2ce80b707062d3445887cb072e00ac456403f8336070c0ef85b30b6216bc16885a90b22177c12c823f03fa241c45d83f5063603a410480f715f60b9c25982f4807b00f40fe87b0807b013401e84cd0a6607f43d187af07e60e3407384670cb21db43d38591083e0fe42b483e3075e0cf40a2403d83fa1e22013c4af09ee009c3cd87990f221e141f984d7021a0e52013c58515ae00f401f8b6d099a062c0ba8217083a13fc1e483b3004e0fe459a40278a4a139427a8323135226fc49589a7138211c424c802682eb2b5c01e803f16da13dc0c584b900da11dc19783590af208c408e814506e603a4230817486e722644508463112d05d644a88cb02ea23221b7c627039a1674046818b134a14540de4359914610fc46841df968e077a169c2d308f206f2191c08909ca13d44d941c98aa614020aac32302a907160e281c70392258a061c0c30fad0d3e1a787c90a621f321a7c5330c110a5e50f852d052e12145104315809a2af2166c04d10962c9c4794257809a1fba120c3a7071228dc120424d809a207a102c04d15c507a6210839a82b3056440785330ffd05662988535100503ce026888c81930fcc0ac40c38f9e1f4418687bc812f0e942ed8ad1012d029e48084d909ae2152050c4d909ae210a049c0c501250136276861101920f4c0268275018615dc07981e9014210440f9882a814310bc1278474809b07a41f5853701e603242a283d3009a188c52d80a109a2179c29686250b521884309840f069e0ea41bb85770c22109422d8547084e07cc41680a702cd07a60798611019215f40f98577106903ce06486110a8a0f4c21283bb0afa228c1f5804d1132104421686250b52188c52d845b03d209d42bb85530a9a125c1ac834f071a1e1431c889b0a5a002419e80f306e507a606486110a8a0f4c21283bb0afa228c1f58899082210b422d854706ee15dc24b834f0f0a081444d41df915608843c541a383e607f43e040c9884e03240b340fd83fa07cc43040c9849a0322053c40701e60ec41f1833506820e14083842906de029c16683ca8193068c06480fd084e15dc0ef82150bae093c25240c981fa2de413a80c903d209240f9886283d3109c2c28545084e2de40f483e90a8e09d421285f7040b103c1dd804d080e109c31086250c2616a42c880f30aca14b41d883e3066a0d041c2810706de10a41e58327009507a607e81df96f2077c0f982491045077e12885d681fb0eec5bc804d084e03f421081df0fae07a41f482150a8e230421886230c4a174c2d4859108aa1594474852d067a2acc07982eb010a08120f4c8810aee07a20efc421084e104c0ef8881042a14ac2a3846483bf095c2b088e281fb0eec0268b79080e109c477840f019223a42a2842511c603f444085f707d2188431285470c2616a42c880f30aca14b41d883e3066a0d0419f81df070a0e0446081070522155421488d1014e0c542c240fd809a23bc20783bb11c617dc3108a890c2603f446881ef11ea0e840f440fd818203f20b9c627031605ca0d1c1a30c590c561ac83270629159e5bb88428abb18042d8452b86d223020f4c1e9109d149630684f981d203b43ca439b8af20e6a215c8a115f2224a0efc3af0855025e1f780968327077c0c9438987460e22052c3bb014906b61e9887282a3100c0a8402d805a07240d6402d805a27c216cc4df05b1125e276849689c3060410d436f87fe0dbc1b88341050610a226ac84309ae213a263c9d314a20dec52244ad838e284a252c1f3107d125e413863d113111d60f9882487d310942324191832208c21c7c1f30fe10dfe4e8837f14750d1e211838f044e12a45b24085867a0ffc04282e907d1077e0ef8347155911ae54a81ba80d301a412d4459867a2cca1e9c46b07a613b443742c788b2) (ReplayFast.packedGroup 6 0x92c122806707c613d41a083b8808b0aec0a4824902c6012c05e817b0571010e11d82e309860aec0a483fb010e010c20f804b00ce04ac12280bd008a0ae2095c24b01520c1417e83b905520f8c122834102b1010e17184c304760a5c15d828903960a4c0958087008602f2095c0ab02c5019e033815e817b02f409581c903c10b8e0438329047601dc49d42a7888a283a0f2c23b0bfd078605e812b128a084c4a540bd817a07840f240bd848207ac05e41e592820a6c4a641e181b20384134896c83930364153896e825725f406c895a817b251c06c8970808705ec15c832903a6072424185a30a26146c23684e3000a000c06581af123610dc1ae8043025609d455481e5017a078448e837b123d0ae615d832f0606074a144c2b903fa07e414442b985c202fc15c87d485c320140fd88e08513203405f87b8817b02f40fc858883c309a40f0899282572974095828885bf28d4522821b12b10b4e2c082ba82b305640fc84e483170fe419e839903160f8a0cfc79903de1dfa0a4c5bf033d03ce079814903a10af60ba81fd09c90aee15d81f903f607c442642bb857607dc0fe87ec85770e3c40442b983f61ed2104c89b03f21ffa0d0c41b1565052e0a583e682f30e5455a824f05a606841248178840b08240fe8204856f0c2c58142b58fa60ad40fe87e0856b16041c242b38af22942158c1df14910abe2968a5d02b10ab61fc864e85570fe4305419f8556067c0f787f48557067c40442a9943628140f58a0c84e30aa41384229855208a20c2c2a90309038615c80e0854f0aec070429b856e0382148c3bd01c101ce03980e084fb0eb4070426985660382120c2b101c1086e15780e084270ab407041eb855603820f0c2bd01c1077e25880e0828b2a6c0a241db868e10220e4c49503b506ee2bf8ab4808301042448538823f0ed407041178b721e6205ec0bd0c0a1eca05ec0bd017e1fda03bc07701c103d608b80f4816b0d0c2a880b507be0bac08f41ab86b607cc104419f83f207ec0f5887e82630a6c31b412f833e084c09781311249069e09881a706a227320c4c5e5031204bc099892e831326dc4d18131124d057612082e301c105160c481ab03c1024e14880e081030f741a08ad480972a6c20681e7044e2c4200cc16700320384193842508b6114428280e30ada2ad44c582370102051404981bb000609f4025812707c210140ae41bb8032038428280e30ada02042128ab5046e116c228898b1652024c0a280c702b60ee40ae8279068210120aec3c7009a283450d837b1395020621282a708b500662c080810031020e2f580e90b55020655a82368033020c00c8b29018e0aa40438081058600ec189815d0a3209a20aeca9f08d5020e00c8b2902b6020c22283a681072ca40ae8019055214140718ab50ada020c0dd82df08fa116c5848519098218e415a85290bf6071649d80d912d106ee063806d153e079c113852109520b1c17f8309070e0a5a041c2a907a6079c0e482268033020c28f83291652031c55a82a902ce09240c681bb03822a5400c408386522ad41548b29018e057428e851f0a2e116c2a382c30106021c04081bb007206060c081c503ba03dc10d81de8107078c04181d285bf24ec5738a06854b05ec0e9426f85c20d8c070425787c602440af401d85be0074070422584de03820c5c09109cd0386070825711a208940c583590b02233c5a6889507ae0914420425781c215fc1ac4239813a0bda118cb5716b1089607083590b02233c0fb82491081085e19e8238840b1604073411b883a0efc55981150236116411240e1840a03842c0821703fa24cc2ee85b515de23da10bc1fd0fb108161028217031608c40fe80e10b020eca118c0e10afe16040fe8b4d11f9085e070858110a508160b080e182ce07cc12480e083171e3c0c5858103fa1e7a086cb4d021a07fe124824c82eb0fb401e40f784a607cc18d40e383fe038a060c175018203da0ffc57d03a107761c681f3042d063612b820481c707741c4836f01c62ad4118818d08ba0e241b78ab5046207fc57c85df0ba612041b982a5020e051c2a38579043606040f18322854b0dbc2ee82a5049e29842a383e9064707b41cd420b8a5a2a04105422b8ae6059a0cbc197045507461918167049207cc0e842f585ce0bd2206ca9b154d101e29a87a887db14cc29a8912813f0dbc2c281f9087a06f2021c04307d9026e04f856701361e421f9c52509f21e12021c20f008629721a2c03d01d20d1215ac4b505690fae4ed89c3026224c21e9ca01140e0abc49d40a5879a029450d409f813a027c0c743a7938e24ec0988a0e874b13ac13d8ada871700242f9436386c62dfc15e82b31479039e1d383a50f46039c0b087db071624ca1d2c3a503e621641ddcb4d0767091401e438b8bba16d457788fe868b00f407687a686430cf41a28102847f094c14a8382845f065c11741db96fa0e2a0dfc0e90aba29920c7c777031e07f43be41a588f605a20c7c581031d029e0538862833f24b44e48133134106463bc84d90f49061e3be81db0f4505260f780f6801f2c54003800e807f15640c8403d847e00f42bf88ba807b08fc01f87cb030e228401e88b5075e052444982370856093c08785490bc2195c27785a9030212bc09c806f034a06fc4004149962e22c401e88b50ada08fc0f98833088e)) (q (ReplayFast.packedGroup 6 0x2ac0db847d030600340968942801b00a40c1800d097201da006c029015611fc0db847d0066008c23c847b0336254c4ab8927125e00c40e38207069a03742e180990b42003454b80f0805311fc0db847d0066008c0d884790972066c0148291129d00a602380af01c227ec52580310b8203440148a4d00da265402784990565011e0578a2b145e250c4fb8031038e17040688029146201b44c8804f0932047c51a8047034d02be0578a2b128609a451240af815e038410d8a3a815f25240f5894e815702bc23f8023033606dc23e8033097211e405880310b82034405540b1817a28ba055c1b1036e11f425b84b9033601ce05884b9096e06dc23e81b1033601cc06b802901560d9c0ea816b0932032416f40d793ee086c4fc40c9805215e4055c0ab146102c64a18949126a02c424d81d506cd02be25c843b030611fc0db847d0066008c0d88479096e12e4226819b015e0bbc1898b8b154e04a4064846903a20f341a481f7159617142f78277128627dc4e6821914690326135814a815f12e4227844d015d02a625c84b70631029e25b84a6801b0bbc0d881b708fe12dc25c819b065e008c05381c3093e27542e080d1049602a400680b106ce0094063c245046d0036227844d17162a9c2c7800d035e0e1c5968188815f2e2c5538491070d02a625c84b7036e029c12583fd07f212e425b82ef065e11ec23e81b7089a127c0578aa70152091415e40b18162252449a858712a902c610d80ab005227e2053c47f05de0cbc011847d08f211ec22680c70afe0bbc19782250162071c177832f086a029c1078275012601dc4a440b1844e2a9c0588456818f254c05e822701ae266205eca3f0436254a05dc533075502e6102884280f3113403c800d154d02de0ae8313150e132c15040ab84362902054ca4312ae086c5194087880e1e2a019c023171200cc4a14079889e0a040d74075830e063c26d819080d3145c301405d80ee04e2025c06904be096a00ec533082a00740098547012609f4077856507a2191a021c2e9054101061ff83108043004c196401d8a2e29fa009c32b02ce004c28b832b02ca07fc3138000803704340d640138656006c28280e3064e004c0bc81aa80270cac55a8013003a092407b401d8656006c00e85050192038a00ec32b002609240ee401b8656141407183270ada004c12482cc80270cac0b34001825607e40218161000216040544001825601d40098043025607e4074813502c200043ca83f7048a105c1044001817a04d4074841f02560074000804b0036047414f401b817a0914043807502c207e413a827d025e1e4c0df8898800304ac03a83f9017a0584074856d083e00741e2801b162a04741cc826b0002031c01f823d0946010407a83eb041e06a40be893e803702f40748135078a04ac03a83f90ad6107c0fd81f904ea05140a1841500ba1c24055813d07ee006c01082f301ce027411082e70b5a16cc1a5828b05a2197c19a82f514be0f8c136852d07b500861fb813d078a05842b5841f064a039c04e822105ce16b42d9828b05920b4419a80db05ea02dc136815f0a4609142a0401b87ee04f420a856d0ad6008403c832501ce027411082e70b5a16cc14582c905a20ce406d823905ea02ec05c84dd003608a203cc27f00060f141fc83d905ba09142518037004e149c59e405d878a05841958149048a01740ac827f0a9e0f6416e8b0100f105665b584cf038a2b5c2ff405d8a32144413783d900ba078a0a4c2450479050e0fc858105c104d6074812b03e207e405e801d0576211c03a8161031e2d34413800104ea04d41e2832b05e602cc2b383af12e904d613a808704fa2114097c09303ce2524221894a81d304ac0f881f901d20aec2c1884e81d304ac0fd81f9017a00742bf88e911ea0914471807502c21e6c45180e9025e04d4110814311b6025419482a5062504d60b0879b11c6228c09780e9083e16cc2d882c90b5204ec09a83a3020e057c05b80c502920ca42a7823d045e065c1488195157e05f41af41498056036a097c4d109d2236c11085c9047104ae095812f029215fc4054149825e16040fe812f025615fc409412f8256063412581bc81f7111c0ae40f5857e09fc13c8ad7038900fe1fc850714b9000608e803f162a0314063842307f20efc1cc80f5044e00041dc80fb0c9d04ae09581cd02920aec09780aa829316040e6412f969a09143fe412b808607f42c082bb02c20eec3b840bd829216041d44013876e004a055c1610151007600e8447008502a63b781fb0f31007600e804280cf131c1bf837d06f2273a00ec23b0152019c00e814504ea07940e28a0700d6271c1bd82a6803b02a40f2801d078608ec0e2806b074d02a616980670afe160400e8b03056e2a9458d83650956064c2a584a3007609140e982350a86067405482af055a08d427a8a168153019c2c0801d05a60adc2558b03163600ec552854b06ca074c2a184451519019e2c08148808b1e541128790803b00740228ab5046901160228077010e24ea00ec087008a079400e823b038a02345968445047611240974045888e0cb400ec01d00870a340c6401d810e0fec17182bb0292130c11d804303ca09240e280a902c6107c02583b904de007418085fb16420a62021c44305c6130c0a482bb07f6021c0218045015202ac17e8163083e) (ReplayFast.packedGroup 6 0x45a0b7c07302e905b6039834480eb01cc03a402d80e600b20b5c073034503f603980fc82cf01cc16c416580ca12820b0c0650ba9057e032850c82bb0194578415980e62caa0aac0651611054603989d8829f01cc2cf414d80e613c20a5c07302dd052603988c6828f01cc473414580e621820a1c073122504f603987a6826b01cc3f4413180e61f5201ec073007904be03283e2824f01cc426411b80e621b2078c0730f8103be039879881cf01cc3d840d180e61db2067c07301cd032603988f4816f019407840a589b61352021c0a70086029200ec073067a012400e40ad80ca0a0419e8ab300920344174826f048e0e2c2ea80ee808f01cc023404f9646058a01cc03900ca09e4034816d0af6090c1328555050a0d4c23d80c8807301cc13c8069002e013c12481630096006c16d8039048a03cc056812708f605ca05ac33d14fe14ec08d81a48127008404940a9804200a4524400f8102155c007806b15d6288a007c0650102013c00b86030196033c00780b50791003e034827b0152003c05b412d811a04b202dc41902a9002e189800a800b016c002412d80d20bca095c07b081501fe04c807e82530204098412780e62d2a026c2db009900ce0398032824b01ec16b411f8132116208ec08d165d046e03d8660821f01cc25f410d80e6217206cc09901b1041603d836a81ff00844bc40fb891e253a07bc021031103d61c888c709be20f2079c36b004e0d0459f40f195560f8a077c27906662a9c16382a280bf01ec19e805e81d300a44a74003865e000a071c33d013201dc14881df0092004c4ad40e180e62382051c59b014500ee01d8b2281bf0084014804c81bb00a450740db873a09d2060c021013d003e0078a58815f019406840ad836e08f202ec29100b9027e16e80ae810f117c5ae4079810e14cc1ea4051848a13c2024c0990159000e0ae800304dd00de19e801d8026007200fc93b0266283a00ec099003900160278a91006e037c00f400380920fc419e809f00f60f8c03c8051066e000c0024049844601241838125089a275c13740ad813e01ec1b6409384fa024c51d404d81820132019c065006502ae2bc83de8017074c005408f815a02cc04780aa8183030451681eb14790306026824105362892002c07b0182001418b40d1809e29ea03fc09f01a1004e04f8013008e01fa06cc33d0179035e04f8b8081ab25ec06c895681a301ec10b404d945628ec1098a48801f013400740c9879e003a05bc0b7001d031659b800e81830aac00740bd8a46003a05cc1a1001d00fe01f800e8163046c00740ab8a12003a054c3a5001d009e013800e80a7014c00740a795b6003a052c643001d027e20d800e81330efc007408d878a003a040c3c3001d01ee1fc800e80e71604007406d82c2003a034c325001d019621c800e80c70ff4007404f87f6003a01cc00f07f6127428784330a0500a6222800e8043111c007401d81f6003a00dc4d3001d0066007841b077e062a009c4c3001a12f2007c1650456007455a82370042003c0b3801311f60f2c03b893d16462a741c982c30076049c12483710072122a009c167000208ac0078403003a2ad411b8021084a004c25d801b1546056c00c845b14fe17fc0cc84fb00f6277404083e3035e0e8431783b08033000400e84510052092400c4029800200a425d80130ae2073c56c4029824e000425d817f15b1006e11580130a0a0074071856d156a08dc01082750916013c062801b03da00a2027c22b156a007411b8001009e1094031845b0199018e0b38249156a08ac00e8021046e000402780cd00330074228855b00261414071856d13de0064279404f8976018a010cab5003a08dc115850501c615b4007833d084600841e081670806013c245814704ae0d5c0a880650665013e19e842308060f8c009815b04c6023c06a402182ce053c0b3814d00d208ac007833d084600740b3840307c60004124804f0892076c328854d04561414071856d156a08dc00781c50a3e008417c82fb0382121c47c404f809e08aa034c1670456003c19e8b23153a001401d8249080a00e4027cb29049900e659180390456141400e80e30ada2ad411b858b09fa0fa40f185470aea0602010c02106610136048808d0c8500b60f681fd1121002e016800b0171011e261800d098900ce229800d09850076115801d087a000200ec0f302ce091c2be801b03da092418a401b80360e6a007c165156a00cc2be804d09ea007410a8069001e011c027838304a603b44dc404f809e119c29e81ac809f07b41c0404786460dba00ec0330afa00741b7809f0645007613a8425156a011c00e8259155e172c128854708b606b200ec275052a2ad42be84f5009a0f1c18e8177003a293a023cab5047e09d2019c50501c615b455a8237009a13d40528013142d00c6225800d06e900a61c680c1021e26240ad89c6804706cc0f14015802a001419e8321048e03fa006c0a908fa12e40118a9503660034014402388fe02a4011800d08fa11e425b84b9089a066c0dc810500621704068804f008e066c01885c101a200ca027c44d020a0d9c0ea8033806627ca023c1d50b16075a019c49b140d00c650084ad13a900a65008a07043624ea006c00d088e029c006c1b1036e11fc23e8479096e12e40cd80230066003405880310b820344039400d8052))) (q (q (ReplayFast.packedGroup 6 0x400a818f03ee00540f980ee8003000400b801500da00ac09e80e708ce004a015c1fd0003000400b801500da1e543cd83b70a6200ac01680690102293c12284f4805b005401680ee805701b400a8795002e1e6c13a8295048a1e12000c017002a01b4015802f00622ac40fe800101ea00940a5402b8056005c00a806d0f2a0edc01b8041048a0fca020c7950f3614c4077879109ae15bc32c860f06aa011404089bd02a226ea01bc245011100ae00b801500da09d401580e5006e03bc3ca879105821e6a01bc02f012e00c60fe813c805f07f4073402b84ea0ebc0368245002e005403c84f502ea0fcc0fe816c8053008406e4015802e0052013c3af03122bb42fc401d83ee1ef200ac01503fa003c01480270fae007400a8141005e0204018833d072e049401b8091008205940f48021008e00ac1228237007e2cb44b44047872e02045988b25002202d2020c00f006e009c0ad87d6806f003c0a080270fae00a40178031072e122c0108115006e2cc459280b1041a2cfc00880d2806f003c01387d7005e00740148031072e230419e80810282236c12283f51146082c0954031801e005401388e901d60edc014802f01021f5c00e814103de00044408037004a23040ab8030806f01a41228089136d00be13a8027006e00bc4744037804e00740388030805f009c471827500520074046802f007223040ec8030805f003c01388e30fae012c13a83af003a050401588db005e00c612288a2805f0fd45b380830b6601bc16882f5004209b404f4029801e009c3eb802f0029009e00e8027002a158c5a68245112d009e58b8027025a2d3444d82450039009e00a8291006602a200ec00f002a050400e80270052158c1eb81170f7a04b4017c291005b00c40544029802a00740304027802a07dc00e8847162e213a00ec1fd002900660348279023a2cc40b18027061e09d42968159075e15942648af2802b006400b8029003a00544f4834b0cbe176c01b4029802e00640a38b1701910076014801700320504122803d09ea02240b7816d169a00740a183b700e226f404082748053005c00c85a70b5e27a40a38143169a00f412280fc803b0a4407d4019805205040b1801d011a0064017803d169a005c0f9811b000200b40498024805f00a40a08163003a0e5c13a83af005d00e60468038806f07cc08d402f811a00041198021141d00a60178029019e08841a5865f006e06ec0a48629048a019201bc0190052036c0674029805e05040b1801d011a006413c802915f217842d48591006e09d419e80b9023e02bc2468260806f2b0c2e680e50a5a009a014c01d025a00a2017c01d011a006401e8b4d005e01a413c8029049e2be420085df012a174c09b8040805f006401e8b4d019e08842d785df15f200a600b8148803b05041488077003a033c010809d005200ba00ec0290282058c00e8049006e123c06f80318062011c53f40498282058c00e8283009e00de010804b006609ba00ec33d003a02bc042401d81320072017c9750bd2253a00cc02900320a4403b800300e60382001c07b0092026419e812f000600dc17c894e8007026419e800280330064096813a8033033c110834b0cbe005c0648101169a049c009c2450079003e1cf8473001e09d40a983af0026048c08680bf005200844ca401384ea042c1d7802900422742007c10d017e106409f83770032003c1a4812500260b94067802f0296095456381090b7a16ec2da836113c2164c2d485d90bba0a3c18f805d00a6124c2a38369043e087401e8057040608040dd818515f217d40648287045900be04c810d017e155c301815d00a613dc083828f00b5003e00c8021001e0164124802e80b300a408680bf076e2652017c147002b07cc0a2400f8032008400b815301962ae40078029048e040c0b784f501ee01ac06a400f8032008400b800f0296112408489c7048e08da007c1530492018c02c80b714b2099c0078015048e053401e816f09ea26e452980ed02e5006600c8021005e005c045402f852200a4017408b83fa0434040808b0492053405183b71496029405040a391d2211c18688d48117092404081fd021a02fc0a981f7108e0edc4ca8ab9001e048412e883680c307dc427402f80660ac200cc01301c60264092810d017e00bc13f8017004201fc00c89950116044407c899d0abe26244cf8557046d00660a98ab91556018400c408b813226544c181331242262402f81b7132d00be00980e3067a0264092834902a6041406c8adf01f207f408680bf002e00840a7808716c606bc4ae89991322022c01782f108e209c446d85ed09b2028a009c099024a054c175801304f22c945988adf066603e4053857502c1004e00b833d0132007400980ac8143028446d4175805226f2074c02101d102a60ef80a882cf01d40a68a4a8277005c064410d8276059c08681f301c102b601080ac82cf04ec0fe81f7108904ee124847281f701dc09d40f581ea05d2052c0a501f5045e06788db10861e44050896481f7033c0b3812681eb07f408b40038026000a039c275004201ca06dc24f0881024e1cb803880e709f403b837701f6024a033c06701b5019603980f480bf019402f400380e6000a071c07301c500de039803680a301cc028407f80e601fa009c073002505d6039819e82e701cc19d411780e6) (ReplayFast.packedGroup 4 0x3c2458119020e00040018397007209e40348275075e005c04680190c9a0bb409c806f0c81001600a8001001e000c003800504f201a404680090476012c2974009801e00040018007002a001413a83af00d20234507400584f201a4046833d024a2c9459880af05d20044002815b02ca031406b80ab0252151c004829d07ca123423d80cd02d203bc01e814b09c2078a002c33d015e122c0588005041a034a003c0170002000c0468015000e09d41d780210052031c0b34007802e0004001808d001e01ec092801d046e0084009805f00fa007c59f8541000e057c0558023010e05c200fc0d9007e0b14029401d8002005c12280b3002a01d40c7807f01fe07cc04d4003801e000c03b829101d200cc01d8a9d01be01541398a7e800701dc14880030001004e0078237003e0e9c4d5815b0462034a007c00f003a00543b58249001e00740098130803b07f4007801501a207cc12480f08003003c00a8001003a003c0158001056a005c00a802f0ed60924061402b801e005c000802b056a00b4017c00f03fa04d4233803c805b003c00b800100560d3c27a82b5076e1f5c3e3813107de0a5405d827503be01a40408a4e8057003c0008015003b00743b581fd01a10076124800f00020054123818f0ed607d40684013801e05ac00e400180da)) (q (ReplayFast.packedGroup 3 0x3c002839704ea0ebc00b8003011a0054008827f00260b3c58d81670033009407a4013801e00040028397000e09d4001808d0042056c0134011801e000400283970096000c04680c10022003c0008005072e012c001808d153a00840044011801e000400283970096000c04680150042056c033804d0af21554087862701e90036046807b01e62cfc29f833f01790026026809f001a11ec2518370800f00040078005072e005c0018039000e012c13c8069011a006c02680350085001e007800300020234002839704ea0ebc13c848b023200440898009000d00460348640801301a40468211167e08cc5074007800a) (q (ReplayFast.packedGroup 1 0x122c08c8113002e0234009815505aa0b2c004800d021e01440da807d048a023c00540138042122c00b8397011a012c0b383d90032142a008c0070002) (ReplayFast.packedGroup 0 0x3c036800100060234008800f000a0e5c13a83af004200540038b730042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16840 : (runProg 6 (evenMask 217) (s16840,get4 s16840 0) p16840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h60 h64 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u128 (R u94 (R u80 Z1648 80) 94) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s16840 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1266 29),(R (R Z7689 u28 28) u40 40),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2361 109),Z3677⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z5540 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1755,(R u113 Z2553 113),Z4174⟩,⟨⟨(R Z508 u76 76),Z5798,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1957,(R u127 Z2831 127),(R Z4528 u96 96)⟩,⟨⟨Z936,Z7019,Z936,Z936⟩,Z2210,(R u128 (R u127 Z3298 127) 128),Z5110⟩⟩,⟨⟨⟨Z35,Z5427,Z35,Z35⟩,⟨(R Z1385 u28 28),(R Z7721 u28 28),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u127 (R u109 Z2420 109) 127),Z3758⟩,⟨⟨Z267,(R Z5604 u96 96),Z267,Z267⟩,(R Z1813 u103 103),(R u113 Z2604 113),Z4248⟩,⟨⟨(R Z559 u76 76),(R Z6740 u40 40),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z2002 u40 40),(R Z2889 u88 88),Z4575⟩,⟨⟨(R u24 Z995 24),(R Z7177 u28 28),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2241,Z3417,Z5160⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5454 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1475 29),(R Z7772 u40 40),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u128 Z2478 128),Z3830⟩,⟨⟨(R u8 Z310 8),(R Z5661 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1846,(R Z2678 u124 124),Z4362⟩,⟨⟨Z671,Z6839,Z671,Z671⟩,(R u109 Z2116 109),(R Z2995 u124 124),(R Z4635 u103 103)⟩,⟨⟨(R Z1041 u88 88),Z7290,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2270,Z3488,Z5218⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5490,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2516 113),Z3881⟩,⟨⟨(R u65 Z441 65),(R (R Z5728 u96 96) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1869,Z2763,Z4452⟩,⟨⟨(R u80 Z807 80),Z6910,(R u80 Z807 80),(R u80 Z807 80)⟩,Z2176,(R u60 Z3060 60),Z4696⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R Z7523 u40 40),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u109 Z2322 109),Z3616,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5369 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z7698 u28 28),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u109 Z2365 109),Z3684⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z5560 u103 103),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1761,(R u113 Z2558 113),Z4196⟩,⟨⟨(R u12 Z518 12),(R Z5818 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1967,(R u24 Z2847 24),(R Z4537 u96 96)⟩,⟨⟨Z962,(R (R Z7120 u28 28) u40 40),Z962,Z962⟩,Z2218,Z3325,Z5123⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1406,Z7735,Z1406,Z1406⟩,(R (R Z2456 u40 40) u64 64),Z3763⟩,⟨⟨Z292,Z5621,Z292,Z292⟩,Z1818,(R u113 Z2615 113),Z4296⟩,⟨⟨(R Z563 u76 76),Z6757,(R Z563 u76 76),(R Z563 u76 76)⟩,Z2070,(R u113 Z2933 113),Z4600⟩,⟨⟨(R u24 Z1002 24),Z7224,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u60 Z2248 60),Z3434,Z5176⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5458 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7797 u40 40),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2491 49),Z3860⟩,⟨⟨(R Z347 u72 72),(R Z5708 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1853,(R u113 Z2708 113),(R Z4391 u103 103)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6848 u40 40),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2136,(R u60 Z3009 60),Z4656⟩,⟨⟨(R u24 Z1111 24),(R Z7346 u28 28),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z2292 u76 76) u124 124),Z3498,Z5240⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5497,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2522,Z4138⟩,⟨⟨(R u12 Z471 12),(R Z5736 u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u109 Z1905 109),Z2776,(R Z4471 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6984 u28 28) u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2182,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4715⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R Z7541 u40 40),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u45 Z2331 45),Z3632,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1349,(R (R Z7706 u28 28) u40 40),Z1349,Z1349⟩,(R u45 Z2384 45),Z3715⟩,⟨⟨(R u65 Z233 65),Z5582,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1770,(R u49 Z2579 49),(R Z4224 u103 103)⟩,⟨⟨Z538,Z5845,Z538,Z538⟩,Z1972,(R u128 Z2868 128),(R Z4547 u96 96)⟩,⟨⟨Z980,(R Z7129 u40 40),Z980,Z980⟩,Z2224,Z3333,(R Z5139 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5438,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z7744 u40 40),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3793⟩,⟨⟨(R Z296 u72 72),Z5634,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1826,(R u60 Z2645 60),(R Z4328 u96 96)⟩,⟨⟨(R u12 Z574 12),(R Z6795 u28 28),(R u12 Z574 12),(R u12 Z574 12)⟩,(R (R Z2080 u72 72) u103 103),(R u60 Z2958 60),Z4607⟩,⟨⟨Z1024,(R Z7249 u40 40),Z1024,Z1024⟩,Z2253,Z3454,Z5188⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5468,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1555 29),(R Z7801 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2508 113),Z3866⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5715 u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1858,Z2734,(R Z4427 u96 96)⟩,⟨⟨(R u80 Z712 80),(R Z6857 u40 40),(R u80 Z712 80),(R u80 Z712 80)⟩,Z2158,Z3041,Z4666⟩,⟨⟨(R u94 Z1141 94),(R Z7370 u40 40),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u45 Z2298 45),Z3506,(R (R Z5260 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5515,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,Z1733,(R u49 Z2528 49),(R Z4148 u96 96)⟩,⟨⟨Z484,(R Z5743 u96 96),Z484,Z484⟩,Z1943,Z2784,Z4506⟩,⟨⟨Z906,Z6995,Z906,Z906⟩,Z2186,(R (R Z3181 u30 30) u64 64),Z5084⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z7547,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u45 Z2336 45),Z3641,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5420 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1380,(R Z7712 u28 28),Z1380,Z1380⟩,(R u45 Z2397 45),Z3733⟩,⟨⟨Z255,(R (R Z5600 u96 96) u103 103),Z255,Z255⟩,Z1791,(R u49 Z2590 49),Z4239⟩,⟨⟨Z555,(R Z6723 u40 40),Z555,Z555⟩,Z1976,(R u128 Z2877 128),Z4564⟩,⟨⟨Z988,(R Z7147 u40 40),Z988,Z988⟩,Z2237,Z3341,(R Z5144 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7751,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u128 (R u80 Z2471 80) 128),Z3823⟩,⟨⟨(R u8 Z304 8),Z5645,(R u8 Z304 8),(R u8 Z304 8)⟩,Z1833,Z2670,Z4344⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z6830 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R u45 Z2096 45),Z2991,(R Z4624 u103 103)⟩,⟨⟨(R Z1036 u88 88),(R Z7269 u40 40),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u60 Z2259 60),Z3460,Z5204⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5477,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u113 Z2512 113),Z3876⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5721 u96 96),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,Z1864,Z2749,Z4443⟩,⟨⟨(R Z748 u16 16),(R Z6861 u40 40),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2164,Z3045,Z4686⟩,⟨⟨(R u24 Z1155 24),(R (R Z7514 u28 28) u40 40),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2314 109),Z3575,Z5273⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5533 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1749,(R u113 Z2549 113),Z4166⟩,⟨⟨Z504,Z5769,Z504,Z504⟩,Z1951,(R Z2809 u63 63),(R Z4520 u96 96)⟩,⟨⟨Z922,(R Z7011 u40 40),Z922,Z922⟩,Z2197,(R u128 (R u127 Z3242 127) 128),Z5093⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R Z7597 u40 40),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R u109 Z2356 109),Z3649,Z5335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5350,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1267 29),(R Z7691 u28 28),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2362 109),Z3679⟩,⟨⟨(R Z190 u72 72),(R Z5551 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1756,(R u113 Z2554 113),Z4175⟩,⟨⟨(R Z509 u76 76),Z5807,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1962,(R Z2836 u103 103),(R Z4531 u96 96)⟩,⟨⟨Z957,(R Z7045 u40 40),Z957,Z957⟩,Z2211,(R u128 Z3304 128),Z5111⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5429,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R Z7730 u28 28),Z1394,Z1394⟩,(R u109 Z2421 109),Z3759⟩,⟨⟨Z272,(R Z5606 u96 96),Z272,Z272⟩,(R Z1814 u103 103),(R u113 Z2605 113),(R Z4272 u96 96)⟩,⟨⟨(R Z560 u76 76),Z6741,(R Z560 u76 76),(R Z560 u76 76)⟩,Z2003,(R u49 Z2895 49),Z4582⟩,⟨⟨(R u24 Z996 24),(R Z7180 u40 40),(R u24 Z996 24),(R u24 Z996 24)⟩,Z2242,Z3427,Z5161⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5455 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1476 29),(R Z7773 u40 40),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u80 Z2479 80),Z3854⟩,⟨⟨Z320,Z5675,Z320,Z320⟩,Z1847,(R Z2679 u124 124),Z4364⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z6840 u40 40),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 Z2121 109),(R Z2996 u124 124),(R Z4643 u103 103)⟩,⟨⟨Z1095,(R Z7309 u28 28),Z1095,Z1095⟩,Z2273,Z3493,Z5220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5492,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2518 113),Z3938⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5730 u96 96) u103 103),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z1870,Z2764,Z4454⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z6948 u28 28),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,Z2177,(R u60 Z3066 60),Z4703⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z7531 u40 40),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3618,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5371 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z7699 u28 28),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,Z2381,Z3699⟩,⟨⟨Z194,Z5567,Z194,Z194⟩,Z1762,(R u49 Z2576 49),Z4204⟩,⟨⟨(R u12 Z519 12),(R Z5824 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1968,(R u24 Z2853 24),(R Z4538 u96 96)⟩,⟨⟨Z967,(R Z7121 u28 28),Z967,Z967⟩,Z2220,Z3327,Z5125⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5435 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z7741 u40 40),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R (R Z2457 u16 16) u40 40),Z3764⟩,⟨⟨Z293,Z5623,Z293,Z293⟩,Z1820,(R u113 Z2616 113),Z4314⟩,⟨⟨Z564,Z6761,Z564,Z564⟩,Z2073,(R (R Z2942 u89 89) u125 125),Z4602⟩,⟨⟨(R u24 Z1008 24),(R (R Z7240 u28 28) u40 40),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u12 Z2249 12),Z3437,Z5178⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5459 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z7798 u40 40),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2505 49),Z3861⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5709 u96 96) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1854,(R u113 Z2713 113),Z4403⟩,⟨⟨(R u80 Z708 80),Z6849,(R u80 Z708 80),(R u80 Z708 80)⟩,Z2150,(R Z3025 u63 63),Z4658⟩,⟨⟨Z1114,(R Z7350 u28 28),Z1114,Z1114⟩,(R (R Z2293 u76 76) u124 124),Z3500,Z5243⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5499,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2524 49),Z4142⟩,⟨⟨(R u12 Z472 12),(R Z5738 u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u109 Z1906 109),Z2779,(R Z4483 u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6987 u28 28),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2183,(R u45 (R u29 Z3115 29) 45),(R Z5062 u96 96)⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R Z7542 u40 40),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u45 Z2332 45),Z3633,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1352 94),(R (R Z7707 u28 28) u40 40),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5594,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1782,(R u49 Z2587 49),Z4227⟩,⟨⟨Z550,Z5848,Z550,Z550⟩,Z1973,Z2869,(R Z4548 u96 96)⟩,⟨⟨Z983,Z7139,Z983,Z983⟩,Z2225,Z3335,(R (R Z5140 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1441,(R Z7745 u40 40),Z1441,Z1441⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3794⟩,⟨⟨(R Z297 u72 72),Z5638,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1827,Z2651,Z4336⟩,⟨⟨(R u12 Z580 12),(R Z6798 u40 40),(R u12 Z580 12),(R u12 Z580 12)⟩,(R (R Z2081 u72 72) u103 103),(R u60 Z2959 60),Z4614⟩,⟨⟨Z1025,Z7254,Z1025,Z1025⟩,(R u60 Z2254 60),Z3455,Z5194⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5469,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1556 29),(R Z7809 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2509 113),Z3868⟩,⟨⟨(R u8 Z354 8),(R (R Z5717 u96 96) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1859,Z2743,(R Z4428 u96 96)⟩,⟨⟨Z724,(R Z6858 u40 40),Z724,Z724⟩,Z2159,(R u127 Z3042 127),Z4668⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z7375 u40 40),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u45 Z2303 45),Z3564,(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5516,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1735,(R u49 Z2529 49),(R Z4158 u103 103)⟩,⟨⟨Z492,(R Z5745 u96 96),Z492,Z492⟩,(R Z1945 u40 40),Z2785,Z4507⟩,⟨⟨Z908,(R Z7001 u40 40),Z908,Z908⟩,Z2187,(R (R Z3182 u30 30) u64 64),Z5088⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R (R Z7580 u28 28) u40 40),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u45 Z2337 45),Z3642,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5423 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1382 u28 28),(R Z7715 u28 28),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2409 109),Z3735⟩,⟨⟨(R u8 Z261 8),(R Z5601 u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1799,(R u49 Z2591 49),Z4240⟩,⟨⟨Z556,Z6724,Z556,Z556⟩,Z1996,Z2878,Z4568⟩,⟨⟨Z989,(R Z7148 u40 40),Z989,Z989⟩,Z2238,Z3375,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5449,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z7769 u40 40),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,(R u80 Z2474 80),Z3824⟩,⟨⟨(R u8 Z307 8),Z5648,(R u8 Z307 8),(R u8 Z307 8)⟩,Z1834,Z2673,Z4350⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z6831 u28 28) u40 40),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,Z2107,Z2992,(R Z4627 u103 103)⟩,⟨⟨(R Z1037 u88 88),Z7273,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u60 (R u12 Z2261 12) 60),Z3463,Z5209⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5479,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1659,(R u113 Z2513 113),Z3877⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5723 u96 96),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,Z1865,Z2750,Z4444⟩,⟨⟨(R u80 Z755 80),Z6863,(R u80 Z755 80),(R u80 Z755 80)⟩,Z2166,(R Z3049 u124 124),Z4687⟩,⟨⟨(R u24 Z1158 24),(R Z7515 u28 28),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2315 109),Z3613,Z5281⟩⟩,⟨⟨⟨Z177,(R (R Z5534 u96 96) u103 103),Z177,Z177⟩,Z1750,(R u113 Z2550 113),Z4170⟩,⟨⟨Z505,Z5774,Z505,Z505⟩,Z1953,(R u127 Z2815 127),(R (R Z4523 u96 96) u103 103)⟩,⟨⟨Z932,(R Z7013 u40 40),Z932,Z932⟩,Z2198,(R u127 (R (R Z3263 u95 95) u125 125) 127),Z5097⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),(R Z7605 u40 40),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R u109 Z2357 109),Z3651,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5365 u96 96) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z7694 u28 28),Z1307,Z1307⟩,(R u109 Z2363 109),Z3680⟩,⟨⟨(R Z191 u76 76),Z5552,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1759,(R u113 Z2556 113),Z4176⟩,⟨⟨(R Z511 u76 76),Z5809,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1963,Z2840,(R Z4535 u96 96)⟩,⟨⟨Z959,(R Z7087 u40 40),Z959,Z959⟩,Z2212,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5431,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1395,(R Z7733 u40 40),Z1395,Z1395⟩,(R u127 (R u109 Z2424 109) 127),Z3760⟩,⟨⟨Z282,Z5613,Z282,Z282⟩,Z1815,(R u113 Z2613 113),Z4280⟩,⟨⟨(R Z561 u76 76),(R Z6753 u28 28),(R Z561 u76 76),(R Z561 u76 76)⟩,Z2067,(R u113 Z2921 113),(R Z4592 u103 103)⟩,⟨⟨Z999,(R Z7207 u40 40),Z999,Z999⟩,(R u60 Z2245 60),Z3432,Z5163⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5456 u96 96) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R Z7774 u40 40),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u128 (R u80 Z2480 80) 128),Z3857⟩,⟨⟨Z340,Z5700,Z340,Z340⟩,Z1848,(R Z2680 u124 124),(R Z4378 u96 96)⟩,⟨⟨(R Z693 u16 16),Z6841,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 Z2122 109),(R Z2998 u124 124),(R Z4644 u103 103)⟩,⟨⟨(R u24 Z1107 24),(R Z7312 u40 40),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2279,Z3495,(R Z5224 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5494,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2519 113),Z4122⟩,⟨⟨Z459,(R Z5733 u96 96),Z459,Z459⟩,Z1871,Z2770,Z4462⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z6951 u40 40),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,Z2178,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z4704⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z7539 u40 40),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,Z2329,Z3619,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5393 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1345 94),(R Z7702 u28 28),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2382,Z3708⟩,⟨⟨(R u65 Z221 65),Z5577,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1763,(R u49 Z2577 49),(R Z4211 u96 96)⟩,⟨⟨(R u12 Z521 12),(R Z5833 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,Z1969,(R (R Z2861 u40 40) u64 64),(R Z4539 u96 96)⟩,⟨⟨Z968,(R Z7122 u28 28),Z968,Z968⟩,Z2221,Z3328,Z5134⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z7742 u40 40),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R (R Z2458 u16 16) u64 64),Z3767⟩,⟨⟨(R Z294 u72 72),(R Z5628 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1821,(R u113 Z2617 113),Z4322⟩,⟨⟨(R u12 Z567 12),(R Z6768 u28 28),(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R Z2078 u72 72) u103 103),Z2946,Z4603⟩,⟨⟨Z1018,(R Z7241 u28 28),Z1018,Z1018⟩,(R u60 Z2250 60),Z3451,Z5179⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5460 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7799 u40 40),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2506 113),Z3863⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5712 u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1855,(R u113 Z2719 113),Z4415⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z6850,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,Z2156,(R u127 Z3037 127),Z4659⟩,⟨⟨(R u94 Z1138 94),(R Z7354 u40 40),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R (R Z2294 u76 76) u124 124),Z3503,Z5245⟩⟩,⟨⟨⟨Z139,Z5504,Z139,Z139⟩,Z1712,(R u49 Z2525 49),(R Z4146 u96 96)⟩,⟨⟨(R u12 Z475 12),(R Z5739 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1920 u103 103),Z2781,Z4495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2184,Z3158,Z5069⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z7543 u40 40),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R u45 Z2333 45),Z3635,(R Z5316 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1357 u89 89),(R (R Z7708 u28 28) u40 40),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u45 Z2393 45),Z3719⟩,⟨⟨Z247,(R Z5598 u96 96),Z247,Z247⟩,Z1783,(R u49 Z2588 49),Z4228⟩,⟨⟨Z551,Z5855,Z551,Z551⟩,Z1974,(R u128 Z2871 128),Z4556⟩,⟨⟨Z985,(R Z7145 u40 40),Z985,Z985⟩,Z2235,Z3337,(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z7746 u40 40),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R u80 Z2468 80),Z3799⟩,⟨⟨(R Z299 u72 72),Z5639,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1828,Z2661,Z4342⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z6810 u40 40),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z2083,(R u60 Z2962 60),Z4616⟩,⟨⟨Z1031,(R Z7257 u40 40),Z1031,Z1031⟩,(R u12 Z2257 12),Z3456,(R Z5197 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5474,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1565 29),(R u113 Z2510 113),Z3874⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5718 u96 96),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,Z1860,Z2744,Z4436⟩,⟨⟨(R Z746 u16 16),(R Z6859 u40 40),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2160,(R u127 Z3043 127),Z4675⟩,⟨⟨Z1148,(R Z7490 u28 28),Z1148,Z1148⟩,(R u45 Z2306 45),Z3566,(R Z5264 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5517,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,Z1736,(R u49 Z2530 49),Z4162⟩,⟨⟨Z495,(R Z5748 u96 96),Z495,Z495⟩,(R Z1946 u40 40),Z2786,(R Z4515 u96 96)⟩,⟨⟨Z920,(R Z7009 u40 40),Z920,Z920⟩,Z2188,(R u128 Z3195 128),Z5090⟩,⟨⟨(R u24 Z1216 24),(R Z7582 u28 28),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u45 Z2338 45),Z3644,(R Z5329 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1383 u28 28),(R Z7716 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u127 (R u109 Z2411 109) 127),Z3741⟩,⟨⟨(R u8 Z262 8),(R Z5602 u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,Z1800,(R u113 Z2602 113),Z4246⟩,⟨⟨Z557,Z6732,Z557,Z557⟩,(R Z1999 u40 40),(R u128 Z2880 128),Z4571⟩,⟨⟨(R u24 Z990 24),(R Z7149 u40 40),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2239,Z3395,Z5152⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z7770 u40 40),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,(R u80 Z2476 80),Z3825⟩,⟨⟨(R u8 Z308 8),(R Z5658 u96 96),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1838,(R Z2675 u124 124),Z4352⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6832 u28 28),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 Z2110 109),(R Z2993 u124 124),(R Z4628 u103 103)⟩,⟨⟨(R Z1038 u88 88),Z7275,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u60 (R u12 Z2262 12) 60),Z3464,(R Z5211 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5484 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2514 113),Z3878⟩,⟨⟨(R u1 Z408 1),(R (R Z5726 u96 96) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1866,Z2751,Z4447⟩,⟨⟨(R u80 Z759 80),(R Z6893 u40 40),(R u80 Z759 80),(R u80 Z759 80)⟩,Z2170,(R u60 Z3054 60),Z4688⟩,⟨⟨Z1167,(R Z7516 u28 28),Z1167,Z1167⟩,(R u109 Z2318 109),Z3614,(R Z5286 u103 103)⟩⟩,⟨⟨⟨Z183,(R Z5537 u96 96),Z183,Z183⟩,Z1751,(R u113 Z2551 113),Z4171⟩,⟨⟨(R Z506 u76 76),Z5784,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1954,(R u127 Z2822 127),(R (R Z4524 u96 96) u103 103)⟩,⟨⟨Z933,Z7016,Z933,Z933⟩,Z2199,(R u128 (R u127 Z3292 127) 128),Z5098⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),(R Z7608 u40 40),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R u109 Z2359 109),Z3672,(R Z5341 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5368 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,(R (R Z7697 u28 28) u40 40),Z1327,Z1327⟩,(R u109 Z2364 109),Z3682⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z5557,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1760,(R u113 Z2557 113),Z4182⟩,⟨⟨Z512,Z5812,Z512,Z512⟩,Z1964,Z2841,(R Z4536 u96 96)⟩,⟨⟨Z960,(R Z7099 u40 40),Z960,Z960⟩,Z2217,Z3317,Z5120⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5432 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1396,Z7734,Z1396,Z1396⟩,Z2435,Z3762⟩,⟨⟨Z291,Z5620,Z291,Z291⟩,(R Z1817 u103 103),(R u113 Z2614 113),Z4295⟩,⟨⟨(R Z562 u76 76),(R Z6756 u40 40),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2068,(R u113 Z2927 113),Z4596⟩,⟨⟨(R u24 Z1001 24),Z7212,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u12 Z2246 12),Z3433,Z5174⟩⟩,⟨⟨⟨Z88,(R Z5457 u96 96),Z88,Z88⟩,⟨(R u94 (R u93 Z1532 93) 94),Z7776,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u128 (R u80 Z2481 80) 128),Z3858⟩,⟨⟨Z343,Z5703,Z343,Z343⟩,Z1852,(R u49 Z2682 49),(R Z4380 u96 96)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6842,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 Z2128 109),Z2999,Z4655⟩,⟨⟨(R u24 Z1108 24),(R (R Z7345 u28 28) u40 40),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R Z2291 u76 76) u124 124),Z3496,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5495,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2521 113),Z4130⟩,⟨⟨(R u12 Z460 12),(R Z5734 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u45 Z1873 45),Z2772,Z4464⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z6952,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,Z2179,(R (R u60 (R Z3077 u28 28) 60) u64 64),Z4714⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R Z7540 u40 40),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u45 Z2330 45),Z3620,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5401,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1346 94),(R (R Z7705 u28 28) u40 40),(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u45 Z2383 45),Z3710⟩,⟨⟨(R u65 Z227 65),Z5579,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1765,(R u49 Z2578 49),Z4220⟩,⟨⟨(R u12 Z522 12),Z5838,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1971,Z2867,(R Z4546 u96 96)⟩,⟨⟨Z970,(R Z7125 u28 28),Z970,Z970⟩,Z2223,Z3331,(R Z5138 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z7743 u40 40),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3773⟩,⟨⟨(R Z295 u72 72),Z5633,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1822,Z2628,(R Z4326 u96 96)⟩,⟨⟨(R u12 Z569 12),(R Z6771 u40 40),(R u12 Z569 12),(R u12 Z569 12)⟩,(R (R Z2079 u72 72) u103 103),(R u60 Z2947 60),Z4604⟩,⟨⟨Z1023,(R Z7245 u28 28),Z1023,Z1023⟩,(R u60 (R u12 Z2252 12) 60),Z3452,Z5183⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5462 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1554 29),(R Z7800 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113),Z3864⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5713 u96 96),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1857,(R (R Z2731 u85 85) u125 125),(R Z4426 u96 96)⟩,⟨⟨(R u94 (R u80 Z711 80) 94),(R Z6856 u40 40),(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,Z2157,(R u127 Z3038 127),Z4660⟩,⟨⟨(R u94 Z1139 94),(R Z7362 u40 40),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u45 Z2297 45),Z3505,(R Z5259 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5510 u96 96),Z141,Z141⟩,Z1723,(R u49 Z2527 49),(R Z4147 u96 96)⟩,⟨⟨Z478,(R Z5741 u96 96),Z478,Z478⟩,Z1924,Z2782,Z4498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6994,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2185,(R Z3179 u64 64),(R Z5077 u96 96)⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R Z7544 u40 40),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,(R u45 Z2335 45),Z3639,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5419,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,(R (R Z7709 u28 28) u40 40),Z1360,Z1360⟩,(R u45 Z2395 45),Z3724⟩,⟨⟨(R u8 Z249 8),(R Z5599 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,Z1789,(R u49 Z2589 49),Z4235⟩,⟨⟨Z554,Z5858,Z554,Z554⟩,Z1975,(R u128 Z2874 128),(R Z4560 u103 103)⟩,⟨⟨Z986,(R Z7146 u40 40),Z986,Z986⟩,Z2236,Z3339,(R Z5142 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5443 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z7748,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R u80 Z2470 80),Z3800⟩,⟨⟨Z300,Z5643,Z300,Z300⟩,Z1832,Z2667,Z4343⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z6829 u28 28),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R u45 Z2084 45),Z2965,(R Z4623 u103 103)⟩,⟨⟨Z1035,(R Z7265 u40 40),Z1035,Z1035⟩,(R u60 (R u12 Z2258 12) 60),Z3458,(R Z5200 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5476,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1567 29),(R u113 Z2511 113),Z3875⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5720 u96 96),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,Z1862,Z2748,Z4442⟩,⟨⟨(R Z747 u16 16),(R Z6860 u40 40),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2162,(R u127 Z3044 127),Z4679⟩,⟨⟨(R u24 Z1154 24),(R Z7493 u40 40),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 Z2312 45),Z3572,(R Z5266 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5523,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,Z1737,(R u49 Z2532 49),Z4163⟩,⟨⟨Z503,(R Z5764 u103 103),Z503,Z503⟩,(R Z1948 u40 40),Z2787,(R Z4519 u96 96)⟩,⟨⟨Z921,(R Z7010 u40 40),Z921,Z921⟩,Z2189,(R u128 Z3196 128),(R Z5091 u96 96)⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R Z7589 u40 40),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u45 Z2339 45),Z3647,(R Z5332 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1384 u28 28),(R Z7720 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2412 109),Z3756⟩,⟨⟨(R u8 Z263 8),(R Z5603 u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,(R Z1812 u103 103),(R u113 Z2603 113),Z4247⟩,⟨⟨Z558,Z6739,Z558,Z558⟩,(R Z2001 u40 40),(R u128 Z2883 128),Z4572⟩,⟨⟨Z992,(R Z7150 u40 40),Z992,Z992⟩,Z2240,Z3399,Z5153⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1473 29),(R Z7771 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3829⟩,⟨⟨(R u8 Z309 8),(R Z5659 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1845,(R Z2676 u124 124),Z4354⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6833 u28 28),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u109 Z2115 109),(R Z2994 u124 124),(R Z4631 u103 103)⟩,⟨⟨(R Z1040 u88 88),Z7284,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2269,Z3467,Z5216⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5486 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2515 113),Z3879⟩,⟨⟨(R u65 Z434 65),(R (R Z5727 u96 96) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1867,Z2754,Z4451⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z6894,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,Z2175,(R u60 Z3055 60),Z4695⟩,⟨⟨Z1193,(R Z7517 u28 28),Z1193,Z1193⟩,(R u109 Z2319 109),Z3615,Z5293⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5538 u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1753,(R u113 Z2552 113),Z4172⟩,⟨⟨(R Z507 u76 76),(R Z5792 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1956,(R u127 Z2828 127),(R Z4527 u96 96)⟩,⟨⟨Z934,Z7017,Z934,Z934⟩,Z2209,(R u128 (R u127 Z3293 127) 128),(R Z5104 u96 96)⟩,⟨⟨(R u29 Z1255 29),(R Z7688 u28 28),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2360 109),Z3675,Z5345⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16840 ok16840)
