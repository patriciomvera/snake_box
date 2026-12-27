import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s29052 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144009973803499566) (lf 286739) (lf 286739)) (node (lf 7046897713) (lf 918828887084433452) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874309) (lf 7674485120582419595272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 7084234350616960499728) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781442908838841073806) (lf 8265060179407863906358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 7305793433487435923464) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 15570305128) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114910844559497) (lf 8264852997332330070040) (lf 114910844559497) (lf 114910844559497)) (node (lf 4353710855362368127014) (lf 9372026976508780085344) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 1728667) (lf 7674638245168773726220) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 9076843010646034153510) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 828746454143238280) (lf 783713201413275678) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341871) (lf 15570526312) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 16375775348) (lf 16443580645) (lf 16443580645)) (node (lf 1080971122617221136) (lf 9002983993249698086980) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796782) (lf 11141120038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743115) (lf 774698305577123856) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 1080969471201968192) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415315) (lf 8707800026287440527368) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114783975) (lf 7969786163542802956324) (lf 17114783975) (lf 17114783975))) (node (node (lf 83572884127876) (lf 95667712540696) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076626847213796245654) (lf 1098963530357309448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587351) (lf 7305586271203111387150) (lf 17114587351) (lf 17114587351)) (node (lf 3195205) (lf 8560181059691454447664) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459918) (lf 7527136360068471586846) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70373106761784) (lf 90170356400164) (lf 70373106761784) (lf 70373106761784)) (node (lf 7986798631) (lf 1107982275289464880) (lf 7986798631) (lf 7986798631)) (node (lf 1080971123154092056) (lf 972886379753832518) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 13221798021) (lf 131954482479176) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 8265006131814288850990) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 9127854088) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 129754720993336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87420906365067) (lf 7527091316375616405520) (lf 87420906365067) (lf 87420906365067)) (node (lf 132504104607917) (lf 9372026958916594040896) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 9933258764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798329) (lf 891802894763343908) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615985504407) (lf 8855301930079440338968) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 10403037198) (lf 12416639129) (lf 12416639129)) (node (lf 1013431976714764496) (lf 6493992582353198022670) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162479) (lf 8781713125362212110384) (lf 3162479) (lf 3162479))) (node (node (lf 1026915284114751620) (lf 123155906297886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 1107982275759226928) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 114359142449232) (lf 16175145191) (lf 16175145191)) (node (lf 963877533244899358) (lf 1071971069114302544) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 10134610055) (lf 17046986878) (lf 10134610055) (lf 10134610055)) (node (lf 4058562945784431853606) (lf 8855401021365870575662) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 53331750363153) (lf 9076545756577952743432) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 130855172161606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898509) (lf 8265060158517142978576) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 139651667968076) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564384921) (lf 118756651761676) (lf 14564384921) (lf 14564384921)) (node (lf 16376365244) (lf 7231952430489609371686) (lf 16376365244) (lf 16376365244))) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 127553751908456) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 936831195797913622) (lf 1990887) (lf 1990887)) (node (lf 878288798419763216) (lf 1098979472739041336) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 3825524773) (lf 9371729710346070769708) (lf 3825524773) (lf 3825524773)) (node (lf 126458200121538) (lf 1108013062084804712) (lf 126458200121538) (lf 126458200121538)) (node (lf 110016382146554406048989228) (lf 8560027923010472411158) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 918841537910636588)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1080958476085690412) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 747678911131074568) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 129753378816036) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83572548509828) (lf 8855121781696298680336) (lf 83572548509828) (lf 83572548509828)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (node (lf 7852466245) (lf 8781532959386884407304) (lf 7852466245) (lf 7852466245)) (node (lf 2007283) (lf 135255903092846) (lf 2007283) (lf 2007283))) (node (node (lf 936845489248256140) (lf 6715389545532692463640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091751) (lf 698140414741495816) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 7305739392490930634764) (lf 1843421) (lf 1843421)) (node (lf 1729453182927241280) (lf 7674674293757002055728) (lf 1729453182927241280) (lf 1729453182927241280))) (node (node (lf 972878684850667656) (lf 8264925058224903012382) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 16510050422) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 828752501322219556) (lf 15906676933) (lf 15906676933)) (node (lf 878288798956634136) (lf 9076843027138708570180) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 2483134469) (lf 963877535526600768) (lf 2483134469) (lf 2483134469)) (node (lf 216197523944275980) (lf 9372026947921477763116) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 486432745389113412) (lf 90169080578056) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 8855211853688846254096) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672337) (lf 8265060184905422045248) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 8707836055084459556872) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 7969822192339821985828) (lf 16577781943) (lf 16577781943))) (node (node (lf 17044108140563) (lf 9371729699350954491928) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543159) (lf 85222084411404) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 7969930285327948841008) (lf 3227975) (lf 3227975))) (node (node (lf 1351843) (lf 8855301933377975222302) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 891803996086911014) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257863) (lf 1044936278552674360) (lf 15638257863) (lf 15638257863)) (node (lf 783715955963707422) (lf 1044943973791891526) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 2617319431) (lf 13691805772) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 11677532206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 7969732104954111623176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722499121) (lf 108864805060676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938927759) (lf 864770298124697616) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080969475564880044) (lf 1080976068271767624) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5973401673) (lf 936830095749414924) (lf 5973401673) (lf 5973401673)) (node (lf 16443449529) (lf 9076770951952484466724) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782161559) (lf 963853888912949272) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 882790748645785614) (lf 516139) (lf 516139)) (node (lf 123709823844560) (lf 7674638246268285353998) (lf 123709823844560) (lf 123709823844560)) (node (lf 3228023) (lf 7674728341350577111096) (lf 3228023) (lf 3228023))) (node (node (lf 3691372583) (lf 8855401012569777553438) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 891820488761327684) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 91269531746326) (lf 7449976939) (lf 7449976939)) (node (lf 1080971123556745246) (lf 1044953869396541528) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 864791188845625398) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078722576) (lf 7305703361494888349704) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919587536) (lf 127557308317776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175837705) (lf 123154966773776) (lf 26939175837705) (lf 26939175837705)) (node (lf 3758506020) (lf 8855446073854818779212) (lf 3758506020) (lf 3758506020)) (node (lf 778315) (lf 135249326424076) (lf 778315) (lf 778315)) (node (lf 70927023792239) (lf 828753599491670054) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 48932092846089) (lf 9371954879332323426328) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559213) (lf 747682760361295894) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 82473305243670) (lf 1925315) (lf 1925315)) (node (lf 819744752043212816) (lf 8707755023276515573828) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 3288653833) (lf 100067101294636) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575395639430) (lf 6124949611188743929864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726093) (lf 7969822184643240591382) (lf 15906726093) (lf 15906726093)) (lf 1008900885470511148)))) (node (node (node (node (lf 1204359) (lf 1080963977066709046) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 8265060173910305767468) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 891794099207192584) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 96768163708966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624270987) (lf 7084261372214724771856) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 8855401025763917086774) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 16509829238) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 7895981166252251250712) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 792718755695558664) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620447) (lf 7969930265536739541004) (lf 8523620447) (lf 8523620447)) (node (lf 3211535) (lf 7674728336952530599984) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 819741998432305182) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 792723704772952100) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 90169886638116) (lf 15369543845) (lf 15369543845)) (node (lf 878307490654584856) (lf 1071964472044535876) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 10000343173) (lf 1144019869408149568) (lf 10000343173) (lf 10000343173)) (node (lf 486415151055273996) (lf 100067235512366) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 114912724082885) (lf 107761266884616) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946225) (lf 130853695766576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401546) (lf 783705504831881232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 123158187999296) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 8707908112678497615880) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 7969876235535350530084) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327059) (lf 7896026202248525037592) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558553) (lf 747682759690207244) (lf 35737953558553) (lf 35737953558553)) (node (lf 576514084926324816) (lf 114358739402766) (lf 576514084926324816) (lf 576514084926324816)) (node (lf 3244369) (lf 8560262124484747264048) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 1080950779504295966) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 1107976778201088038) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 1044942875622441028) (lf 16040911015) (lf 16040911015)) (node (lf 878301993499017246) (lf 8560262142076933308496) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 7896125293534955274286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 738665114269679624) (lf 1712209) (lf 1712209)) (node (lf 70926083956785) (lf 129755526299716) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 711647915559436422) (lf 8855301925681393827856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1080969475564863632) (lf 17046683720) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106505241) (lf 82472767504396) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306548920) (lf 9076843009546522525732) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 118208171532423) (lf 112160387203096) (lf 118208171532423) (lf 118208171532423)) (node (lf 67074370453546) (lf 85222218694678) (lf 67074370453546) (lf 67074370453546)) (node (lf 942183) (lf 8707836058382994440206) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 882806690624864312) (lf 3187075) (lf 3187075))) (node (node (lf 127005338427527) (lf 9372026940224896368670) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 936857584546742342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 114359276273686) (lf 16040943819) (lf 16040943819)) (node (lf 783720904101576748) (lf 8781713156148537688168) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 1677860873) (lf 1080987068958376032) (lf 1677860873) (lf 1677860873)) (node (lf 131403519221927) (lf 8265006136212335362102) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353681) (lf 8781442887394336833544) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 127557845188696) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 360314359609671692) (lf 9372026932528314974224) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 7785087012) (lf 131955757547606) (lf 7785087012) (lf 7785087012)) (node (lf 1827037) (lf 7969732107153134878732) (lf 1827037) (lf 1827037)) (node (lf 4686022498755334094910) (lf 891803994274971686) (lf 4686022498755334094910) (lf 4686022498755334094910))) (node (node (lf 84122774184073) (lf 7084324430306089467934) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 11007123492) (lf 4362592311) (lf 4362592311)) (node (lf 1597603) (lf 12349243448) (lf 1597603) (lf 1597603)) (node (lf 107212047974416) (lf 7969930296323065118788) (lf 107212047974416) (lf 107212047974416))) (node (node (lf 7046750217) (lf 9371765739143089799212) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 7305541231908302716936) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 8560172038198548529174) (lf 16175177933) (lf 16175177933)) (lf 819750800632234030)))) (node (node (node (node (lf 1335435) (lf 105564055601216) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 123156845821996) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 82472499068936) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 118758396592166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020038157) (lf 8855148803294062952464) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622097) (lf 918839882200711232) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 9076689871766028861448) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086115580952630) (lf 8560036937906308562980) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7748434236364146507923) (lf 6715398552731947221016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 936833943771676680) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 9076734909961325903884) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 8781532981377116962864) (lf 3211559) (lf 3211559))) (node (node (lf 51681207509006) (lf 8264961087021922041886) (lf 51681207509006) (lf 51681207509006)) (node (lf 1581121) (lf 972867689868099620) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 972874286468104240) (lf 7047274535) (lf 7047274535)) (node (lf 10939990040) (lf 936857582734803014) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 11074117765) (lf 589891) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 9371765740242601426990) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 127552476479496) (lf 130305886871693) (lf 130305886871693)) (node (lf 70926084202577) (lf 108863999754296) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 25840603766799) (lf 8855220860888101011472) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 8855401031261475225664) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798002144061571270) (lf 78074720927756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896681) (lf 882795695508586532) (lf 16577896681) (lf 16577896681))) (node (node (lf 87421443301523) (lf 864774696171208728) (lf 87421443301523) (lf 87421443301523)) (node (lf 466969) (lf 1044920335097200652) (lf 466969) (lf 466969)) (node (lf 70375254458448) (lf 130851414065166) (lf 70375254458448) (lf 70375254458448)) (node (lf 3309923) (lf 8707908134668730171440) (lf 3309923) (lf 3309923))) (node (node (lf 3020201989) (lf 8265060166213724373022) (lf 3020201989) (lf 3020201989)) (node (lf 1597507) (lf 972874286937866288) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 936857584076980294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 10940039198) (lf 9076843033735778336848) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 117659421818926) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 7674593206973476683784) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 114362497499206) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 783713206178758790) (lf 1008885487811231760) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 942131) (lf 1144046255204073544) (lf 942131) (lf 942131)) (node (lf 53332287234073) (lf 101164465455116) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443613373) (lf 7969786164642314584102) (lf 16443613373) (lf 16443613373))) (node (node (lf 7896026205551489900690) (lf 117657945423896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 91269868191782) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 747680011448008726) (lf 1990885) (lf 1990885)) (node (lf 3244417) (lf 7969930289725995352120) (lf 3244417) (lf 3244417))) (node (node (lf 1035923583015338118) (lf 95669054717996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125357547602052) (lf 1044949473161969744) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 10067378198) (lf 1941613) (lf 1941613)) (lf 94568939323436))) (node (node (node (lf 79791760533807327459983364) (lf 5829855753602429288464) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131404458746023) (lf 963870381587365942) (lf 131404458746023) (lf 131404458746023)) (node (lf 1080987069898653840) (lf 7674674271766769500168) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16443662547) (lf 14496563288) (lf 16443662547) (lf 16443662547))) (node (node (lf 114910844559503) (lf 7084261376612771282968) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508503) (lf 139654083887216) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 6789149493632830849036) (lf 1827027) (lf 1827027)) (node (lf 140203706269886) (lf 8560262118987189125158) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119309428007063) (lf 7895981169550786134046) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309039) (lf 13154607172) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 14496727128) (lf 7852564549) (lf 7852564549)) (node (lf 13087408144) (lf 936856483223175236) (lf 13087408144) (lf 13087408144))) (node (node (lf 3825508361) (lf 7896071249239915102252) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745223) (lf 78074452492296) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 91270471270436) (lf 15906676909) (lf 15906676909)) (lf 1008901984982138926))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864791194952532022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 11543314476) (lf 7046832137) (lf 7046832137)) (node (lf 44535120437257) (lf 8559928836122088685576) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 114360215797796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79174032212100) (lf 7526956208386795044880) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959783715651726) (lf 8855355989767643299894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 7674728314962298044424) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 130857722298476) (lf 2007157) (lf 2007157))) (node (node (lf 792713258540826760) (lf 8855148807692109463576) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4353710855362368126998) (lf 698134917183275016) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1663131) (lf 7969786150348663422988) (lf 1663131) (lf 1663131)) (node (lf 70926084087873) (lf 1044926381605847078) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 972861642219094152) (lf 7527055295275178770462) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341855) (lf 15838961772) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 16509993078) (lf 15638241477) (lf 15638241477)) (node (lf 1144003925214478352) (lf 9076770969544670511172) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 872488965) (lf 12885450816) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 9371909854331165917228) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 7674521149379438624776) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788374702) (lf 101166881374256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 1144019866924679232) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748119) (lf 9076734907762302648328) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 8560081973902582349860) (lf 17114783959) (lf 17114783959))) (node (node (lf 10000416900) (lf 7895990173451506008088) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651826838) (lf 1107970729612066824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038111) (lf 7969669057857863204878) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 8707755012281399296048) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140077751713934) (lf 105563719991326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70373106761776) (lf 792724804284579878) (lf 70373106761776) (lf 70373106761776)) (node (lf 6912794663) (lf 96766956404784) (lf 6912794663) (lf 6912794663)) (node (lf 1144021517937393688) (lf 8707908146763358076998) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 7231862348606289805445) (lf 139651063988296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 8855301942174068244526) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 6125057697579801018376) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 130854232637496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96216999387275) (lf 100065222246416) (lf 96216999387275) (lf 96216999387275)) (node (lf 132503030833297) (lf 13690830920) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 738671712144752652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577667257) (lf 8560262117887677497380) (lf 16577667257) (lf 16577667257))) (node (node (lf 118208171548823) (lf 9371810764144247308312) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 738675560569667598) (lf 12953526425) (lf 12953526425)) (node (lf 123709958095064) (lf 8560027918612425900046) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 1062946277673500720) (lf 3285391) (lf 3285391))) (node (node (lf 125355399856260) (lf 131951999451166) (lf 125355399856260) (lf 125355399856260)) (node (lf 1614019) (lf 96767426166832) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 1044953870738718808) (lf 16175145189) (lf 16175145189)) (node (lf 1008895937332641822) (lf 8707908156658962727000) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (node (lf 4058499894839557275662) (lf 9371909855430677545006) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 62127843385361) (lf 747672313524437000) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 135253218738246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854089) (lf 8855355968876922372112) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623077) (lf 8265105227498765598796) (lf 3825623077) (lf 3825623077)) (node (lf 15101272217) (lf 127552744914956) (lf 15101272217) (lf 15101272217)) (node (lf 15839494332) (lf 7674674288259443916838) (lf 15839494332) (lf 15839494332))) (node (node (lf 31337759301641) (lf 8855401009271242670104) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 130852286791790) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1044917586855002134) (lf 1892547) (lf 1892547)) (node (lf 774708755769425936) (lf 7674737355146901635140) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 2617548809) (lf 7084369473998944649260) (lf 2617548809) (lf 2617548809)) (node (lf 117661100425350) (lf 5239505895649074839560) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429734148749316948012) (lf 9076536757075279380502) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 963877534855512118) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1144008871808401452) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 792714907404861448) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584177088541573166) (lf 130852890460196) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1006739467) (lf 9371630615761105649680) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 131953610063926) (lf 3288719405) (lf 3288719405)) (node (lf 63777580662852) (lf 9076680864566774104072) (lf 63777580662852) (lf 63777580662852)) (node (lf 2007269) (lf 15972958318) (lf 2007269) (lf 2007269))) (node (node (lf 936845489248256136) (lf 7084324427007554584600) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107859607) (lf 10402988040) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 7674674273965792755724) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 8560118009296671146032) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850651272) (lf 8855220868584682405918) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114341567) (lf 1269888) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 1062939681945911332) (lf 15906676901) (lf 15906676901)) (node (lf 774708756306296856) (lf 1044942874280263748) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 4630618117) (lf 1008911880586788928) (lf 4630618117) (lf 4630618117)) (node (lf 486415151055323172) (lf 7084369475098456277038) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 360330306353922060) (lf 91268592222216) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 62129856946281) (lf 118759067680816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774698310208405636) (lf 9371720687753653223440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 8855355995265201438784) (lf 4362477585) (lf 4362477585)) (node (lf 119311441649815) (lf 8781623031379431981064) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 8560118002699601379364) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 7084369463003828371480) (lf 30238650343447) (lf 30238650343447)) (node (lf 466999) (lf 10403020812) (lf 466999) (lf 466999)) (node (lf 70925010329689) (lf 96766553096206) (lf 70925010329689) (lf 70925010329689)) (node (lf 3260743) (lf 8560226095687728234544) (lf 3260743) (lf 3260743))) (node (node (lf 1368227) (lf 918821190503039006) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 936839992360697894) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 891820488291565636) (lf 15638257831) (lf 15638257831)) (node (lf 783713201077731358) (lf 8781713137456840015942) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 4764803079) (lf 1080976071694614604) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 1080959575597318190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 8560027915313891016712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084153425) (lf 114362363281476) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 96217938911371) (lf 7527136352371890192400) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961229026328720) (lf 14362001480) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973401625) (lf 972858892768444428) (lf 5973401625) (lf 5973401625)) (node (lf 15638143161) (lf 972867688056160292) (lf 15638143161) (lf 15638143161))) (node (node (lf 100615985488019) (lf 1008889885857742872) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 936833944174329870) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 7674728318260832927758) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7969876246530466807864) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952352403462) (lf 9371909846634584522782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 972885282054144068) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 101165136543766) (lf 16040960235) (lf 16040960235)) (node (lf 1144003926154002462) (lf 8781713147352444665944) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 13356032135) (lf 1080981571400237142) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 7527136373262611120182) (lf 131403519221931) (lf 131403519221931)) (node (lf 132506252353741) (lf 7674638242969750470664) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 130855843250256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 63775432917028) (lf 9371954907919625748556) (lf 63775432917028) (lf 63775432917028)) (node (lf 680011) (lf 9396289548) (lf 680011) (lf 680011)) (node (lf 70927023792223) (lf 7969876236634862157862) (lf 70927023792223) (lf 70927023792223))) (node (node (lf 48380189523976) (lf 9372026936926361485336) (lf 48380189523976) (lf 48380189523976)) (node (lf 1581245) (lf 792718756635082774) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 11007066148) (lf 1925283) (lf 1925283)) (node (lf 864780748316999696) (lf 8781541999571487998020) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 7046832167) (lf 7896026213243641315372) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453701) (lf 6493884492663606050824) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 9076626829067826954262) (lf 15906726061) (lf 15906726061)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335431) (lf 1080971125167358006) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 8855355984270085161004) (lf 11611234443) (lf 11611234443)) (node (lf 3837319128084159971396) (lf 936830095480979464) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 140203907735783) (lf 101166210285606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 711647910793822224) (lf 13624500363) (lf 13624500363)) (node (lf 4362477615) (lf 9371909859828724056118) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254343) (lf 8560181037701221892104) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 6494001601647080685604) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 828747552714588168) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 8560226075896518934540) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 7969876242132420296752) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 7527091324072197799966) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 828752501791981604) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 828759098391986224) (lf 1892455) (lf 1892455)) (node (lf 89620398800920) (lf 7969930297422576746566) (lf 89620398800920) (lf 89620398800920)))) (node (node (node (lf 11074084997) (lf 1144021520621748288) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 7896026214343152943150) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 108860778528776) (lf 130306155323595) (lf 130306155323595)) (node (lf 70926084202601) (lf 135251742343216) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 918828891447050372) (lf 7527055287578597376016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164759) (lf 8781695088973470040072) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 8560172045895129923620) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327047) (lf 8264961083723387158552) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655833) (lf 882790748511567884) (lf 3825655833) (lf 3825655833)) (node (lf 53332622901328) (lf 118756785979406) (lf 53332622901328) (lf 53332622901328)) (node (lf 3277145) (lf 8707836077074692112432) (lf 3277145) (lf 3277145))) (node (node (lf 368677) (lf 1144001175227007006) (lf 368677) (lf 368677)) (node (lf 106115624304816) (lf 828759098861748272) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781959) (lf 1071964473386713156) (lf 16577781959) (lf 16577781959)) (node (lf 864780749256523806) (lf 972891877311971408) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 8265060175009817395246) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 6494001586253917896712) (lf 53331750395977) (lf 53331750395977)) (node (lf 4169459615997977296944) (lf 130855037943876) (lf 4169459615997977296944) (lf 4169459615997977296944))) (node (node (lf 783705509597364358) (lf 9371810759746200797200) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 1008923970718318664) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 90169349013516) (lf 6510288969) (lf 6510288969)) (node (lf 135255501242552) (lf 6789194543922755797030) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 118209782210711) (lf 7896125281440327368728) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1269908) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 9076770939857856561166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 7674737348549831868472) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 7084333445201925619756) (lf 127005875298439) (lf 127005875298439)) (node (lf 125358017388738) (lf 972886381565771846) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943787) (lf 118757322850326) (lf 16040943787) (lf 16040943787)) (node (lf 819749701120606252) (lf 1062977063999078504) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 40133852274697) (lf 1144037461594194016) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 8855301946572114755638) (lf 131403519221903) (lf 131403519221903)) (node (lf 131956429430988) (lf 792708309798223880) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085497268139327664) (lf 129756868477016) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 360314359609655304) (lf 6346391613663047041048) (lf 360314359609655304) (lf 360314359609655304)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 8560027917512914272268) (lf 1810643) (lf 1810643)) (node (lf 140204243271902) (lf 7969930279830390702118) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715094462613) (lf 774706002158518302) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 11141341222) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 13154549828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 918841536031588368) (lf 8560226106682844512324) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 3825606693) (lf 864785691287486508) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852103) (lf 7674476113383164837896) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901)) (lf 864786796906020910)))) (node (node (node (node (lf 1597579) (lf 107215269199936) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 6051207670890045292552) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 127554489745446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167521805) (lf 9371657637358869921808) (lf 5167521805) (lf 5167521805)) (node (lf 62126769446959) (lf 12885491776) (lf 62126769446959) (lf 62126769446959)) (node (lf 3468384250458863616022) (lf 891787501600555016) (lf 3468384250458863616022) (lf 3468384250458863616022)) (node (lf 17114783987) (lf 8707610890496253411364) (lf 17114783987) (lf 17114783987))) (node (node (lf 83572884127876) (lf 7084333434206809341976) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 972862740790706184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 936825696897597452) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 882802292578353200) (lf 3260711) (lf 3260711))) (node (node (lf 855771350710796430) (lf 8855256897381701435422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 70922862534705) (lf 1044925283906158628) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986864231) (lf 1044931880506163248) (lf 7986864231) (lf 7986864231)) (node (lf 10201096216) (lf 8560262136579375169606) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 13221601413) (lf 1597512) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 864786790799114286) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 129751499767816) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084202545) (lf 114361557975096) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 25840603750411) (lf 9371729694952907980816) (lf 25840603750411) (lf 25840603750411)) (node (lf 132504104607919) (lf 9371909865326282195008) (lf 132504104607919) (lf 132504104607919)) (node (lf 8191327264458147414166) (lf 6493893502061884063756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896665) (lf 7969885242734605287460) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 1071941932861472780) (lf 4362543129) (lf 4362543129)) (node (lf 123710025179345) (lf 135249460641806) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211625) (lf 8781695110963702595632) (lf 3211625) (lf 3211625))) (node (node (lf 125905692565637) (lf 8855355976573503766558) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 1044931880975925296) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 972886381096009798) (lf 1908841) (lf 1908841)) (node (lf 10603749406) (lf 1044949471350030416) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 123156980039726) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 7969741112153366380552) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 118760544075846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 1080943082922901520) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438467608) (lf 107761535320076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443482301) (lf 8560081975002093977638) (lf 16443482301) (lf 16443482301))) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 107762542608452) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 792716007721795606) (lf 1876163) (lf 1876163)) (node (lf 734170311808974864) (lf 8560226100085774745656) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 1035927981061849222) (lf 7895990184446622285868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1071971070926241872) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 6125057705276382412822) (lf 62129722466349) (lf 62129722466349)) (lf 94562832375852))) (node (node (node (lf 84122371432583) (lf 6346364587667236257808) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384938639) (lf 1144014369366540342) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430928) (lf 7969822176946659196936) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662515) (lf 129757942218856) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316510998665) (lf 7526983234382605828120) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258007) (lf 8855446079352376918102) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 7674593209172499939340) (lf 1827019) (lf 1827019)) (node (lf 1148553160883421374) (lf 8707836071577133973542) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094446217) (lf 8264916051025648255006) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 13288824902) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 15570468968) (lf 7852564517) (lf 7852564517)) (node (lf 963877532305375248) (lf 8560262135479863541828) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 7046897701) (lf 8265006130714777223212) (lf 7046897701) (lf 7046897701)) (node (lf 48933166964745) (lf 6051171642093026263048) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497500845) (lf 96768029491236) (lf 130307497500845) (lf 130307497500845)) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1106053) (lf 12215148598) (lf 1106053) (lf 1106053)) (node (lf 7046897673) (lf 963864884029227052) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 9933225992) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 118758262374436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83572078723204) (lf 83572547584016) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959783715618958) (lf 9371864823832450269238) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309182611) (lf 7969876220142187741192) (lf 16309182611) (lf 16309182611)) (node (lf 958579) (lf 135255768875116) (lf 958579) (lf 958579))) (node (node (lf 936828446616682632) (lf 9371657641756916432920) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 698136016694919176) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920077649821850) (lf 8560081960708442816524) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 1729453183866896480) (lf 7231952435987167510576) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 972878684850667668) (lf 95668115193886) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 15973179502) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 1212544) (lf 15638241445) (lf 15638241445)) (node (lf 1144021517400522768) (lf 972885280242204740) (lf 1144021517400522768) (lf 1144021517400522768)))) (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 8855446056262632734764) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788341934) (lf 107763951239216) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95117487743109) (lf 94567664025616) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 112163071557696) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 936823497874341896) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 792723702961012772) (lf 17114783927) (lf 17114783927))) (node (node (lf 10201768068) (lf 8264925054926368129048) (lf 10201768068) (lf 10201768068)) (node (lf 9076653868811560468630) (lf 85221279006728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 9076473702282449567758) (lf 17114587295) (lf 17114587295)) (node (lf 3162439) (lf 8781541988576371720240) (lf 3162439) (lf 3162439))) (node (node (lf 303139) (lf 7896071241543333707806) (lf 303139) (lf 303139)) (node (lf 576496490592534576) (lf 828753601303609382) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 16040927463) (lf 882806691967041592) (lf 16040927463) (lf 16040927463)) (node (lf 774708756708950046) (lf 8781695123058330501190) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 1006706695) (lf 13691543628) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 9371810776238875213870) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 6493992579054663139336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084186193) (lf 135252279214136) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87420906365063) (lf 8264961079325340647440) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607889) (lf 963882476215304264) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 792714907673296908) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 8707836070477622345764) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615582834823) (lf 918817891968155672) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897432) (lf 747682759824424974) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709958095056) (lf 6494001589552452780046) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342703) (lf 1071953476928258096) (lf 3342703) (lf 3342703))) (node (node (lf 1026915284114751620) (lf 139648580960286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 891813891691561016) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 1062968269248233560) (lf 131957033582820) (lf 131957033582820)) (node (lf 1008913529518686238) (lf 8781695132953935151192) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 4058562945784431820814) (lf 9371954891426951331886) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 62128917192721) (lf 6789194527430081380360) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 13288603718) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361898505) (lf 9371864802941729341456) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852154917) (lf 8855401037858544992332) (lf 7852154917) (lf 7852154917)) (node (lf 123159866687640) (lf 129751768203276) (lf 123159866687640) (lf 123159866687640)) (node (lf 134156258083004) (lf 7969822193439333613606) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48929945346057) (lf 9371909843336049639448) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 10403102742) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1062931985364516886) (lf 1892515) (lf 1892515)) (node (lf 878296495001272336) (lf 7969885260326791331908) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 7046750245) (lf 819749695013699628) (lf 7046750245) (lf 7046750245)) (node (lf 126457193447558) (lf 666609719791681544) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429734148748914294828) (lf 7305658333195195957270) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 112161729380396) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 828743704423890952) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584177088541540398) (lf 135250937036836) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 139650191573046) (lf 35737416622125) (lf 35737416622125)) (node (lf 5906251844) (lf 882780302345797640) (lf 5906251844) (lf 5906251844)) (node (lf 2023543) (lf 135256305746036) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248239752) (lf 7527046284777389129752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669479) (lf 738675560167014408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 828739305840508940) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 828759097049808944) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 9371729702649489375262) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 1048699) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1071946881200668708) (lf 16443547845) (lf 16443547845)) (node (lf 783715955561054232) (lf 8781713136357328388164) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 4630814725) (lf 1080969474624847936) (lf 4630814725) (lf 4630814725)) (node (lf 486415151055323148) (lf 819750794525327406) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 486432745389113356) (lf 96766150443016) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 70926084202605) (lf 127555160834096) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 918813498284261508) (lf 6715398548333900709904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583834161) (lf 9371864829330008408128) (lf 7583834161) (lf 7583834161)) (node (lf 135804250415255) (lf 9076770936559321677832) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421687) (lf 9002839860469435924516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836387863) (lf 7527091320773662916632) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 9396248588) (lf 3825655833) (lf 3825655833)) (node (lf 70925010329681) (lf 101164599672846) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178833) (lf 8707800048277673082928) (lf 3178833) (lf 3178833))) (node (node (lf 1400995) (lf 10603790366) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 1044926383417786406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 936856484565352516) (lf 16577847527) (lf 16577847527)) (node (lf 819744752982736926) (lf 1062958372301406278) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 1543626759) (lf 1144026468625399884) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 1144009971320029230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 8707601867903835865096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084153393) (lf 118760409858116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 96217938911367) (lf 105562780467216) (lf 96217938911367) (lf 96217938911367)) (node (lf 8855301943827497320592) (lf 15033172040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 1044916486806503436) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306680024) (lf 8707908128071660404772) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 118208171532435) (lf 1080947480969412632) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 1044920335231418382) (lf 417835) (lf 417835)) (node (lf 876645) (lf 7969885230639977381902) (lf 876645) (lf 876645)) (node (lf 3277175) (lf 8560172056890246201400) (lf 3277175) (lf 3277175))) (node (node (lf 100617059360903) (lf 8855446048566051340318) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167980613) (lf 1044942876092203076) (lf 5167980613) (lf 5167980613)) (node (lf 15906726091) (lf 107762206408726) (lf 15906726091) (lf 15906726091)) (node (lf 1144001175226966046) (lf 1062968267906056280) (lf 1144001175226966046) (lf 1144001175226966046)))) (node (node (node (lf 1122313) (lf 1144031966183538774) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 105565330604086) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085556881) (lf 7969786148149640167432) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 135253889826896) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44533509398541) (lf 139647641436176) (lf 44533509398541) (lf 44533509398541)) (node (lf 7785087026) (lf 9372026965513663807564) (lf 7785087026) (lf 7785087026)) (node (lf 1007699) (lf 6493992581253686394892) (lf 1007699) (lf 1007699)) (node (lf 4722938507100450177086) (lf 8781532975879558823974) (lf 4722938507100450177086) (lf 4722938507100450177086))) (node (node (lf 48382269923350) (lf 6420241643651337650206) (lf 48382269923350) (lf 48382269923350)) (node (lf 1548461) (lf 891797948437413910) (lf 1548461) (lf 1548461)) (node (lf 1990851) (lf 11141283878) (lf 1990851) (lf 1990851)) (node (lf 878307490117713936) (lf 9076689904751377694788) (lf 878307490117713936) (lf 878307490117713936))) (node (node (lf 3825524745) (lf 8264961094718503436332) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964805) (lf 6789032397843495747592) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957)) (lf 1080971124496269356)))) (node (node (node (node (lf 1597575) (lf 1144014371850010678) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 9371864818334892130348) (lf 15772000427) (lf 15772000427)) (node (lf 3246987285079943315464) (lf 972858892500008968) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 132507192058031) (lf 107763280150566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 86871082516496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 8855446061760190873654) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 8707754990291166740488) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386258998) (lf 6789149506826970382372) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12013723795) (lf 8855211858086892765208) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 8707800028486463782924) (lf 8523604055) (lf 8523604055)) (node (lf 3326223) (lf 8560172052492199690288) (lf 3326223) (lf 3326223))) (node (node (lf 34086941016078) (lf 100066161770526) (lf 34086941016078) (lf 34086941016078)) (node (lf 17114325167) (lf 882795697320525860) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 882802293920530480) (lf 7449944167) (lf 7449944167)) (node (lf 107212584845336) (lf 8560226107782356140102) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 13221568645) (lf 112155286896707) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 8264961095818015064110) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 114358336749576) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 11812208688) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401540) (lf 95667175669776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 139650862661696) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804653068487) (lf 9076842994153359736840) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 8707745998485074772004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 8855256894083166552088) (lf 47832447049751) (lf 47832447049751)) (node (lf 532537) (lf 891797947766325260) (lf 532537) (lf 532537)) (node (lf 70375254507608) (lf 127552879132686) (lf 70375254507608) (lf 70375254507608)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163))) (node (node (lf 303109) (lf 112160789856286) (lf 303109) (lf 303109)) (node (lf 106115624272048) (lf 882802294390292528) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781927) (lf 1107993270405742660) (lf 16577781927) (lf 16577781927)) (node (lf 878307491057238046) (lf 8707908152260916215888) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 8855355985369596788782) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 6789149491433807593480) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 135253084520516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206245908618) (lf 918813493921644560) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 450611) (lf 1080981565829988424) (lf 450611) (lf 450611)) (node (lf 6510288921) (lf 91268860657676) (lf 6510288921) (lf 6510288921)) (node (lf 134155989614776) (lf 7231916401692590342182) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6715326495144419672198) (lf 8855355973274968883224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1212539) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 10067542038) (lf 1892581) (lf 1892581)) (node (lf 3178881) (lf 7969885253729721565240) (lf 3178881) (lf 3178881))) (node (node (lf 819750800901554310) (lf 783720897994670124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112163408068740) (lf 1044943975603830854) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772246187) (lf 127553416003606) (lf 15772246187) (lf 15772246187)) (node (lf 864785690750451747) (lf 1071984263253835880) (lf 864785690750451747) (lf 864785690750451747)))) (node (node (node (lf 4899086345) (lf 1144046257687216240) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971431) (lf 9371810780636921724982) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734800) (lf 7231952413996934955016) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986913395) (lf 130856380121176) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316511015049) (lf 6420178589958019465240) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638441930791) (lf 131956428636256) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810635) (lf 8707601870102859120652) (lf 1810635) (lf 1810635)) (node (lf 140204243271870) (lf 8560226090190170095654) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094462601) (lf 7527046288075924013086) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 11812429872) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 13288767558) (lf 7047258181) (lf 7047258181)) (node (lf 10939924496) (lf 8707800059272789360708) (lf 10939924496) (lf 10939924496))) (node (node (lf 3288637449) (lf 7527136367765052981292) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874311) (lf 7969624018563054534664) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057627309) (lf 8560181045397803286550) (lf 132507057627309) (lf 132507057627309)) (lf 95668450951214)))) (node (node (node (node (lf 1335443) (lf 918839888039215168) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 6124994647185017716744) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788374758) (lf 130853024677926) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 42334217707533) (lf 6420241635954756255760) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 963875879145504832) (lf 62125695688721) (lf 62125695688721)) (node (lf 4353854988144777773078) (lf 7969930263337716285448) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 16577880279) (lf 747687706687225892) (lf 16577880279) (lf 16577880279))) (node (node (lf 83572884127876) (lf 783709902878392344) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 1044920334828765192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 8707836057283482812428) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 9371765731446508404766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738289111088) (lf 1071946881670430756) (lf 35738289111088) (lf 35738289111088)) (node (lf 7449927751) (lf 1062946279015678000) (lf 7449927751) (lf 7449927751)) (node (lf 13087473688) (lf 8707836089169320017990) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 11074183301) (lf 117658683621448) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 105564793733166) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 130851011411976) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 118759604551736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 25840603750407) (lf 7084369458605781860368) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849681) (lf 8855446067257749012544) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571222) (lf 7674485122781442850828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896633) (lf 8560181053094384680996) (lf 16577896633) (lf 16577896633))) (node (node (lf 118207768879251) (lf 7896071238244798824472) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 85221547442188) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709890961617) (lf 9530507278) (lf 123709890961617) (lf 123709890961617)) (node (lf 3228009) (lf 9076843016143592292400) (lf 3228009) (lf 3228009))) (node (node (lf 94569074278532) (lf 9371864810638310735902) (lf 94569074278532) (lf 94569074278532)) (node (lf 581699) (lf 1071953478740197424) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 1044943975134068806) (lf 7584161865) (lf 7584161865)) (node (lf 13087522846) (lf 8781713142954398154832) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 8560036922513145774088) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 127556637229126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9346855575561) (lf 1143993478645612560) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 123158993305676) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 108861046964236) (lf 15101272279) (lf 15101272279)) (node (lf 16376496348) (lf 8781442903887011250214) (lf 16376496348) (lf 16376496348))) (node (node (lf 7896026205551489900678) (lf 131951596797976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 108862054236230) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 828744804740825110) (lf 1876131) (lf 1876131)) (node (lf 878285499884830736) (lf 9076770962947600744504) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 8486322024707295297670) (lf 8264925065921484406828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1044953871208480856) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162339885) (lf 7305649325995941199894) (lf 59930162339885) (lf 59930162339885)) (lf 107213927022636))) (node (node (node (lf 84122371432581) (lf 6420151563962208682000) (lf 84122371432581) (lf 84122371432581)) (node (lf 7010555477762724118670) (lf 112162400469046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898653840) (lf 8560117987306438590472) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577880275) (lf 130857453863016) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 86871619387416) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 9371954913417183887446) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 8560036924712169029644) (lf 1826971) (lf 1826971)) (node (lf 70927023743073) (lf 972868787567788070) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 119307280490633) (lf 8855211861385427648542) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341879) (lf 13959913552) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 15838904428) (lf 6778560549) (lf 6778560549)) (node (lf 1008895936393117712) (lf 8707836088069808390212) (lf 1008895936393117712) (lf 1008895936393117712))) (node (node (lf 7046733833) (lf 8855301941074556616748) (lf 7046733833) (lf 7046733833)) (node (lf 57729259986953) (lf 6124958618387998687240) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 101166076067876) (lf 15906480301) (lf 15906480301)) (lf 1080959579020197934))))) (node (node (node (node (node (lf 1138821) (lf 12214362166) (lf 1138821) (lf 1138821)) (node (lf 468405150793629704) (lf 1008900880974020652) (lf 468405150793629704) (lf 468405150793629704)) (node (lf 48933166948361) (lf 738671711876317192) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 127554355527716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83572548509830) (lf 7895891089861657165840) (lf 83572548509830) (lf 83572548509830)) (node (lf 8781505959233624260750) (lf 117659958689846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 8560172030501967134728) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 958565) (lf 15838740588) (lf 958565) (lf 958565))) (node (node (lf 7674638247921714299016) (lf 6420241640352802766872) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107957911) (lf 85222084378632) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 792710508821479436) (lf 15101305037) (lf 15101305037)) (node (lf 1729453183866896448) (lf 7305739412282139934768) (lf 1729453183866896448) (lf 1729453183866896448))) (node (node (lf 7969822186296669536392) (lf 7895990176750040891422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 16375832692) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 792723704303190052) (lf 16443613413) (lf 16443613413)) (node (lf 711652308504789016) (lf 8707908145663846449220) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 4630585349) (lf 963875884313002048) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8559964864919107715080) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 108863462883376) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112709673787525) (lf 8264916043329066860560) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446957) (lf 7896125303430559924288) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 8560262102494514708488) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7231952429390097743908) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 8855220865286147522584) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 698136016963354636) (lf 1515577) (lf 1515577)) (node (lf 1144037465621446814) (lf 90169483231246) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211591) (lf 891809491833110576) (lf 3211591) (lf 3211591))) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 70373106712624) (lf 882796796832153638) (lf 70373106712624) (lf 70373106712624)) (node (lf 16577798375) (lf 936849887495585848) (lf 16577798375) (lf 16577798375)) (node (lf 774706001822973982) (lf 9076843028238220197958) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 1543577607) (lf 13690830915) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 918829986596061230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 6789140484234552836104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084186161) (lf 12349079608) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 96216999387271) (lf 9371765723749927010320) (lf 96216999387271) (lf 96216999387271)) (node (lf 864788446912544912) (lf 1008918473160097864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288983) (lf 828743704692326412) (lf 6510288983) (lf 6510288983)) (node (lf 16443580601) (lf 8781623046772594769956) (lf 16443580601) (lf 16443580601))) (node (node (lf 118207768879239) (lf 10201137176) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 792718756098211854) (lf 516147) (lf 516147)) (node (lf 123709958062288) (lf 8560036925811680657422) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211639) (lf 7305793459875714990136) (lf 3211639) (lf 3211639))) (node (node (lf 1368103) (lf 8265105202209998159902) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1044936279022436408) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 90170020102166) (lf 1925227) (lf 1925227)) (node (lf 1080953531370700830) (lf 9076843038133824847960) (lf 1080953531370700830) (lf 1080953531370700830)))) (node (node (node (lf 11208417415) (lf 1008923975214694486) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 9372026949020989390894) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226405969936) (lf 7231916385199915925512) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789224625) (lf 118761215164496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398543) (lf 117657408552976) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852204069) (lf 9371909871923351961676) (lf 7852204069) (lf 7852204069)) (node (lf 778323) (lf 130851279847436) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 8560118003799113007142) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846103) (lf 8855446045267516456984) (lf 48932092846103) (lf 48932092846103)) (node (lf 855787295240175770) (lf 738675561106538518) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990891) (lf 1071939184619274262) (lf 1990891) (lf 1990891)) (node (lf 783715955024183312) (lf 8560181070686570725444) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 3825606695) (lf 7527091331768779194412) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575395639430) (lf 76974940848136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 8560036930209727168534) (lf 16175177963) (lf 16175177963)) (lf 963877534184423468)))) (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 7181033515) (lf 7896125292435443646508) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 882786899952435208) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735787) (lf 11006902308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 6715326490739862650896) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 8265105215404137693238) (lf 26941189365777) (lf 26941189365777)) (node (lf 7785349202) (lf 7674737322161552801800) (lf 7785349202) (lf 7785349202)) (node (lf 69826975162423) (lf 16375611508) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 747682759421771784) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338135) (lf 7969876222341210996748) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 7084369466302363254814) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 747687708499165220) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 1107975678219698212) (lf 16443547813) (lf 16443547813)) (node (lf 878301993096364056) (lf 1062957272789778500) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 9463472261) (lf 1080971125838446656) (lf 9463472261) (lf 9463472261)) (node (lf 486413501586505740) (lf 7527091332868290822190) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 486432745389064204) (lf 101164197019656) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 62129856946257) (lf 129754184122416) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 7084333429808762830864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 117660629778496) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 972852294893371400) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 7305793448880598712356) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (node (lf 70925010280529) (lf 107761669537806) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211601) (lf 8781587024572645507120) (lf 3211601) (lf 3211601))) (node (node (lf 1466531) (lf 963857187447832606) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 1071947981182058534) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911047) (lf 972885281584382020) (lf 16040911047) (lf 16040911047)) (node (lf 819741998096760862) (lf 1071965571556163654) (lf 819741998096760862) (lf 819741998096760862)))) (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 112161863598126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9076536749378697986056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 127556503011396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6420178585566483398790) (lf 8265006115321614434320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080969475564880016) (lf 16107044936) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348761) (lf 81373256744972) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306679992) (lf 8781695104366632828964) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100615985488007) (lf 1143997876692123672) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007659) (lf 1071941932995690510) (lf 1007659) (lf 1007659)) (node (lf 876647) (lf 9076689875064563744782) (lf 876647) (lf 876647)) (node (lf 3342711) (lf 8781532985775163473976) (lf 3342711) (lf 3342711))) (node (node (lf 127005875364007) (lf 9371954882630858309662) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181701) (lf 1071964473856475204) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726059) (lf 108861718052886) (lf 15906726059) (lf 15906726059)) (node (lf 1144021518340046878) (lf 1071975467160813656) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 1677795333) (lf 1080987066810892384) (lf 1677795333) (lf 1677795333)) (node (lf 97318524477583) (lf 7896071254737473241142) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 8560081958509419560968) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 13959692368) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44533509398537) (lf 9371954874934276915216) (lf 44533509398537) (lf 44533509398537)) (node (lf 7785037860) (lf 123159664394326) (lf 7785037860) (lf 7785037860)) (node (lf 67076518199370) (lf 6789140486433576091660) (lf 67076518199370) (lf 67076518199370)) (node (lf 4722938507099913306174) (lf 882796795020214310) (lf 4722938507099913306174) (lf 4722938507099913306174))) (node (node (lf 48382269923336) (lf 6715389548831227346974) (lf 48382269923336) (lf 48382269923336)) (node (lf 1564735) (lf 1044920335768289302) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 11812372528) (lf 1990819) (lf 1990819)) (node (lf 89619861930000) (lf 891820486949388356) (lf 89619861930000) (lf 89619861930000))) (node (node (lf 7046897703) (lf 8855256905078282829868) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 7231754255613330292744) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 7674728322658879438870) (lf 132507057823917) (lf 132507057823917)) (lf 1144008874291871788)))) (node (node (node (node (lf 1204363) (lf 1144021519950659638) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1044916486538067976) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 114360350015526) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 8264852992934283558928) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9371954895824997842998) (lf 7583703087) (lf 7583703087)) (node (lf 65426915254295) (lf 8781541966586139164680) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 7969741127546529169444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161207443) (lf 9371720692151699734552) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 891797947497889800) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054815) (lf 8781587004781436207116) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8707746005082144538672) (lf 3326231) (lf 3326231))) (node (node (lf 51681207509014) (lf 7896026205547059920926) (lf 51681207509014) (lf 51681207509014)) (node (lf 17114325151) (lf 891802896575283236) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 936845489449074736) (lf 7047274567) (lf 7047274567)) (node (lf 918841536568459288) (lf 8707800060372300988486) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 10000375941) (lf 112163272884296) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 8855256906177794457646) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 118756383326216) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 107764488110136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 8264925050528321617936) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 8265105220901695832128) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 1044909888931430408) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 8781532974780047196196) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84023517546404981246148614) (lf 9371765728147973521432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 936833944040112140) (lf 4362543129) (lf 4362543129)) (node (lf 70375254507600) (lf 129751902421006) (lf 70375254507600) (lf 70375254507600)) (node (lf 3195235) (lf 972874285125926960) (lf 3195235) (lf 3195235))) (node (node (lf 827429) (lf 7896125284738862252062) (lf 827429) (lf 827429)) (node (lf 106115490054320) (lf 891809493645049904) (lf 106115490054320) (lf 106115490054320)) (node (lf 15503777959) (lf 107762072682564) (lf 15503777959) (lf 15503777959)) (node (lf 86866250981406) (lf 8781695128555888640080) (lf 86866250981406) (lf 86866250981406)))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 9371864819434403758126) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 7231871349203642138632) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 13154385988) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 783713206245908614) (lf 9664266256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417811) (lf 1144031961552699464) (lf 417811) (lf 417811)) (node (lf 5973286937) (lf 96766418878476) (lf 5973286937) (lf 5973286937)) (node (lf 1040507) (lf 7674638259462424887334) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 9371864807339775852568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 90170356564004) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 738672812193251350) (lf 1925349) (lf 1925349)) (node (lf 3211649) (lf 891813889879621688) (lf 3211649) (lf 3211649))) (node (node (lf 1035927981531652258) (lf 7527055302971760164908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 972891879123910736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071986469458493610) (lf 135249997512726) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 864785697394393132) (lf 1071986462277091436) (lf 864785697394393132) (lf 864785697394393132)))) (node (node (node (lf 4899151881) (lf 1144046259834699888) (lf 4899151881) (lf 4899151881)) (node (lf 131403384971407) (lf 12214403126) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757008) (lf 7305739390291907379208) (lf 131955422757008) (lf 131955422757008)) (node (lf 16577896691) (lf 135254426697816) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 6715326495137909162008) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 6494001588452941152268) (lf 1810587) (lf 1810587)) (node (lf 140204243140798) (lf 8707800042780114944038) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119307280507017) (lf 94568603549726) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523358271) (lf 12349300792) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 13959856208) (lf 7315693637) (lf 7315693637)) (node (lf 9664225296) (lf 9076734940747651481668) (lf 9664225296) (lf 9664225296))) (node (node (lf 7046832165) (lf 105564659515436) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453641) (lf 8559919828922833928200) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 8560226081394077073430) (lf 15906676941) (lf 15906676941)) (lf 13087653934)))) (node (node (node (node (lf 1597587) (lf 918841539252813888) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 135251071254566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5167751181) (lf 7084324422609508073488) (lf 5167751181) (lf 5167751181)) (node (lf 4362477613) (lf 1008911876090298432) (lf 4362477613) (lf 4362477613)) (node (lf 119311441748167) (lf 8560226073697495678984) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 6789194542823244169252) (lf 16577880247) (lf 16577880247))) (node (node (lf 10201768082) (lf 7527055291976643887128) (lf 10201768082) (lf 10201768082)) (node (lf 9076653869361651925142) (lf 1071941932593037320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321375) (lf 82472901722126) (lf 15101321375) (lf 15101321375)) (node (lf 3178821) (lf 7969885249331675054128) (lf 3178821) (lf 3178821))) (node (node (lf 999903581552459926) (lf 864777994706092062) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 576496490592534576) (lf 1107975678689460260) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 7986798663) (lf 1071953478270435376) (lf 7986798663) (lf 7986798663)) (node (lf 963877532842246168) (lf 8781623065464292442182) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 13221666949) (lf 117660831105096) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 7896071250339426730030) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 135249057988616) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084186217) (lf 127555697705016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9961448974183116652550) (lf 819734301850910736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 9371954901322555981888) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 675621317361451020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798361) (lf 9076689887159191650340) (lf 16577798361) (lf 16577798361))) (node (node (lf 87421443301511) (lf 8265006119719660945432) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526455) (lf 76974404886540) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714764496) (lf 6125057700878335901710) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195245) (lf 1044931879163985968) (lf 3195245) (lf 3195245))) (node (node (lf 125355869642914) (lf 117658348077086) (lf 125355869642914) (lf 125355869642914)) (node (lf 614467) (lf 1098975076504469552) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 1044949472692207696) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 963857187447791646) (lf 1062963869859545168) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 2287612463763440320526) (lf 139649654702126) (lf 2287612463763440320526) (lf 2287612463763440320526)) (node (lf 62128917192777) (lf 8707610875103090622472) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 129755660517446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26939175854093) (lf 112159850332176) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 131955086458956) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509721) (lf 114358605185036) (lf 123709622509721) (lf 123709622509721)) (node (lf 16376496316) (lf 792724802472640550) (lf 16376496316) (lf 16376496316))) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 118757658886232) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 882788000269369366) (lf 1925351) (lf 1925351)) (node (lf 734173610343907344) (lf 972878683172438072) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 3288653861) (lf 8855220876281263800364) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821732469624815622) (lf 1071984265065775208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144620) (lf 7969732112650693017622) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 918828892922937388))) (node (node (node (lf 684626317392527492) (lf 6715299469142098378768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781505959783715651750) (lf 7896125297933001785398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712787) (lf 828737106817253384) (lf 712787) (lf 712787)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559501) (lf 7895918115857467949080) (lf 114910844559501) (lf 114910844559501)) (node (lf 2287648496959042666518) (lf 9372026971011221946454) (lf 2287648496959042666518) (lf 2287648496959042666518)) (node (lf 1728715) (lf 6789194529629104635916) (lf 1728715) (lf 1728715)) (node (lf 70927023743041) (lf 8707908129171172032550) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 119309428007049) (lf 9371720695450234617886) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 14496784472) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 15973122158) (lf 15906709733) (lf 15906709733)) (node (lf 1080953530431176720) (lf 8781623064364780814404) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 3825606665) (lf 9371810775139363586092) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852101) (lf 6493893499862860808200) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855504637150434525356) (lf 107763145932836) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080971124630487086))))))
set_option maxRecDepth 524288 in
private def p29052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40261c3900887c701a41f15039878640e2826c3c3209941160339044a09716ac8254119831e046210dc1ad0435075e0d581d6883b0f1c20e41c38352070a0dfc1a9037d07060d481c087ab0f0c1ea42e1835e0b82243c3c9090d06f60d481bc833b06340ce41a3831a068a0cdc18d03350f5e1e183d687a70f0c1e9431980ce0c6285cc067217108d60d682348d670e44359502380d6408a255c3c30955440e02880571a7d440621e83d6a1ff0d841ae831c83b300842b181d8a1fb04e401050fb81ea020a87cc0fb00fd43de2a6860884a319dc35b424b84960d5c12850f581ea01fa3a8c0f52169110e02f82798b5e40c213ac5890885076e02e81ab0ea216c413a827903b543ce02e8716a1e305f4018902883b7076c182c30506cd43be01a90aca1db056c00b80d28df7148437d502980ba021218cc1ab063240a2186c1ab061a16d40eb426d8356076c0ec830504d91c5e0d58716895316cc2544747877a1d1a85fd0670a0a045c243501b80d640923a9c1130a0908d62e782348e9f165c1ee41dd80ce06ac18c81dc8e6f06ac39b4747892a0f7a39bc30b20351c5e2da90be896b05ec86a44af896a12ba34bc5a907cb0f1402f83e4826f144429b40018b36172434b87470e9e1d4c38e87370e2e154c0008136a1d719742e2473f8ea61cfa874c58320e5439e1128577084e1782872c17d21a91a662c18698a1c714742a250e187160eca86fc57f0b9619542ff50dd8ace188286dc1ab203543663558320a1af05c404250d5806202121ecc3c307b1434e12e90d187ba433e05f87130e5143362ab862088870f0c01d84428bc317242f050cb8ac6159401050c9802e0024055444388860f5a257c4af0a0909a62ce83dc846b09a411a808f0435431e34d8572a18b012c2cf50c3802e02ca860c5cb0bfd42fe18681daa17b172c31050bb8caa16943104699878642ea34ac6550c41154634c85510d2942ee01f83d8a17316ac82250b78356076a2cfc3bd0b3e124c1ef50b582fe021a859c3970a4a067a393c7210e4d42c62a284c189f61112253c5670c4d128e25384a30a0912fe25f84f9098140ae035902aa15f1634839462587861892856c17707cf016c04243238b66017c1f3432186420d6c19150ab8dee189a389c74b0e2542a6004800502a9429e002815687c30f141f050a580ca0f92851c6a30d4a0562850c51b0a81406e035901aa13f050c29184bc895312a41f046938aa61a4c39b87530e8d4276278816987221bda0aecd7102d235e20acc15d0022056284dc6a52081426684c909b1c0e07e471f509b83fa08146fe5099987230bc0fd8c28a12f06a401c81bca12b144c29a509386720cac19a892aa12335e46b881671aa9423e1a986f8838b16440e2508d8b96187a68ac09d1a29422e47c832911ed42261c6831aa10f043c0ab4ff388ca117456e4f2f9e5a3cbc3158f2a8a9306347f9850483bb16d40ee45478a9213c42a35085835a084c0105083870e0eb2840c0130ae541fe2d183dd877a0f7283ec2710c4141ee0d585b10ae541e608b84a3090d1d462d8805d03b11c9639287510e1d41de008801701a141d6108827ca0e70f0c01a83d8a0e315cc33e850487a30eec1e8506f8ea21c92836d06d20de386c0ef8e06a0df07dc0f58df8a0db37ec71681e51c2141ae27b8503088d221e02d808090f3221c43f813510f141a61dd857508020f42833c6790a094196087811ca0c7050c29181a2816b14941cb86f8816302c400380b49fcf0e3c7f346b38a421acc37b506186f604ac0cb505f87161a6c37b419f831a067a82ec38b0a3a1bdc2d6836b0a121b8c2e583b6a0b7147482b505989a614c282bc38b0df1415628586e2876f1b843718677024b161c2b9411f823e002409243b5835200cc2c781c281130edc1a983b4810f02240028086a0a700fc1ea50518ba21072827c69b0dee13e434050098566402237dc3950df541362c183d2a09716142e2504983560762822c1ab2089411e0d585b703b1411618581daa0870d04369504187221bd281fc1ab0b56076281ec2dd06cd07560d581d487c70f141f1503b878606a40208020a073162422083d2a06f084412347418ea21d025a7cb4f0a0912ae2c8804107ad0f8e25583e2a06b16a4818409583220252136c26d04ce0d9a399c7430e6540ce1e283e2a0630f141f2502b878a40aa817c601050540b62e5861ca05716dc1f250298b6a076a813c1ab03b90fa61e283e8a04b0f142db83e8a04706ac2db81dca0431764115501f86d60eca80ec507088d1d663a587588e431d4c390501b8b6e076a80cc50b0899405e39087530e7540560c6819101a1404e158829b11614046108827ea01f06cc6fe500d8ac2159c30e500b8aaa155c30e500986d20eb2803c325200b0d841435003835a06bc1b350018562235a7ffc21104993fb67f688db054a28227fec357050d3fee20d85049ff307947064ff780b2020c00380d09feb01840684fe986e23fa20d0c0cd03413fce08b819e9fe30f1c1e48504893b11fc24e4fef85620e8a7f6c2a7056222827f5c1c91c213fa616a83029fcf06340a0819e8c4b16341ec46238c46157c31240d7817234aa06ac0d5001e035a7f2c18d03413f8e02c80d09fc30d5418e4fdf86e60a341d14fdd813203c27edc51306ea065a7ecc41908890e9619883710749) (ReplayFast.packedGroup 6 0x142437051cf8a3a150a8e6c5092359472e2d881d6a393018c14151c78b5a0eda2a0c51d0a8147160f18edaa38711c42a351c1871614741d886bd0ded46fe1a183b0a32f0da41599196a37b072418051bb858246c28dcc5470e3b11c438e51b78a12466a8dac51b09be150a8d9d11b089546c61a18088a35f11dc2a351ad8be61b8a8d5c03d038546a6084810d048e01648c551a781520932890c5ad224146961c2833f0759468e0e48260a33b0e1419f83b0a3330dac8cc5191872646422d9c5b307c11c768bc8a8b0e3a0da415f90e115f21c7428482bf08da02241b48acf0dc21b8c2fc83d315be0f348cd83430d7a1b24578919d0d223e0a8d0c35d0491467e274842ca33b2b3c26b895c8e3b45e4545846d0a120dac37086e30b0e17fc2b4856b0e3a2be41b5846d22f2142437086e30b0e17fc2b385690ad61c7456f855f07a6466c35b919d15e21a4456783cd09923e0a217c09f085d46761b585090dc21b8c2c386c90d8a022408081bf2131466e28d84dd0a85466615c9197870e0eca8cac6910dd9464e16a8350885f0f342175191819244128c7c0c90505459e8059166a31b16ac0eb518b806602128c4c5b307c9461e20e8504a30b0c2c0cf5183807a06f28c0c33f011145fe093868d063d45f604f897ca2f716140df5179870a0cfc1b583b0a2ef01a4819433d870a0cf41d8517581720662843c171210d45ce2c29171806607028b7c51d0ded45b603282788e67018c39950dd8ac243728b5c65b0b8945a62c781bea2cf16942e251658b0617128b1c03d226545862918fe4a2bf00140e1515d86ce456e33d82e0a2b300dc091514f8b22453a8abc03d2285455601d83d4a2a7174c10d51518a0a044c243514f80820f62252c4a5093e14128a6c5830c193fa601f86248c1b00ec7f4460b80d640d22a7c60b0a9e18328a5c069206915f62be83d0a29316a483f4ebd8afa3af28a3c4190bad1c962d485c484db01ac136426984d209b42aa81c284d308ec0de4045808a09a43928078910f05dc4435145806642b28a1c58f0385450627884bca27f02a4224513d80b605d4042513b806644ca89cc585038144de27c8540a26b016c0414243848606f2899c585038544c633385c4a25f00cc0de512d80be020a875c0350105113e13980d28893112427a844e8e6709ec875472b8e561254399474780aa1d1a895c6890ae544a601584250a97119c397872d0e4241bc2a550cf80a209a412c90cea24f16d48244ebf843215ca39ec46515e11c2e2ca872d0e161d0439e86090a9a16fa6eecebf1bb9449639484252245405e80b85be8e471c8c3945069884641a2891c72308cd167e283853e89b7167c24984daa243403435b51138a121b72183c30702b5378e38f906f00ad371e1cb8acb8a4a3f92394c02b22251a666f187290d32371c5658946932326444d7812b14f12646097812d13212b2e565812f025a29dc89089aca23b0d4c1924003800602fa883c0350e27160c1eb4699a20e446470187130d3235aa764c44b1d6713ec2a24de3a23a3aca6efc38903351cce24c8ec88e57377c2498de289b71cac39984daa2430e3c0cd511f80ba020a87cd0f91d563a540f58e9e8e2738041f58dfe80071c4c00143df8056165c889872707bd446e27d8540a22b017487a4eb3a232380c88a8eb322353afe24a84971d7d1c8e38587229d67439c02f905d1d663ac42008ec2a22b445488ec17d1ad5445688c911522371ca45658e011c0a12546e3511980be40ca88bc05f20b9445601a9107221f160c1ec51098a4a068a883ce03220e017c88451079c0640cc884441b8836025285fcb970a09401e1c690069d7b10941e8454b87a2152c1ee4729a17e016c394800902b6055c1c78ebd005e00d488750bf9d7a1ca401790bf1c053af602d8ebd20ba1ca401a80091c06439c0bb815702b60e3c7f2851f09c93af6883805b0e5200240ad8157071e380c01a802f1d7a443e7018fe509e213ec2238ac31bfe109466951079c061ca401a802f1d7a42fe03e88d71a4e03846694ebd80b640cc757d10f1d7a10047574eb388160ffc759472980b61ca404281751bf93f862d783e88e5342b439447399fc20eba394ce03217e016c8198e051a4e441c70080511596124c70685a701060c6406d8df900ae079c3948dfb0e2603ec669808b017e094c12e8e0b0e72197486650bf80b640cc85690bf1c0a38047038acb092607bc70683191bf1444e2129068a2231b5433b86d2a21f0fd41f58eb2a21b16241eb510b871a0c72884ce0707ea3802883ce0507e63802882c51f1fc944062d2902ca1f714742838544a17f42fc75d83f51d8543e687c8ea303ce3a6287cc1ef04023a4a87ac27121d716c482450e7a1ce3aec1f58eb0a1cf0ffc1f98eaea17f102c1f98ebca0bb16a41f4505b9fe242fa7f4c3c322011d3603190fa8e9700bc87c474380b243d239cc5a521d51cd631890e68e3b417482d41cb86523fa20d3c1a703950f7e1de83de83430e4c0d046f18dae1bc2376c6d70dd91bbe36b86ee8e2b1c7438a470d8e6a1c32398c7430e991c2e3a587308aa71ce42a940038e16000a386c70d000543162d783e084d301441344323878a0c8a852c3fb218941fe1e290a4838b06a40e25079879241e202bc05720fd423e28e908ea0c706348315051878e4142829c3c320a5)) (q (ReplayFast.packedGroup 6 0xd641b281b1048e2d3c28184f70786111c5ba835f24b2164c13f472f84422e52396c35906ca06c41238b4f0a0613dc1e1844716ea0d7c13e87f7168a164e86f92508a97014489441b196fa06440c7903b0a0613dc22381a9004600cc01081b1165606440c781a90066008481d8b79084a0fac41b41b1878a2dea024c03324ad008e5ba836506be06440c68b5f00462c6493a804917b606c413f8bab01b2095c08388b483632dd45af9279252e4a642d5804906ca0d7c8249273050501265af802316322d3c5ba9279252e4a6432a81e903ea2eac8258e028047012494b802316ea2d7c93c929903ea2cbc8b18b28804701240118b7524f22d7c94b9299084a06c40fa8b9522c62d6a0d8c04916ea008c94b8365031e0d640c8903b048e06440c7903b0a0613f427b8501036207d485f41b187ee027c50140498046107c5ba927916be4a5c94c8b4f06ca063c1ac84fd06be06440c68b0301da109458a903b048e2c3486f8221163e22940838b250df2036450e827f0dd22c8c0f987171625008e5a78b7524f22d7c94b92990a06063c27b819100462c0c0248b0d2076111c58a81b10caa2b7c3288b2483632c5c1f5802b01da06440c68b1f0c7a167486783dd160a1cbc39680d90e421d0412990f707a101265ba802316064a5c58b927916be4a641b2835909fa14040d88221048e07cc9298b1321721c5c58484c31646126450b402396ea49e45af92972532008c92e8bd080472dd45af927524f24a5c94c818f0322012459a804b03d207d45988b2f2076412c0118b330c52152a024cb7503ea01245ba8b5f24f24a5c94c850306ca063c1ac84fd09ee14040c88593048e42fc9299287035642e438b8b6709862e7c24c87e7141e0084927906a8b27140c5af84f70322063c81d84471585119e5e78b490e662e9a1eec63d08cd01265ba8b5f24f24a5c94c83dd009601240238ba916da42e40ff8bc487bb2dd41108b5f24f24a5c94c83dd172e458c5ae43dd96ea0a8c0ff81e904422d7c93a9279252e4a645a7818f0322119c396906f07ba164c2ce8b63078640ec5c78b9d25262e4a5b1cb750442087493c8b5f252e4a645a7850309ee111c86f8b9d22c62d8a94ccb39163a2f645ea929907ee140c0c784f7032207d45cd81a92076111c41b8021007a2d8294cc18f032210945e6903b03ea2e6a94bd279206a2e0294ac6890d014a4e0d592918afe0d8c28085cb0ae61b1c3608680a51f1a243705285844228025afd27917022d3c1b283590afe1984942824716be1714865803d160d2e1e13f92588047008c0138b3296bf06440c7835906ca4a14123903b16ea2de40ff8b770d8e1b2c8b18b5f170d4a365bc83f116f54a26944928b113e0a44468528b851a0a6c4545289913a4a2445c528586b213dc94286e0a5130a9c4574b5f89122d7a942d28516ea45ec363928783ea07fc5c9528596ea45ec1ac84f7161a07cc58992838d8e1b82940d1eb0c3949fe93c8b808b1f00f42c7527d8116434293bc58924ed49ee04f889ca4f32dd41018b0aa4e31624938527788760f4a93ac0ef01d22cda939c10d2029433e04580df219d49c621d9230a4df172c83d526d83ca2e4239bc30b02be1cdc25c526b831e0472934c1fd03862e42933c58924cb10ec1eb4bb997720f0c5da86c709122efa865c18f0322432a931c36506be06440c685a50b5609fc06c52618b56171292fc6610b8949761ac84f70d8a1b8292dc8a1013628025ebcb7b07de2e025e8cbd717a210345e94bd787ee0fec5eb524f807e2d5a5d7c191031a493a5a7c35909ee1b8a5a2cb4504b209545d74b458a0613f427b8501168a095c5a752598322063406c5257831e06440e081a90ab6008292ac3750741494e92981df03ea2c3a929cb8f03d22c32928d25103ee07ac5c752519736077c5d6524f81ee033a926c6152061492e29186ab02a612f2924c5d10a09491e0d681ab04f949162f685e70ae5490e150924180e203ca91fc38f0a46054c0cf523d8a1e144455d523b871e05040cd52398a46050c0ce52378a46050c0cf5235871e053c0cd444d8be21132919c2a100ea03ca7b9cf73193e0fc47ca52318cae430263bc3eb080631da917c403080232da916cf79191a103c7c54ecd88fe132c2474e9b851a48a2626cc4d1d9a07c474d458f8b1e0702210c4eb08421232915c395050b1a8c29086f685030a141ae8280a453082c11652278be21112912c6172439488e34686f6a44343fc13f521f8a3a48761ca86f8a4371424871521989c6470a90bc5090dc5485628d8542a42716d40eb43ad87160eb2908c3870595483e8e785470a0e11da8e0c36b0a124704370520d8062020a905c36b067948261b586e2a40f06cc174520589e612f2901c06303a94806148820b0bb647fe04f822ca3fb0e0c8fdc5190ddd47e62368546a3ef0e2c1d851f5870e0ae41d651f38b1607028f8c67d090d47be10f82e8812f025c117502f816e40ba8f6c58b037d47ae35286f684bf072412f51e9858a022287dc46b21f5479e1c382bb076547962398e02a3c7138c2a351e18a3615128efc3770dd947762369186a3b70b0487051c78a120db428e83910dc61bdc37c85eb238d47361b691cc8b3f11b42cf40a1814a02821cfc335055a0e7a8ecc6030ddd02860508020a3af13ec22551d58b120f628e9c36d23a3) (ReplayFast.packedGroup 6 0x111c5958b7916fa2cc42128b8506b213dc3708b8b0c722ba429786c916fd041e01183590cc6041c8f38b3c80ab1d0c002802f004600d4281835909ee06440c680550e4a111c5818107058a479c5be80cf0e152c0e281803509ee00bc00280230e4a111c58147258202021a1efc6630afe17fa1eec6630afe1c9202ac0870e8600140178023006a040415f82b505862cec1ee812706be0d8c36386c90d7a01541a243dd86b213dc3704055864a16dc5c083dd16fa2dec5958b7f16f2015424a83de96771d0c0188033000a41245948b3b16b11d0e3a18084967b41245a34b0386b213dc2ff85870dc11d0e043805f00ba2d143a18b49167a03ec5818b4796e22cbe5b981e517012c0e06d8b2f0d962dfc5be8b7b07e62c0a5a2cb49167a0214093836509fa0d7c280805900ba017c13e8b57165e1b042618699168e077c5a28ba916b62ec25a3c4fd024e1404261835f06ca09f45a38bb717462ef45e0825d16b7126452c4b57a4a22eec9368ba296932cf42c58b37169207025a7c5ad0c412d26122836506b246a40434b3d810e03f4080802300ba0d6427b928316912cee5b081e516ad2cde11f91f2966b199c0808476964f02643e84b058b1a0f4a396c0fd005e020a2a5c519033111a600280d8820f06440c6810708d2152c137806301b1152e23481070cc6152c07a872c8a97041c23486630a951cbe0f28e028a97152c396cb0b170207c45b9454b80b24052234c107169e0d941af802300c609fc02c818d08d2043406a44698046018c02c8b0b0cc22cd2083cb4f020e1994330802308d2152c08181b100be1cba2a5c023000a1cb4585854b17011cb60d8805f010e05fc1ee454b8812080c9338bb488d30d941af828316ea2d045958b85170207ac8678b730e662dea083cb7d08d2041c5a7850306ca0d7c27b854b056e0af414381ab00ba1cb4223870b96822cac0708b268a97041c5828469169e041c33186290586152c5a08b2b170a2dcc12e870a96072d045958b7b170a2dcc045859d00a2434a2a5c0db03560174399872d16562d045bd872f0a962de2234c10508d11cce03590468e17276404f85f1149d11a63998107160a094c15b8b4f06be13f437c86630c522d6c5818b3716762ce459e840f119a23b4380870b08d12d6e2f88b2696972e740fe8bde964f229404f88de8e671ccc59380dd01c22c62593cb0301ca2cda582c5f3058d1cce5828b2701d62d2a083cb4f06ca0d7c011873305062d6c02e806700d60c340838b5f116a0a4c4664b5f89fa14042618b6b176e2f0424c88e696b70d945a7835f05061ccc5ad810716bd2d6e1b28b4f06be0a0c399802316b601ec5afcb75168a22d25adc109010d2d3e32a8659004649fc02e8b4996ea2e040f58b72966b2cd45d1820317592cd60f481f117752cce36486e0966313f427b8544965f004c00a85a525212ca62bf85c48feb1a8c25c473380462dd459580df01d22d0402c8b0a88cf18dc42043dd88ce0f741f7840517a5119e5e48bcd07f22f2a1eec46717a906c62c4803524c9008e0d88b75004606a40d592508047008c399803307ba2cc45ba473387ba2dd40c8818f0042156c0fb81c316e11cbe5eb8b7888cf0fb45ee43dd970206c60d8802316ea2d3c1b2835906be15fc33085c50b4a16ac865827f00662ebc1238b4506ca0d7c13f89d906b20d7c151829f0766290a0d8cb4f03620f742d884670e5e2f6459490b68e5f008c5a787e708ce2dd40fb8e0288cf008c0d881ab0e5a2cbc599846707ea10045e4446796662cbc0d883dd0b6241241298b750fea03b4300802303561cb40e3872f1792119c2cb805124f91cbe0c8818f036206ac397802116ea0f7439987f501da140c27b80230e5a111c21281090ee51cbe5ba8b2f0c9e2d3c0d8802303561cb41ee85b1216e2ca43fa80ed224a1cba599cb75165e06c401181ab031e06441e2802100662cc60fb8b708e5f00cc3974b2f969e06c428184f7004606ac396844707ba16c485b8b290fea063c0c88bcd084a2cbc1e2802100622d82597c72d179a2f541f58ac2965316c42e584fd06be2ca23fac1b107ba16c45a785cb09fa0d7c85b87f516722ca632a92808feb2dd40d883dd0e662c9c07380230356063c0c887f50066008408487788feb07dc59743dd96fa008c5a783dd0fcf162c391c03303850f765ba802303621f9c1ee81ab0e5a0d941ac82470a0613dc2238a0d0e5e1094391472f979a07dc5ca43dd843a01243fa81ab0e5a1cbc1ee8401167208845cd43dd83561cb439783dd0e472cbc0fb8b3887bb03b4110842517362e7439183dc8feb2cdc1108e028e5f1cbc59947e786be06c401181ab09ee2dd41ac83b325061f9c412818f0322008401986948fcf2e2c1cd8b768d2b2dc40f98b768b27172c85d41b196ea164c0d892510a0613f427b8501206a1a52396c18f03220f0c01a80208d2b2ea40ef90be8b2706c45ba85931662077c597459386be0d94396827d0a06164c1ac81b1048e2df40118b75169e13dc5948695088e1f9c212928501da2e3c8818b430b46022c12a90d08d2b0d7c1b2827d1652063c0c88035219600842b587f5168a1a549284b2987d61f9c01a91d48fcf2e545a48ba7044209544ec472d83622dd439687e724a12c5e46a809f11411f9e5a7857f24c619542e2472d86ca0d7c5c345938e5a))) (q (q (ReplayFast.packedGroup 6 0xe824b0d23f12c12f667108b6f1881179627e86f68bc72e145c7454d8bca15342f1417d82fa1b525ebc5ad0d6d05f60be909897ab1a9484e86e097a70cbc1ce45f58bea092a349c0b50c1e1a4a5e8c45d15c52f3e7f883b6979b026c0784bcb9da646347854bc986ba093a5e3c5f120a905e60bc819e978b1bb48bf819697870a941d14bc1a3fa40bc2a54bbf872a149405a82731fc91ac630d86190d612ef627891d680c7018c8244bbb842a0d9a5dcc51922e92ede09f90fc976b01640414acb872e02dc5654bb3831644d40c24b9f86fe0662066c0cd173d2ec62928fe6975f08445c84bad8b9609225d5c15b033d2ea62aa90cc974f019c8244ba5865e2a225d1ce8b1d0218ac7434b9786c20d5c1b28b96974303441434b9f819600825cec19f0a92056a438c933151e04b44cc486f90de21c42b946fb8d461bea358c8590ae51ab635886ac972309fc5c88282973739a470181e51c2d2e666948d2703ca34d25cbd0031d7e0d9a5cac299054a27725c9c03922712e1e1b98b869723018c85b4b8f9a4e34d40fe81e517f22dbc6944b8786e228d25c2ca5b017227025c1c19f1fca0184069472f8e5e3bda5bfc525072e2b4c0cf8fe50d4601848764b75802e056a5b9c4791cdd2dbe02e81d496db0ac41528a2496d72b4c5a780b496d3186c2b946ad8d5a15ca5b3c2150bad2d8e09a8517032d2d862b98b5916bf073c18e4b5b8496093c10882ce96b31a7c354857296af08441244b51813a490a308c6110c2a15ca5a5c37f22e92d261f5912884db16dc1364b47870247625a2c38916112c1e2878b0696870a649454b1d86d646fa226c50b0899113e07c844e805300a475e4307822a0c1a376c5190dd915f61be8b1c805b00b42be4b3b86d647da59cc5a922c92cc602d9086965f14248e742438072090a254c3c5095118261c491048b3b18c42ce82590b9218220d0c18d03412c961b59216838b01040e24b23871248da590c4590a6d2c7e2558275048d1bb61c186ec963b14548ca41698a3a05a258dc50708d614fa58cc2a507392c5638085110a692c4e28785349623185c05a4b0f8a2e04b40cb4b0d85523f72584c2bf07652c1e263849c95a714941cb86f6863705041c7831a90db0dac1c491be8e87124c691473788ba03c2387c5fd20a91c2e1ca86170de91a5635090c68d270e5c29280b50dee184c8634441872e442221bc43708821412305c58724dd171e01b90c322b1166e02d810f02e2056a2bdcbfd03be2fea281cd411a8a078c5ff43638bea02b218cc57f24bd05ce00a908080ab13f41af86f8808b15d41e84025970600945a2804500aa080c0fa8b9b0b1601248af802280ab01145dd81fd1722162c0248023000a49a2022c0450092008c002857f0385012601c8054808b012402285ab02e62c4458681f3162642e402481f316262c9458484fd06be13dc28086cb0d8212f458d8b230dee125c59486610caa2c6429f8b1f0a5e1ba457e4173809201142d584fd0a0205cc5c8928721722d9c36586c1097a2e645cf849716522e645d084fd09ee1984701853f081a14bc569417383f207d45d9831902e60d941af830d23921c5a0b9c35f09fa0c6437c8bc3177a42e45b581a50b5606ac2bf83630a022f0430586c70b361ba45db84c3177e1a041de84990cea15ec0b943198b5606ac94886cb177105ce349886d0b8e15ca022d25317462e440f18b10804b2e0c0128045061e2d445b881e316e501161878049160e01240228b09161e2cc458d84fd06be0d8c280831916761b0425e832516460bf424b8a86808b0124022817316760c6601e8b3682e701245988b1b02e62c0c58a86c709122c82023c041166d01160248b06804b2e0c59e8049161601245748743008e00140318b43004a036c06e850316710096598870b00922ba418c8b470e862f74023806b17aa0fec0318b43173600940b28045169601e632c8b48808f2cc4385804915d20c645a38743173600945ee8165008e13f4280871717c212f434a8b1d0e1e01e41fd8736963b41bc8528737a04a2f5234ac04915d21d0c06d8695168603740728b3917b2090421f80b08633063c27e8501031a019c18c87368e8707f45b8470b80922cf43a1870b165d1d0e589874316392d4611f917a96772cec5868b0f03c22c4a281c1910a052d3606c8104960700fc9354ae996062ba458e4b3196622cf62c5823f037d2cc65a28b310d962cf25a1cb4d03fa2d0a5a4c5b104e242f25a3cb6f03fa2d9a5a2c04916152cf61878b3b967607e40f68b8e96772e940f18b9296632dc40fe8b80965f2f1c0fe8b928e1708143854b0396062eb40f18b9a960707c40fe8b8e95d32c3c0f28b0c8e8707ec1028b0c8e172c740fc8b9a861f198c18746958322063413780ce8a07090405540558b1609140e040498092140c3318055061f16ac5944055861e2dca024c30f16e6017402a8b750046012434a430f80aa2ddc0f381e1061d140e02a8b77170207ec100830f96e20f745ba405580aa05ec5a94107868242da02ac055020e0c3c02e805b16d22dac0f581df16de2d9c8b18b50861f041c011802f010901261228048820f0f7402a818f031a2d9402d815702aa0c3c1858b71020e2cba1eec033166d041e27e850107ba1b2c25c40558e860014017802300aa172c2af8033006a1c94083850309ee) (ReplayFast.packedGroup 6 0xdac1d98a1902fa036c16586b106d64b841c581b316e2400c52986f50dee09ac30d861909e20d9c90486e1256619ec0924a5386d64b840d98a530132334a529c17d06d60e2c9708b712006036c92e80b120aa17a494e49b985aa4a02358c17d07160dac1d9833f02fa036c165836b071626e482086f7213a09c427e92090dc20c7480185870cf61ac24dcc6a502f919fe08a867f05c11d2e16a870f86f64a02329c14506824a3c5ac857303a60c820bec17d15ed081e0d982af00e20ce410342ef83e23b7a0bec17d05560ddc936417d95ea05f4558426383ca327a0bec17d23620abc120c11f1add05f65e082b306d21c3c157874b068621b4177865325a205f419581f903da08141318a3482fb1c3c52982ed02fa1a0c85c8cc682fb0bb434186df05d2090411f81e302fa463467c465386d20cf43a542ef855e294c079845d1371098e301838104c2098c1a680e505de47143294a53813626e695d8a53177226e23a5c36905661c3c08f92bf0e9630145ff91c90c0607246bf91cb1ad91d2e06d8b6f0e9635b4660809b150147ce1698d458d060bb23a5cd450e9509961c68264944b06cc5124bc197820ddc8f9926d866a0e72908d21107612f0694d91f301b64b9416889fb24da06cc5e052e5a53628640d9836b1c1e4b868b491ed0dbd081e118863f040d4abe0d98dfaa38b1a0c8e2529ba55e4a6c970927f13f629c4971c1b305aa0ba2970ca19036647cc06d809925c21764118529ba3e6036c8bc82d113f649b494d81b30bee06fc6fd52e186d6415436f80b122d233d432292df88f2380a957d1f3157a28940d98a2501320dac11882290bb20d3495752dd8c06082c8d152db85aa0bb296cc03d048d4b5e6368c6f07f231a296ac45701e5129e2b084a6a5a70cb417652d185aa26648818a34a59f0db438752cd866e0e9a965c0db08f23fcc714524fa49e256a947c36d251d4b261b68366a58f18cc71652c588f234c2961c0190026033a5e7c397031a400c5e786e2a2b7456c960c0170022034a95fc36923390c0e1968302979f17ac5e752bd86f2464a95dca5306fe26e295cc5f324f21b7a95bc2dd06394ad616a82ea890b1214340521786fa485a128c6d304a21b52571c09b15c54ace2b6801f05c14ac619682e88e6f0a7439b52af8dbe4ab634182eea42f145490b52ab866e0e82954c4e10d561b4a953c0d303454a9601780aca5470da41d952a18be21b7294fc37106ee2a5a8a9c0db22a54a762fb8694889b0f0c1e3925d089917de28585f6a537036c0588b6d19ad4a6623c8cdea52f176490445f78bee4a4e34586dca257142c82a86e10bd217dc895529186aa0c7a8b2c38f22c92b2e56580f08e730e143528738a5170ca454b427786ce023e13b808ea3df47bc1a842e386a20d341718228843f087c1a84063a4760504031831a9a0f1f9c1234bc585b60d9a133c26721fd2f0668390971d4909965e283611781098e132834904c54a1e355814921b21ccc83552858b0a092a941c37107412f061c18bc096c70dec5b15281826a0c0a841c2bb210549fe195833514e149f6004801100fd49e612682490072450a93ac019001602b2876d0ed1c7d49ce27d8446a4d7036c935526d813227ea935c4791fe638ea5ffcbff180949a61c382bb203d499e1c38b1c96d318645b45265800a0472931c00f000a02ba92ec01b001a02aa92cc5190706065a92bc02f223d152e1c1854aa4a7019c1434ff39fe62bd2928c37107392db65b689fb05522af2927c12f0256271a921c601016e0a02914c1ad035609fa90bc6910de1082610482fb8c0247f2104c6d706f6152c17d80b706a20824141414f829e052c01046eda3d6019c13e42fb86fa146437682fb032d47ce15082af144947ae141827d0b6242da614cc391856079461451d9800a034a8a9c0b122a6335a8ebc50b0dc147260388924a2a7026404d8a10811f023c8a94bff80e224ca5f5cbeb17fe03740728d00a38b176436f4be1871e2f825e2c51907062f128dfc39123d52e565ca8a4105320a3c4fd51a981320a3c9145195841608a28bfc523034545d604d8cc8805b108c01651658a46054c0d1515f83f63b6a031c063063d44d62c385810cd144a662a8c4303f63172892c6130de944261058350a2070e045dc50fd9dd230bc70981f11c7d43de0c5818109c2057a751c2ab055e2af26a2c02f1a8931166228ea3238a31ba622cc4503e207f474950ed83ca384a869c05900ba09f25e7cad3016a14942d68bcea1a30aac14a8a40a19f31cc76f81e31d49311662281e518a543361eb84ab0076091a863c5630ad21872861c00d003e047285fc389076142ee06e8cd8a173090436f50a58be619aa843c1ff040607a47734c5783ce315a840c0d51a3d41ae27084bea08f0fbc647503b98c631cc0f58cb686c70d8c1234d49833e01847f24cbb9c2234ac12e8e3097ff2ffc65d80eb1a912fae5ff8beb01c231aa031c5b500c540be81781f903da37e2817cc2b03c230a2774cee903de07b461c4ee99c3608146154e9d9dd2318c0fc8e9ca04b07ec6fc5023890e492280ac05b02b53bde8e592130de93afe02e90b69d7b3cd4798862b1e65351600780ac9a831a945694d2389123d42540ca5303922a0224ec4cb09392f863558153063d2f7e28c906097bb484c81181d500ce12fa5edc3710662)) (q (ReplayFast.packedGroup 6 0x14245038abd066a3ab255ecabd14221c0c26983351ebd2af619a83cd08aa11cc7a44a07940e27ec4fa84d3079a3e047a582e71d61281e50385db155206cc22f91e4940f281c1e68aa90366134c7624a0783663ad22e3ca251de215fc2c28a07101e17dc4f98a990366027c2ed8d8b0b8e33d2503c6bf0d721b042c2857f0b06289419a8abd1d4e06cc40786dd0a12281a55ec3350e062af47af4ead83663a9e7568ea709123aa2986d1910c413d862638b12944b3bc42c1857f0b86161436086b90d7e2892691c507239d33be2838542957b348c7b04a25901e17dc36e8509144a2af455589fd15420f340d984d31d6128965128a0915920cd40d9809f1b12171c6774a25866a4c3498784d314494c3e75684891d4d4c367a58ea903660f345094ef18afe1ae49814eef9de20fb4777530b83c23162984cc6707da31a2471d20d11b6114c471520d88c2116c56445e38bc648324b3c96709a6253246ac45f08ca2352983c05d20914c160808088a4cb406c35590da9d8300449324eb99d820fb475c530386d61b7a980c12b06f646f297fc2a707454bf61b58bc68deb0e5437a52fb8b520f8297cc5e9228d495e25c8f04a14b0b04852480f86da203a5a2c0fb24ad12161b48b4485bf0b7c24252f786ca00942ec83590499468e1bc91a2a5eb134c26a8938a5e70df451552f186ee0dcc1b88a38a5df0d4c18f4f0589a6131c41f4ee189c20fa20ecc1ab03b13b5e63581e31dad315e62b8ee103d231d262bc1ff18ad3b566338ed503da3c125f9c5110a26143c4e54be38a22144c44d40e386ea2c3a06fcbeb01c6037c0738bf281df03bc0768be2a3ef01a41f44bf98a2606640738536951f2a3c8fb8bf901d232e2976c91709b2282a77ac1fd03c63bd295dd2b3190a4aec6534ef99df2329c0f58c5aa5d70a3c4ff52e985320a944f052e789a62a8a972c11302394b760ef81f518b14b2e0d492caa10f30b471681f11c213b6e8438edaa5a300ec1ec52b3a5663dec1f88f9aa59706b412452bb87de3242959c3fd08123d92225c03b08954a8e2ec80249df307a41018ef8a53b1354263893ca53722ac45d828d11a54a5e14f839ca10f421c94b81eb0402315294bd08718ba079c63e52818a161112935d26b18b6077c624526b83ea07a474b525d986a39a40fe8e02904f2d8c41340a7814e0082876d0ed1bf93e4e7c98fb107fa3272927c58907a547de07180df17cd47168e291f719be037461a51f781c203945f351d980be47260198082a38b34c465c80eb17f146f62898196a25300cc5da4eab9d5647148de81e503fa44a28e2ceab040a07bc89451bd988e07c474a4eab9d5646f40f081f9225146f677381e318f93aae7558e9903da312a8a9d153237a07940fe8c5aa37b31240f88e96a2a73b0c65381e31df142ee0968dd29db742ec7698edb040a314a85dd0bb18de07bc63250bb83e207b478550b983c237ea67cc28f147d2f0667c8bc084ab096412a8e1c97832f044e982a1115d33e61558cf8a0e33ccc820cd03044e3a827f9c5130a6d3ba61b883009d470de48de4d2d8a260dd40cc4cf985260a7c44e4bff85320a944834b75801e2dd25e0c2950516227a5dcc37706ea273a584c38b06d22c225c7c28b171d19fe0c6867f03452e7e1be82a325b92e3e1058260970b06cc1518d8696ff07148f6909708912dc627b929700492db634186e0968315fc2c386ce90e3493c43842fda5860bf42b9467f824a0d9a189c01702fb0e5c6a0828502b50496189867e809f05f4751804f024a4b3c9654a8f99ae30b406e8d2a9503450c0e1858b0dbd294e360906c9373001c8ec417d809e04940be87c587164a8a398c007000a034234ccff120e116860f08e0285fb05cc00d80ce809f036c17e82cf02fa0e5434c86f709e20494027823b047e1b8a027c0db05fa0b3c0be83950d321bd413886f709e2013c092836d259e1b8436385a08e3706bc00e801302ae0c9234cc0db009e049435e86c106da4b3c36f84791fe608fc5cd82fd009e05f435283450d861a8482290f30e2e19ee0c185e38022001409145a181b611e47f98b9a809f05f406d82fd059e0e5412981250cf61bd413882730c32186c2f1817d0dee13c456982850dce036c179831d064206bc1aa82dd05b6013c96786e324d611e47f9823f0d32078470b404f809e08f42d08ee90b0a15cc358c00d0385168669690bb185d013e8178e451c2634b46fe85a1009e078c0f281a7185e38fc38d911700b61cc471c81570aa2124c0bb8e3c8cf705f417e81250d4a178e93f92cf24d50bf6092817d01b60e2c15982850d6219ec19f83431dee05642f182330f8a1bdc2868b8501aa347c6948d3b05fa26645cf8a348f8b06a419f838b050a0d0c193836901b61a3434d86a10d821f144dc8573038600245c280d505c22d045dd49b986d20e2c77b80db037626e406a8b851a5234d40f88bf8937349f4170811b16a60d9a2f1c6b10cf60cfc0be838b050a0d0c0ac812505663bdc06d85e3170a035468f8b8f1a5234ec36582fd1a66125c54745e3824a0acc33d833f0d621b0406d80d50bc5203e2fc87fb8d161b7a3e2c7c50ff6203c434837f13711ac60be81250566036c6a0867b06862dfa33dc17d024a0da48fb426ba2d247b436e4125824a036c1688b6d22a617dc0df8dfb03662862092c17d0716) (ReplayFast.packedGroup 6 0xa0a5abc5f316ad497e36286c918f9489e1cb9236a3b70fc461c5161878e0f0c2fe80a92031439e5888397170541d61e28e6500020fbc7405071906e027c3ee4fb1820e20fc7828b129ee3116c29b4f59819218826f4c3c70786489a3f2c509078e0f243f24d51893237a22a0c5090a811f960c687e48fff1f2405c87fe9a1f146c25d43ff9076041e08383ff1aa2005400680410686343a7a5c38922c1343e9828082820f041c4124d03870e41d2434c2c523611d162b1931c8e2b022c3a28715017d041e0838d51078a005400683c307fe020c0808d0f10d2340c76183ed1c723b2e1cd8e269d8738dc1cd8e249a1f3b0c68748699aa20054006913d0106041c2b1855b078a17143608471097e21a2761c40507da0f1472e4d0f878a0f0c72783f91c91340e08383c507863b2c73247ed9e42101478743ff820e1fb41e283ed07fe39623f6c3c50786041c72583f31c911f9628f85048e530e4c91b46b1879a207a083c1070ab61ac2083c3c51cb6003400a8d5101060f0c08387291ee20404798872d87de3c4a394c107001a00546a880830ac6156c1e185c50e521cb43f682c30fc91cb62ad85630b8a003400a8d5101060f0c396810124be11bc1258d031e263ec479947298ab6158c2e28107001a00546a880830e521cb4080925f20e11ca66a8801507863d2c3f682bd01ea03ec32e8663207e343c11387288fdb3ca41f58f12820f158c2ad87ed1d86497c0834d0f9a220fac6874f4b878a0f0c8738e029de70da48ed4ec3878633c673883ef1c991fb61e187ed1d8639c23f6c7ed0ab63e84083c00d002a35440428563078a0f0c08383eb21ce3d2c0ef8341216e3baa083c563002a380c0ef81f31de6041c7ac47ed8512354400a87ed264e1cb41258cf0a64f0a243374f4b9d6207cc7a54cf1a64e3b1467882250fc94c9e3f282231a3b088468e4fb1884e1f823f6c3c31d860a246a885630ab600542e28f710fda1cb41254ec387de07dc75847ed9d863f0c7e282230c621fb27b8d3271ee20fbc7d8532787ea0fac7bd53259e260fc478f48778f461bf43d04833906620bc380887690671c0c4195323825604bc3e052b3a5660fec20884071ecd4c861f683f9190d4c762ad85c490671bf4419486989a6132443447f58a421fd26a8cd51263a0fec1f683c318614c7e2028c92a63b354498e83c50786101c724531d878a30ca747c85f10ca1bfc4124d51878a0f0c5c5ce4d1cb60fc461b467589c2427a2bcc12d1aa90ee61c98fe485f335441e28e6526320fb45c58e7880830054006808480030f147328d510ac6156c1dc8015001a0fc41f68e6f1cf2310402086c50d963a447478e470af219d47d0925f010602148568e8b1d0e03dc0b08dd91a7a013417c849900014c6e1e283c3263639241fa8e4ea6370fac2008e5ca6330f141e18e5707d63992823c409208d2e2e5c58e6ea62f0e4c0cf47f5878a0f243fa5315813610aa80bc37707413bee424845910bd3b5628e8ff097172e2c29d853d1fe135461e18e5698af315c76a47299df63f2c6a8825d0fed0c263948401202d0c1618483048b9f172c2e78282a62715542af85fea623017425a530f8a3e150a015c577005549f66998d310a5e34f2932d2651b9e125c7315265892a124c6eb4d819ae612246c051e59ce238ac1008e3ca39311645614de388a6117c56f402d87d6378c016516b8a123bc286bc6e915f141260bf80849f0b04048ec4b4980a203845a4402b80563e12817d27d02413ece5688603159d3e862d2916a9f0b109c1e84ef186d61b82679c46b08e2196c0588ce319e611c423580b117ce3e14238846b01623bc4238846b016207ac66a4f8588e211ac0588ef11ebe07dc669474f80a21d3a7c0c22319e13d7e02e91c89dfb00d41ea4ef18cbe335a777c00507a93b6629e84a499e711ac238865f0cae196c0588ed91a0a07d4679916922253b661018cd69d732dd45c14eb5985207f40f88df89d3b0da416083b28b8f171c2d385c49b170e2c37b4cf58a3e0e240cf4c6380b600c486b4c519de23e1464d4041940e169c35f85c51d6a0034002800b18c600d40209265209242dc67a8b590cc2196c10c9147209901066c58eb518c600d4360804118a133d667a8e9d1f420fdc7d94e9d87f610347cc4cf5995e32941f98c9a98a33a740f681e118a1318e75a80050b4e1afc631903119ea3e647b783ff1f41318e75a8a070b4e17146c586bf0cce318c0198ed924ca3ae40f98efc9db33ad46318a070b4e171433380330d7e00146c58eef1db23ae277ecf371e4e0fb478d4eef8b4e40c2631c5a71d6a001435f8ef118c640c47c24eb5940e169c2e286bf1dde3ad47c086671ebe1b046318f8524ca3bf462b8f1a9dfb101c77e81e91e6d3e167b784071f41318e50385a70b8a199c6c58c9b18e640ac0f38c629f033e046468caf07fe32927c0cf81081a101c7bc4f819f0a100c7d94f5f87b23bc67788caf07e23e12778c3ed07f63232777c6bf1d6a3bc473c8ecb87da395a67accf51f0a0fac7d94cf587b60fcc67a4eb99d723b2a76cc1e103e63bbc76c4ef18b4e0f947324eb5940e0f62756c1e11dbd3a9e02c8080972708f45c94d8b8d82391a67acf7907da3e6255ed02b04f928968178dfd1c26078c6174a078b8e289477885830afe170c2c286c10d721afc40785f70dba)))) (q (q (q (ReplayFast.packedGroup 6 0x4b7476b40d99016113406c475d83ea077c0fb8c5c83b71b2c04440d99016076c42c80d90ad2158c592836b0cb2479c870862681b3209406c877b0eb91f860118ff08ef71dec0ed8859101611c42b48563002a003400d8627057a47340598785810a043206cc75d0f0a036440581db239a21623cbce2f073639023cace951d3e07a462341099da6079478540d99016076c42c851d0c2e11c41ff801f002a003400d80b3021220a406c47859016076c42c8659105d1db667d81e51a251d760ed8859001a006c056875d0eda1de404d88488ec3213404d87848ebb1d743bc845100360034056880b002a1dec3b0884d0c2e4a9c067808123891dee0ed88590ecb138c1ff476188ae20ea3aec1db10b20ffc1bb87650f2a1f9427184dd0ec21d74587877a8f2b076c42c83ff09c61f843cb84570f291f860ed881f003600340568015010220dc86180730fc22f9240fc6d710b20ffc262845709ba20fc28a87ff88fe1dce21084ee8ecb006c00680ad03b62164405876d0fc21dcc04f91cd0ec91f860ed88591016026c04c91cd0fc11db61ff8cdf0a7a14ec5958ff083b7238c681885321ce076c5be876d00360034056922d0ffe207a3b6d22d0ed9206e08390711a21076e429851121ce076c13dc533098a041c26a879483b7439c429922d0ac615a440580d70c4e076c13d82bd21ce340c412855b001a38a440d81df03e60d0c771481b8386380a358c6b11035076e47185630ad2202c06b8627057a340c08491a11016158c2b480d70c4e0af4681810b21ce214c0ed8825245b1c0409b51a1801a006c05950e791c6431e424845310752eae5d5845b103d40261c4901e9dab35ec0f58d6c9bb306cc1144d039016035c4328d0308a204da6acc36923423a72681c80b01ae2df4412870110c91e466cc879097571db4380878496fb202c06b85690ac6189c934880a91c71134405486b8a2214ca1dcc0c90771214e40580d710c920a61cb8829033d20be284881306b21b8a414c4e302f9076e1b48b7d03b5204e2848ed49017431c40585090f1d202e86383ff1016216428e931c9017055486347ff8136337a3e0d22f2459076e68181db20111ec61e283c321cd1e8628885130f9d1e7e28584468f1f055442c47818ffe1e023c4c3751fdd0e7e0648dc682ab05541cb828502aa35040aa83970a4a1fd400f80151755055600a87f5003e0e7c0aa87b10f12035c3de934f0f1e1e8483088128f1f20943c78703002a007c0aa879f1bb10e7e3c487f501ae0e4414287bd073e1f043818824873f0e7c3e0c7a1105e038c435439f803e00540ab839f0f2220a40968dd8873f0dd41cf47b5a6360f141e18e4b1cb20fbc73447b1878a0f2429086a309851e7e991880b025a1ec23c4c7b50f820ae404487b50716035c3fa801f002a0a140ab88e3001a046c3e082b90ac60c9c85b88530f121e3e3cf8b630f1d214e429880b0f62133c529c12d02d9214e99182d505d2356c0ef8d588f831ed406b87f507160a1400f801502ae238c2b485630c421be427e856d05c20dac3e0480994a602223e0c56900360ecc1b382bf04351ed63e087b50fea035c00f8015104a0e2c142815710a6238c5b1880891c70e2c352833f063e0d54471535190be11943bc47c1a6a64d423dac7c10f6a035c3e493538e061fd48618d848f83035c3e4876108ca1fd43c4838b050a1f0483ec50f1f63133c29948e38ad2158c352909b067e469483e83208feb035c42f8f0511c61fd49a988290e063ec29a9c825098e238c3818e78a0eb0f0c83a8e56a63b3fc41af83590dee1aec3704f0587162c72471c0d71e0a4c74471935108be20ea9a8c0d710bd4c762b485631eb3371c7ac80b491c74d3c262853291ab238c22c88d48f3b0f141e1879c9e0b3c1498e83970a4a035c294847b078a0f0c0cf817710be1de441d84650f3b1e747b983ef26670ff4641531d8d7e2b4a782d34f01ae131442f877908ca14ca06bc0d70fea214c2878f05107613343bc90bb88c214ca3cec3c507863d8c8238f9481af3c1406b92a721761ef4953801b002a0344999801f02ae1e743bc928d1a3e02e43fb86170e16426c36188090662372a85dd3331e0a4a9c00f801502ae1ef43ce8853099e42ea782c3ff0a524c743fa8f05267620ec424885308a64d0e2878532a6631a0c9a047f589c21fd2946c853025a1e72226d33b259e1132873d28d1615366626a853281af035c6cc88691049366606b85291b32439c083931da66613928f4c3970509439e8f4881a9b33035c29485630ab6007c00a800d21ce041c3fa881b1e0a0b14020833f0246070c85b926b1b31439e36184e515a64cc238bc38b2685035e3bc90e7104a1ef49a780d705762d2c3fb43ad83c6380a06bc01b002a03441d687f7052a035a1d6c38b0c2e1c2c98e82810e2e0d5c1d652a7803e005400d852516220e5c0be92a6a1cf006c873534f8a261ef29a6c391067e1a9494891a4a6970dfc5875349825e05b29a3c33325c54d160d98d6aa6870b1480f50e78a4a439a9a0c36d0be61b7a8d6c36d23594cfe1b9839ca67b06cc14f8e9ea67711bc6f4c50b1bd14ce604f8cc0a66f01dc0b75335879a35ca999c285072e4cc61e2801f002a0f2435985210d460554261532f88f239aa996c01f001a048a995cd811af14ca614b8c44a64f17cc904531d8c2e) (ReplayFast.packedGroup 6 0x2c4e0bd8d6e959306ac0d488e39bfa384c0ef8e2290ef06ac0d490b91c21219604c878a86070b54181474b86521d2a42fc5e710be1be427884fb0dc60d5c2eb485f86a60d74371885989ea175a429c32925b52136156926c81df235c074c46108be23aa06fcbeb01be03bc60080e9197921264ae845912a1210e6b08c1302c6369a420d32119010a0e1419229019920fe0078005015920ee1c4851f1a9233d4304818d06d62c9480f83b1046a0762275c3cd085613ac24648378a3e1e82419c3932209086610c92f883370e4c064819a90531f1437b48258906053425e481f899e2c4a40dd0150012221a40bc0990459047610880d9056a09f47ff811d048d204e28e8d8a9017147428486f70f8a1be23fbc51d0c451fd6027877c8fcb1b8427884f70dee400c34a47e18a5e38123eec6ab029241aa3e7c5970aea0fbc2df47c986da4a3c40786e30bd615c23e2c5ad0dc6172c1db41698d4a05a23dec06520651ed62e585af0ae11ec635290428f470e5c2a447a18a0e11b42a2479d8a2614ca329c58d0dc917362e6808d083900060008652829f00040a7479180022eda3c7c00122551e160008b68819b0004066478180022e5a349c0010d251ab600086ac8d2b000434a4779800249ba305c0010c151d960008b608c230004308476180022d62358c0012489028600080a08d3300048e3458b800242122b9c00120f50ede00083b68ae300042b94021800200822b6d035000a1c4a2b4c5210d461bca2b1c2bd0501156e07b8bb489b7136c61983ed1861136e20383fb1c91119e893831f03a9113631a830887ff0ca494143c78b563afa025c04b07f6136a1e2c0fb21690be65798a590c062bc2132cfb3149109561ba8bf9074508c6232853683b7169c50385c482ab3abc70140a7836608c2051c0010146029a020d29d00810476000858b24dd034600490a6815f378c8e48ac880ab107c22991c9159d010655b84cb127d006e843801b187207a470d401b840607ac615400d866a0a7c1d34001801a216400087f50035007e1938264803720ec006885903b621943808254802b032491d400d8eca0006020800105f2005442c81551066113400685110e022eac3c8400d80020be400a885902aa0104419801b001a1134056801f023a1d84660401587fe0be40008041003e0054006801b00aa1f941e2853b0a3603440ab87790f7a3a3c94691cd1bd2374468f80af01c233421e2c5091fe20d6495186e281b3084415a828280ab036402a881287870e4c8c741078a460ee2000c10710b2055441d8041078a007c00683c3023a0f1c6b98d750d620fbc1f58d7b1aee00042378832878f007c006811d020e21640aa883b00820f0c17c88330e024cec99a884c85f3095441d41079076041c00a8569001a006c17c83c70a12119c29d87b50d8a474c36e855b01660f7c3c2455b80824cec7474467802a1ec42a280fd02021f821e3c10701b215c42b485630ab60f1c28e86f90de60d7c34c86bf0a7a1ed2183c51d0de5095698c907483b7010441240d7816e0952020c56d01ae010442c830708ce1e8429b40d781ae076c15f87c503b6035c02088590f021bf418382bf0f421f3c8d891810f46418440b456d83b615b406b804110b2458477d430783b6121406b417982f242fa159c52520ad076e3bc804110b205543c783070ada010442c82b310ee13540ed85328f1f15b4020935110b10ace18382b30f1e007c006801b015a1d8408e8cce85670acc3c7d2cf01ad0ace15987818ada217a159c2b3103e15b402080d9265d0ace15980d6860f21b406b878105670acc18347818fee15b4020885902aa1e3c3e4837f0f421e040cc478f808221643d0846516961f3c3b8c6fd026d1cbe70f8e8904ba34ea12ac255197515b606b82c10ab600340e185f31ab10c1e06b8369234a03642b18387175d09ee2888f7083830b1480440d7808221640aa804110b2035c22881db038209ea17ec383161d07661838366821343e408481f303ee077c7734109821207848af41c190da1cbc2ad877123620aec00a801f001a006c0ec80d70cce07042b185690ada156c17e880b17311dc61a1872f0edb0dac3a2d21101111cbe06b91b10202007c00a836b067a0d0c436932d21ed119e020878e879318ec73740d79076035c2b1855b1051035e97e80d683b7144443240d78082216486380d90ac6156c1e28015001a0f0c1e4846701ae3e5c7ba85c5107e020c3a283f11941035e020885908ce15a42ad85ff07be035c0ed810681af003400d80b301ae03642ad884320e2340468b8d1b0dd234643608d0b038207cc70144678ad2156c00f8015001a006c23385ff10920b1415d8b37015e020c0ec8e030f3a41c43b64467879203641e283c31f2e3ef47ba8fb507de1d14397884908ce3cb2397c55b003e0054006801b057207640e0872e8e8b20dc3ee800d003602bc68a877087930f2406c85d90cd21ed442043c98bb203641e4866f0e890f262b1855b0b8a17640208859078a00341e4801b058a02bc98192090d8a1ae42789257103521063ee88370bb62102424c0d90ce120fe162866e905f0fd42078c8080830ffc8b586c907fe45ac1b58b250ac60054006808907620e1c1c29027166e138c02086c51d551ec63d88ff0905317143da481f8c061fda405c7bd0fee02e43bc477b9c06)) (q (ReplayFast.packedGroup 6 0xe8c17a88048753036c0058019035a034c1b18393035e06341b3836d01561ee403f8121015a1dfc6f18bbf19ae026c04c8d1f0e06212a1b1c7b9015a0ea41b1870310b50d8e1d483630f710ea603f882081a71ee403f80d31bd2036c06992c30f7202b41d4870316fa1d6c65c809b0132212a1d4c0d30f7202b41d4837300fe02b406d877f07450ea63fe8d030f51034e06d807f015a1dfc2b58565002600641d480d30c424b3c06d800b00320b340558b2687531ee406d807f024202b43bf875f0f961e646e3836d016e3f741d447cb8f72036c03f80ad0efe1f2c68a8dd310391f2e41883a31a211ee60908854815b048403f80ad0352033c3e5802d0fbe0a243dc87f5835606b462347df8fbe01fc68f81a9015a033c016807f16ae49446ee47df835202b406781a901b6002c00c80ab19a606ac66a801303c6020c5f347cb81b6002c00c80ab03521fa43e3c099044f06cc66940cf86da21da056c0db16fa033c03f8121015a00b411380b71b8e21543dcc8210fc6201443083710e022f0a113c0ad01b6004c00c822719ca034c65c43a999ca1fa43e887df0fae116c14c80f0844f02b406d8013035200642f880d31a6e349c1138cb8819f036c5be80ce86c709543dc40cf81b64b0c03f800b002602b41638083151d02b60d681a906da17cc127407f81b6002c0d681af00320dac06792fd06c602b43c68ce516560d9c1d4807e819f033c1b583871c11033e09080db0fea2d7409080db0ad615945fc838b0c3e384406787cb0f8e11443b84e1196ba2fe41c58c071c21212e42592cf0fd538463d488010ffa1bf46814e0996e2400a6f4c7f3180e1eca6f1c831009d30a62698818906320c4614882c90631c0c37e88309bbb02643e9475b8eb61f1a6e9c831105a144437e8b209b170d241ce4d5985560a843eb4d1f8132026c3eb92cf103934561bb837310012f362439186975711745e6477f801600641448d150efe2eac0564d15835a06a41448d150efe0db41234d15835a06a41b582470f192d760c68b5c964f06ac66b8cbb164d344641688311a1711943b84d0388ca3fca3afc45b08ca212a067c0130032033c0d587a90f8e1d7c3e184651a62385c12e8e6a9a030d049434c47872a311a67dc71b06820c7267ad2050a7d339604c809b0fbd0c5e3518316844f089c3f14ccf8a3e067a5b0c51d244908861108ce516c2334c1118cd68f3306343cc4cbd8a96490c8fe4ca18a164a8262ec28d0739311e30b827e976f06ac0d68393176d30ae3618ad298531c0443a4c0989aa14d23ccc39720051dfe60487990ec60a9c3bf4c098ed620b415487d68f5b06ac0d48ea51d5a3c323c6cbf9070e0e141c4878d0f4a1eb43f887a88f1b2fe41c3838507161e343f7881510021fc60d581a9051607240d98e928f1b2fe460491b1070a0e1c3f88bdf0f1930265fc836f0a3206641c3838b0ad615940d5862701ad301e2898b4a98030b548844bf9835a06bc1b58b7106cd2fae0f58c4a976f032413e4bb58f2a2ebe63281e31da52eae2fe8b9986da4b2a5c5c47f091d2d761c4836b20050d8e1b4800b035a06a400c82c106c64b2a26dc4db1715213e0cf839301a50c5e2b585650dee0c5c37948458a0e46ca41eceb51852386c0f18e068f330a9415887ea8f2706ac0d7910a8edf04048f1475b8efe02e43fe470f8d221c3a1f4c69106050c5e1ca862082430c5c26284e309ba1d6c3b780130aca0fa42ae800b07b215bc00e84870242142441e806d0f32213c5ae8792907b13143b7855d00160f6400e812110791e4e2b580190f2520f6009800b107a0214607483d802615941f4800b079a211423680850f311e4e29d91dc8edf002c00e812103521e4c41e847f0ede123c6b582e702dd1dbe005801d024206ac0d48d6b03c635b23adc317001600742718121002602043ad87930ede21960388c04909f0fc46b9475b862e138c00e800b00260204090875b00ee30123adc31709c600745be800b002602042b284dd07d215741ec8121035606a43ad80751822303c6038c0917ca0fbc0f0886524be474a3ccc799109e36e42018daa909f0fc41fb8dac8f33304460783eb18250c5e005801d062e046c3cc8d790996213a5bec00b003202ac9679274862f2e64905882116fa0dd4284930f062e2e641a0884f0026466c2b2854307d2143471e8e39092a065a5cccb99109f14248cd884e973314248cd930f239e15942b786b7003a004c0af83e9172f499472d8e770932374a395c72b1bba3aea5bec509261e1ee25b4c12724b12d5e195833510050c5e193831716ae14240d681af2336150c27e836706da2da4016877496d3002c009801d02be048c0c24b578aca15740d5800b003a06a490c85470246062c08085c502110c5e19385090aca002c009801d06a61b8c09191b70a8e06140af831706321b4a413c82710052b260a490d890ef0adc5ab402d8fc600b45ac80db00160064055807e875721dc564407f835606a46698cd503c23362016cb5901b615942ae81ab0016004c0d48b6919a6335459582a100fe07940f183ab05a2338c5f3912d21d644c43318cdd19b6337c0168ce496d3036c00580190155037606e8c4084432d8470482211c5d2d8611382251bf52d6604c87e2875b0eb470b43ab870a0eac801407f835638440d48dfb0016004c0f18c2d00fe) (ReplayFast.packedGroup 6 0x79c0f98c42875701fc1d5444d80fe368a1e2c07f03520882197c0b919710c2603f832f0f1a208217bc51f04d1069e1c881a684d3142423885448487147c11ec5090a8906be62681af1dfe078c65841af83fa079462f40ad8d8e1b7203fc0ad00fe0b0c005801d03521f8c091934480ff096c2b2855d0b8a01fa0d3c6b30d4a35040d7411d866a4a5a06ec09f1d3501fe0d581a91c1e3a040f28e2080d741e428240578a3e11ac2a2404d87264b22024c1ab03521e541b18bae808b34f406e8cea80570dac3c740298ce2172c3394003809a022c0014027900239540148e7f004e0fbc20084091cc639b461f802b1c6640ac7c2807e805700a473f88011caa009c2048c3f07de398c02f8405034e39da013c8011caa00a473f85751712015c61f8027040608140f881fd1c66391470f8e0d023a01247368b3d1d0a01ac2df873b0e420114015841f19d200e411e80ff24c609a2035c0291cfe080c71981fd1c1a2cf4742863f1d2101260148e7f03fa38340f88e1f040638cc02486350c823a247428803000a2cda024c06b1cc600a473f82031c6604744008e55004e15d418487cf19d21cec024872120d23a12035c0291cfe081472282031c6604740fe8e0d03e2387c4008e550aea2e24035826d1006090c744844d19d101260148e7f03fa0124706411d8052165473f405780ae387c0148e7f023a38340fd8e452622360a08ec11d1cc6015c70f805d005239fc400803305ee38cc10087f31c8a39dc1da93111b010bde7af8033005239fc4008e55222a2d143a681011d1233a469d8e6d0c6a2d220d3c1f70fe600cc706411d8ffa015e0148e7f1002395402b8e0d006607bc72283b51d1a0474731805f010a05fc2448e76823b200472a80571c1a00a473f81eb1c660f74742811d19d200ac38f906f006607bc722913d1bae16643a38e77216a1d44080874e823b00a473f81ef1c8a07ac71988011caa0f143ef8e7680af00a40f28e7e80a705dc40d40299002395408e8e1f0ff230fc02987cb1c1a077c7198d83034e05ec25a80870e4a017c07d8e6d1cc633a402b87270051069e3e588051c19014e3fc8c3f100239540298e7707da1a5c73140538ff230fc4048e0d0066014c731805f0b523b840424053823a387c3658e450ff230fc4048e0d228a375c17b805322e608740198585100239541f585a31cda3e842ad8e890e5e069c38c873f03ce38cc5c983dd19d23a4474284270aee18b42f048098d962016722811d03c2387a3fcc11d1c3e078c70687cba2c6360a08ecd83023a12443e58c3f21e200c488b8e7724ca05c483247cb900a07e43e58e44823b04743e5c8011caa1b2c36387cb1ced047608e8c3f1c8a07e4402411d98c6017481f85ab1d7e0e3418f8031035601742d58ebf05b6008481f913b1c1a43c473b88011caa447c061811d0ff20f6c1f684bf03662812402d1631c19200e10190f51c6520066c1803f20a6165e2fb83d88b2b165c73185990b2a387c744806b21e91d3e736874f1a751ff68158e1e8fe708043f947f9a056398a3f9d0491c891fae01a912c8fcb10f48aa47df83ca38341da87cb89123a323e1c69f05ba0c7a3dcc00520651ece23585468f530adc7ff47a58b0215fc36e47a3801200140ad4799806640a23c0c18f01424bda0e6c2b5071a491c0e6411d871a0d5416d82dd014204720e6c38d042209f40e6836d0f0202840c78bc48f030db41c6821125ee40f408e436385120d8a3bfc5250f4502be02a80ae8eeb0fec99047658802411a17dc2c305f51d8e1a08ac88ebf148c412474f87ea1d3a2e6c35d0f0110e621c85cc8003004c000475b9a922e7239cc38d0ec91c6e1b88bd28c430d04954461f86da2f3a2fac33f0e71179641490568adf0e2c14241af835e06ac67d43a786da17f48d3432f874e02ae1b680aa85f702a42fa41ad835a0a245cc81ad051217cc1d341ad85121e343eb8d59055a0a4c3b187eb0fa22edc3fa87a50fde06b492a838d065e1f4a0d6c1ab035a0bec13f44fd8a9609648fe43a987fa09e473240d781ae32ec69c82571a510e9e12d81ab0352388470781df1c690d8e0d581a905eb1e540ef81f518a9096e056856b0aca06ac0d482f504b620b48cc87fd06c60e2c1c288750c3e20440e48e1d1bf21ba470f8809057e06cc3f5436385ea096c5fc882c84b70bd405681ab035e0ea41b1856f04b60d4c14283a70d4a33ea1d3c8270f65096e17a83a7015a0d8c2b784fd0f66144c801836f072a0e443f988030356002c00e812305aa2d546b6835104b6066227ec7b306be13f414291bf104d15be2b5855d035a06bc1b58b3b07161f941b386bd0bc90ea61d386fd015a15ac2b2855d035620c41b59199233a200430f88150392387431985c51c350e9e17a80ad0ad615940d583a7024220ac1b59199233a1fe4406829716e20724801838b10e6187c3018edd057e2e7c3f443a78ad615942ae856f024221ba17ac2f510b50d8e2b585651eb10bd6056856b0aca1c0c37f812110e63d642b5856503561f0c17a828510ce2d8c40686a5213618843c983410e350c5e346874a85eb1f0c1c8880d05ea2d8c43342f58a420c5a069c68310a502b60168774815717cc965407f9ff2387a016c07f035a034c1b18393035e06341b3836d005a036c0058019015602b43bf81ab075220845ac8cd5074e))) (q (q (ReplayFast.packedGroup 6 0x1dae1b4876a8f9f026c22b84eb89ae13aa3e6c07325a91f2e05c8a588f9302e407840cd85b603323e2cb1115e51efe1b88a328f7748b457f47b986e6298a3dbcabb1a162ae2189c3970a4a3524859922506262e0a3dacfdf14b11ebe1bb8bc28f5b116c56d47ab977619fc96082e08f4f119422d8ae48f3706cc50b47958a6e1444579479386e2265a3c8c2a519f11e3e68589c88f1b0a5415089da8f17480c0ea80671bbd1e2627191ce8f0f142422647858716407a3c1c387203d1e061b683088efb002424341798a3e0e241b5883b02f21a62188c3110eef0454033815a8ed70b048d2476986da4b3c1e9924f0b1a1b7a3b3c5ed26051d8615f91b08ea30ae48d8474f8c160c823a6c4c50da51d1e35291bf09f21c8484e909b0c26183c055929300591c8616e929480af015c39084d310711cee353869d00591ce61468bd28e5f0efc7f247198c1e217a356c3730d59113e12d819e8783184c2b443bf818a030401043bd818a48d21ddc5250789015e42b83bb10c6470402b43bb87760f041df86d70a2a13ba1ddd1b710a10ea693b8b050db9015e41180570752138c1dd85468753015c3cd83a90a0e0ef438c83bb0752141c8f0844f0f751c6641b83a987521cbc41a43bd8776131485083bc8a2f19bc214c68901650ef641c84d110a10eee1d4846d108d015e1d488470776141c02b83bd09ba10a2215c46b0a0e17c42fb854509f62ef4968928088530ef42718851098a1eec215879a882b00ec31243bd87761ecc1d4884687771ddc42e82b1082a0eec37f879b0a2e0ef41d28806877b147c1de923f071e35248198e64877710541dd88630a3a483c8df84dd100e0564262883908521e6c227c42b10a110a63c387bf00e60cc40978c19216a372a1ddc85d082a218c15881690a3e0eec1de83971b8e42cc05a8ad31a9245b421485070a8a150c256875b16ea10c42278f0e8dcb141c9874415882a217228bc7bb06ea0ac43c4839d0dfe218c28e91bf0652201a20ac4e30752483c43186ff108e141c1dd83bd0a8e466c7328e5707c210ec2d785a917450ea61d4885d082a470c41c85170eed1a6628485428a93427c25d86a720fd145e22b87188937114490d43a98752105434c442b8a2e126a214d21b016a2b4c2d68477261a02d42e88567072e42cc569851f031a142459792490a9212b424343a9875210a420f850907760ef472b8e6523361ee41ea44298dfe1f3428f85090a8610562628720875310541d48429072e10aa214c415075210a459784e30f0d10ae28e86f90dee16b420f83bd0c523f948b68e5908ee464407c90bd1c4e191c72f441588aa20e21d4c3a906de0e5c1ca87ab08270a6c1d143a9965e131428e83bb077a0efc18486f906da10ac04f87a70fb610542098d49075110a63db845502d21ebc1b884288d331a6437f86e488530eec1df87270c8e10a2393c33707391a665978b8d0d321c9a397c4d70e411c9e1e083bf09dd1c861dd83c109191c7e34880268e330eec1df93148dcb2cbc43146b18dfe3fba356c29907451a6628c886289370f041de812d09351a56038833902dd1a4e52e80b9138518463818ff28bcb084415b92788bc3142436486c30dc20d4c8b745bf80ca41722d1c5090dc916662f9866e878b0e2c1b5850b0789165615686ff1e1915ee2d380268ae303ec10b809483db07b463d81e31d5107b60f081ed189115ae74b81f91dc9159610882868abb0d6c802444d89c64c3a015c1b31c15002e005802a888b002c3c043c5801617921dbc00b0f690eae00587c486c7002c3e443098016202a051c00b0145053e005814e84b7002c3c841ad80161e3a0d5c00b0f09033600580cc8353002c34941a780161ab20c3c00b0d29048600587388167002c30840ad80161d82055c00b0d61028600580a080ff002c34c404980160eda016c00b0ae100860058020803b0d5436c8680802724ac484828d1231002e03f81ab03520c240058013009200b4867400b8612002c00e80130092046c2264049853e06b2009c01304b500b63d6817b0899006619d92968027006403f80ab0f1a06ac005801303520214016817f02ee042435f832116ae238a016c07f01561e3402481211056002c614855d07b21f5c0d98819005a1dac0d581a91d423a5c75881e7079a3aa4056881c809301fc02480ab024202cc1d5404980fe02ac09080b300322c4c02440ad8a1617c423780ad0ce50126024801881670a7c2bd40498026002c0424019803201fc05581210092002c00e81a90366046c6b5404980fe1e340d581a90fae1fa42bd878b188a0cec02487d90d9601dc26c8c6c803301fc055878d035606a41b190cf024200643eb87e90e021fbc3fa81a70fa23fac3e94019835601fc0d48363219e02ac3c6802d00321dac3be87010f061fd40d387670fe21da200cc1a9035601fc1b18c45003202cc33083c4816701fc0868019801606a40d5807f06c631142ae83d9015615ac2b28013003a006405981230a1617c45e3846f088a1b74337835309fe13ec36286b90d8e40c485584b90f26061c5db815e86c701fc05581210af60a7c03f80ab0f1a06ac0d4882b036616640f381e903d60d8c2ca8c4a8b3306ac0d48c4303fe080c1b18e990b2b1b2c614926a8af701fc3c687d7035a1fa414987010fa21fd43f745758af607a40fa8d3e896b) (ReplayFast.packedGroup 6 0x19f496787fc8cfb14a4967867c905b0fbc732482b817228f2414c4bd0972051c13c45498286148c2a4404d84220132074c0e908ca2b3a413c11f1b0920967dd862b1f7d2086410882390460fbc8ed48239cba102461948219c92393c1fe8c30849f453c8ea824e903b23ac22c88de85c3207417090aa903b15842b390aa8fbb1744048841c8ec71f7481587629037134c449481989e64502357c5d7005905ce35a86af02e52056232920c9023021c021480d9ee61d949998f6290170ddc404c38125e502562c58094900f0cdc1948936900b06ec125480384de4362170c2e1177520063018ade8ffb118422d8ac28ff3120434047a98be61ea23fac2db25911fce22d8ae080b30204443805903391fc622d8aa48fb7116c4da47ab83920bfa3d3c45320b11bee30b86fa8f2b3bcc02b41a180e205ba08ac1152682015c16085f306d60ecc0adc35d24f1045602b919711ce1eac3d38bf302b64b3c29481150f2a2d2c53181a104f51e9e3d5805711ce14a4967811510da1f6c8c082890f4e1fc43b8924112c91f6e02b886d0f56239c9678529022a1e543ed87f192c62bfc3f7c5111b311f6e3ed86fd04f51f6e4b28a930faf1354038833302dd1eae4738529259e045423c87d71a821eaa3ebc05711ce465c3e587b581aa34c23d5c05707160dac0c687af0a4a2b4c05a905f0cee174c3d547a795c6045404d879590022b923c9c305207a02cc13f41a7834e1c2a3c8c031205d183e51086fd1445106626a89628343298437e8a62822b1f6c3d38afa80af045402b842b11ce1fbc0d08419155e1e4c93641a191ce1fbc08a841900ae1424557844d11ce473405887950c1e1f7c08f81a106ee1e4422b8cc88f2b239c8e684510f29183e573860f12a51e563ef80f303420ddc3c8807312b11e463938948834306844b2478f9a36345c3748d188833239c08a8057239a1f7c0588b6108321e523bed1cd0a1233cc332908f0dc5106608a91cd0a1202d467990e283432b9c3e68ad680af2bc455781a100ae106496788e7142e1e4c3c78bc28833015c55788e7022a0ac40b4877d073a0ca4543405791ce04540d08aaf00ae0ac43c392cf142e1e3c5e18377259a259202bc1a1022a2b4c05a85ad0a12187c28f818d0bee1ed434d8187217a10649248057090e432480c46b18132288a0d0caf1022a2abc473879115b6068435883770f261e1c4b241a185621f5c1a4834706ee0cdc0d082ed14461a0c8e947d785621c9a3c8cadb022a239c55787d70a1218440b482b10fe21e443c48bd312611e460b482b10f211fc6158834906e206844f547d78fae1ee4358c6b115e51f5e56d816905621f5c3f887cb17551fc628487870c3e248c90089108faf1c343c8c7d307391e3e37f8af28c1f0ddc3934115822a2bba2f2c36d0be617949a04115822a239c3c7860f0f221fc455787010fad1fc64df87cb1a5a2aba3ddc70115e51e4655787010f75183e3c7811511ce2abc380860f01621f7c3c887950faf2bcc3e4c61710be4894278870b0d421a6c37a87c581564a4a3cac74111cd1e4608a878f155e1c043e2878f155e1c0457988e70c1e1e443d687df1595183e3c78aaf0e0204548d684f10c1e4894579460f91ce183c52c8c07137d19de40781868c1f4d045798ad3016a19dc309860f0d1600b23c7c115155e1e3c3ca87c911ce32843f891690366383a3e4c795155e239c3e483770fad1f263c781150f772bcc6508ad3016a19dc309860f0bee00b23cad2cf0f1d1bd60c386f48f1f239c3d6867d88ea39ba12ac7df19d5045657788e7022a095455c873d0f75095608a88e708ca1e54116c7f315721bf455d415b8f1e272a08ac1150d5a2aba08acaf10cfa04544738aaf02b609544df87b5056211943ef80f1074602dc1b88441028227ac1168a7e8f6b02d456985f70f6d056e0ad88e68f5f203c05a87b715a519f6473873d155e1fe43da8a168c23203c1b1928f03561a8437a411595de239c08a8aaf0c221ebc232867c8f5f1fcc51087af15fd19f63f987948c232abc47381150f9219f439e87f512c6184447f47f58d5a4b323f8c25512f119f633e90b3072e14946a08b75016a2b4c2fb8b830f6f1a6c0d5467d91ce045405887df0f4e4a62116c465013a176c8cf8b20834302742ed822c822f19f408b8486822b2bbc08a81a111ce1ff4356c70315e1068608a89a50a26239c55c84651b3224f20adc4650ff10456473804f11ce1ab455781150fe61cf43ca4115831a08441c992c90a4a42cc0d081151a82056a356c6ad009e239a356c7b711ce1fc43f987f50d5a2982400c77115cd1fd63dc87f31fdd1ede47387f10f6d17e62fc85eb00591fce381870115fd1fc647387f1009e239c3fa88010e061fca400c8e70fea1ff63fc846504aa27223fcd2cf16e51fd651f8c0713491fce5308c0713911fc66a08525072e3ae40cf47e98b6a1ada3e4c7e90f911e463c889db053227e23f7c2ab155d1fa615282a915711f264fc82b114411efe36881db0da91d0606a87cb1971117622e87c88a9f1d042a747b986ee1ee2386c3730f7d154e38685528fc7144c4df47cb8f9626fa3efc09b0132283a3edc46517a11f660438eaa8faf2f0c50b479386ee0dd44e5477d86ea1e4a02bc77d07b1000e02b80028aa7015c2a9470d80ae1c323e9c331150d1f461ba8373130d)) (q (ReplayFast.packedGroup 6 0x1072471d32711c642922fcc4d509a6253a2c5c52909aa259a126c4731cdd06ee05085f9049a092c10a858b037600b25aad20113a12d2604d927a968f026c04f88aa8bab17541b34b458ade04a259ec45908b62222449c3b301f23d2a404c33102d91fc63f888cc8c930db440445758dfe2d1a281c5750a050aa615485a181b61682186c30d17b903be324889281d303a407747a98686047a1f4c37d07d11c861b687a8822b091408a469f8d3e1c82000c80f00010fa609783e885070e4c141496f86e60ddc1ba898c8a5b0dcc1ba898a89b30dcc1bb88ba82532cf4094896f09b214b4380895115c247a43598b451369136659e8ac312a213645a4909513692d2659e91e915c214446048950968b418453e4b3d825225bc2298947167a14b43808ad123d21acc5a1c9ad20c229da59ec12908a6251c26a8b3d212a26b259ec12908a6251c26a896f23d22c545684b2b848a228a57fc7010fe71fcc4764a5f90c62a924b7caa50252218e2298a9a8a57116455943a595661164552412982520e9438088630a5625bc4c68137125125be09483a50e06218c295896f026e26124b7c28506a615a4359892712de2462431c1290a560e94381870110c62bfc26a8a5e95ff218c3ce89c494bf1c044af486390c604dc289853309a6251a431ca5f06e6270c08f83370e4e218c146934112ed297e359890311ee15a4142835312df047c42986831aee195c36f43a592760e9409bc5131b3104a6094852b1fe604dc4e243a58a56268a094cff30a56261452f852b074a04a43598569050a0d4c737865f0cae38d436f828d0d06214c4b743a594be14ac57f81298d6623f44e1899505360e92001c12900052bfe9a0880f0d12217252fc52b0a6e144c4d1467d879a352a295caff23d219f43808a5f15fe19f48f487010a560dcc4af8a1d164f0a343934b1fa5da14ca295c7030e022c14273852b15f24d04341848e960b3664437894e8cfb47a457f867d25562c12589c51118112c16916895e95ff47a497a886b15692bee194892e95c72aac37e8aac947f23ac45a860311d90aa64fb828f0552290a4edc6031565251655582a913e920769758a448b430ac45a182a513bd12ee339866f0b8244cc2d08626848b091425d87719d3a0d7416083692571091625d856f048a4b3c3b8430d8e660c3418584be8ee32074476877111d520562558b1f04911dee10181e91e051ad60eb91cb0b5619aa1d6c3ad1869168610a8bac8ad70de4181425d839e0972261c57f2509130627884c082330d8408c858a88fb385c2d08e3a84bb1ad419042458976465c25d880f048a022416084c324c214a425d825d09c24b3c12280890582235423e8087023e36fc6d382051825130e12e92cf097614a42708369048a022416088d508fa021c26186c50dbe08fc2b544c384ba1384122808721f9091612e84e10a5212ec04392cf06d20cfc59986c9023e202436584f309e24d0436f847d11aa2054122873309860752122c8d50a5211f4043877b048a1ed4038807522ea251240ac23f24b9097625d825d0112203c12e84bb06d2202440a93270be64d0427984f124f21a2436384b9042a00b42d7866a902b12ec1b48809102a1b1c37088e389e613c44ed8818902b12ec1b492cf0a5211e440a825d234a2f7447148098d3a20224dfc9c50172297a12ec4bb0a520b044df92cf01aa11e440a825d058215bc3118a3f259e11e4407904d0b8a16a47338e6b1c963964565c3ed04c9097640a856f0c460cfc1a18bdd1c2e399c93e8e6b04ba2aee26a892090131a9c35e8aba8ad7380c2b58c7903c63b8a2b5c1f9261507b640481ed0ad52b268768ac903de4092564ce0703c2386a55dc5f90dbd28fe40786d322221a9c39d85f906c6085442c49dba29612e24dfc4bb16460b0429492cf023e11e440a8d76930f058c602415d82ba30124a4c559126315842e248ff99e2396a456c8ad1e5d238e7348e1703d638a2456c8931f6a18dc7de48938c62190c7db487580e221d2443c92110ef02e447e4875988a1d745f58c4290cf2fdc0f58be8901307b462d47b598d631640f58c9e8ceb119422d8a54897719d43da84bb101e4d04344885d100f233438088ec8ceb1ed440385e510ce19d451e9103134519d63da92cf100e219c28891ad09ea13cc2f2880f0be621d4270867524961a3439d8809042a175c30086f090eb1fc428888739b3224ea433c7b5101e4d04344885d10cd21be269853290cf201c55a486185aa4b4a403c7b509761c0440793410bca1a2442e880714be301c4e2480789761ed440793410d1221748d684f30d061c0440384e124962182403c683023e48fc403885f10c713546b886c91af121864298a8c90bf214c49b485d87821c6401647b589761ed442dc8cd10a31c0c47547b5a59e12ec3da88150a5211e442888579566215637e8ab490a347a4915883a8f6b12ec380870315f212ec381852908f220548f4922b0d261ed2416c82d1d01212e26a8940908f118454d483b81aa20ac698483994d60f34534482b9056268a261c067098520c61b8837311591f0610a802c8cfb0ddc1b98a5e897b0dc41b98a30897720c44668831097622541ba92ab07fe22143b188c2897720c433e80ef08a2148c1ff91ad2682209c3b484f309c2050c25d84bd2496462435c87c1117d20d628888ec9063) (ReplayFast.packedGroup 6 0x1bb606486ed033506861629180820f1b4c18f831d0b822e9a02aca932602272a00fc50f15e5006600f8951003e00643e78055020e1c0491588e509aa0cec0d04107803e1f3c3eb89b5162647a45704019803e015437d922b020e1c043818aed0bca285426a8019137a0e4c064916522fe2a14093880880330dd400c4107820e007c02a922b09aa2ab42888a5f0a651bee02a87ef019245943e7801f162648ac37d47ef8f9e007c4da87d78a2628b429a47cf820e007c55246fb97b62a12083c01f12a2200400f80550df6041c2b787cf11ca1fbc3eb8a848f9f041c4b546fb90021bec3e7896b8a2223546cc47cf8ade1bec400801f11ca26f45768465026d1bee02a82b9003e2d5a0a8c2a3255d007e02a88270f9e116422d801f0df648ac0a88b9311a114ae22c852b11371c0457c46fb803e1f3c41380550df60544448caff0fe1007e3e7801f0a4601541dc880111a91f3e413801f11361f3c44891e911c7238c38186fd1285238e4b5870112812246413889b0f9e15bc4ae86fd12bd200e48a86fd122d1f3e294882711361f3c0a8824500aa11e49158b8f0162337c04e8b588f9f015400f85230772091444d852908f215bc05888e311221f3a3f7d16502a6460419f88028f9f1fbc3e748e38fde23b244dc0550df6226c4af889b1002209c380893a9137054402a889b0fde1bec5a888ec913701540a882450df61fbc50e4899865a05b2448c09d19bd212e49d890f12ba059e2ed82a702cd1f3e5a392ed075912062888ab482a3007c29183b900a905362d8917f029a05441b6900d0375059e1d1834923fd007e00f816711f9007e55d801e878f16242c69302803f059c4af83c7048a007c0b385290e021bf42408b3d122a25041b592e103664b7a240c01f0e02059c400893a878f059c4af801f02ce015438086fd078e46644a043c7803e1c040b380550bca24ec02a82bd121e0dac8c09083064e0826971892e840f120494a401f82ce007c28988490a6d007e0b3801f11c63fca00fc20702ce257c02a8ff308a2007c15e8cbd0a9647f405b860102160f1c338401f82ce0e0c02a82bd1276007c1d040a78542029a103c0550576059c2f2836b23024b8408f8207122e06cc6c84207870e0aec104892e82cf01549158b1f14aa059c103884b11221f3c4d9489194aa1c044d1484b91361c044484207963e29540b382451002212c44c845b013a1fbc10389d09133226c37e88989097223422d884a963f01549158b1e971f2e3c4ff870314512e3e38086fd13f92c7e58f851308b6366258fca5502ce2c7c5c74b938e021c0c4784b8f848a02c45ac8b89823e33025acc09f1643227c38088aa963f20040b3824514aa22a402a838706d602c41d887a9267122a645586fd11512aee915805490971fbc4bf458b88b622520b3c05514aa48ac2c5816713461c044e2416780aa059c915884b123b1c043818af89097144c42584591b31212e425852b0a65059e02a891d15761c041ba851324563f6c0b3845315a1059e2998b1f02ce4a5a55dc51310c621ca52ac0551576295402a8abb0df6259c6044abb8a26302252ad22b12ce2c844e14a2da4aa059c7ed491d8bca015240bc6fd1385200693480548b17466402a44eba0c22a2a274c459138504a61bc81c9171d0156094856f00a9139e22c845b1171015602a88270252139c48f8a570dfa144452a84e9048a275c459836b0162047c04c880089d30b140e091811306418451744e780aa209c09484e709d224a4533845909aa13ac26a83ad013e2784242879d131913a637e8a5c89cf04a402a84e71252135427484eb885a22ea274c2c5038246044c693011471139e2738055048a02c408f8b491981139e288812900aa0b140e0918109ce2d7448e44e7957614442998453130241845164055825215bc02a442d88b6026c1d6cd9909d2139c216858b091d015602a83ad048a13ac50a895711ca04a43f984d504160a3c40b85d9260614cc341889389ce123a275c3ad00aa224c2758b45813a0a3c595c20b1bb1224e02a83ad11d920069708b4289d7091450e43ad968a0eb402a8ae0875b04a42b784eb00aa04a4595880116b20dac4e283890a4612144498d491e96407c0ea80f525c20eb25acd23f2302274415f920112fd2cae2758055100204dc4af480188b22be2275c129058a1e1409481c100aa056c4008905136625fc229809f09d520064af851320c20b148c08a8c8b1717645ac4055825201542c588011656082c1b5824507021b5c08f92e11712464c4964b89848a02c45c48b8d81322d0a5c4d34711812cae1228b2b121a1f5c4f34801a2f204a22c5c0550dce162c400862310d7047c6bf458b80aa04a44a8815b058a46040e083810dae162c4c98c0112e9162e5ef82c5230229f202ac8270dfa21ac2c5851100aa14ca5bec45308b6235a5b9c45308b62282435c86b16e60914487820b013e22141478dd896e704a41b5886b048a4b8408f80b10fde116c452809f168706cc66148e388b62212435c129058a07048c0815b10d60e0436b890f04160d4416a892e90d71354288886b08a62d0a0adc2c506d64d042f9815b26821a2499384f109e6203c1b583af2572192436482150972238c2d7802c96bb114c4374b598d064c0a1b4c369057e46925abd18112a226d49808a7c92cf14444e245d58baa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aec959884088bb1bfc4af442d92721bfc4a743ad8b5e40ac14043a58c06257a03fc36d0a121b84341807f1276214c497429d81360a72170c1c912110a7604f887a84ef24a4445829d08b908b626e8546826f0b840378055003208b413b856b099e0e941d68703026e2a0a1d6c4cf14d604bc21643a5a37e14346a0856b099e0eb438183a5137515ae553870315c90e962678b0f0a660dd41d24277845a01bc02a80190ad609dc569868d2166049c5838aa7039629fa216c899085a29aa2b5c055003209dc0ac8adb0cea047c6aa422d8ad619fc11684cf0a1e2354299456b80de15ac30bc617035115ae037867f00aa00642b58b3b064e133c52989b48cff01bc02a801908321c5c1b4867f099e19d4343436986d21c2a343c33902d919fe53f9301136d19d6097812d13250f4633a88b284ef1d1c037c05515c20154037827707a20b822c5c05515490f463808ae285c3207c116c055045909de00c805500de45e456d82770dfa207a13bc3e9150508b600c8ada80df01bc02a80190fae1c045738337045a28540d9829f05d20d1c393422da6821a0c766406f8b160b84267850f045a015433f8aad0a661fc431480db04ee0db44fa8339036605bc178806f00ee11fc343848d22460f4213bc3e914d60e3c0c6811f1d9a1a0c9a086df0dc227d42f685e723da13c405683390366363c0b682e90dd2049c1698d8d04ee068a33fc1c1099e015433f869511c919fe26780550cfe0fa434a88c08cff047c1b584cf00aa1dac19f92e10d2a1f34451458b903e0b82295c8c10132279a275c21700410b86116805500322a9c0e0836b022a02c44738a0f25c21f7c08f8b42845b08b402a82e1134226f48bc83e913250b8602a822d00322fcc17e8aad22f24184542422d80322fcc02a8aa7136e45e48308a7e80ab0064413805509d608b4381852b15a61a342c58d410a1e0b84545458b904e006402a84eb0d5914ae02a84eb104e1c0c00c8af120fa038c274422d873208b428783990a563662275c4eb00aa00643a387c90b16143c267867f0352170c2f6853308a219cc25e82890e4d19fe26780e3026e26522c5c11f0e8e0e643e984f7868a35c2275c4eb08a6209c27b805489d7006441380550f76143c27544f78e022b42275c701160911661b98c5c885b0cdc0b6413786624d2202ac1370032015422c842c824b1ebc1cb80b515a642cc5a78125177510b694e9343155d015609b805500322ae428784cf075b0e94299413780320eb409b8055011e106405a8ad30b5a14941b58389031a350433b87af217a08545dd930322b619fa20cc485011d0eb600c882700aa1064216845909aa4d0c26a860f013e0eb2216c36b023e4b846b581b31435106602a84d5026e121408a850f09d6121408a84d5085a143c4b588f086971a4c45c413780aa0d2c09b8019083226a43a089a48833015400c8ab308b2144c94e8532826f00642c58513026e133c20c84eb88b214ca20cc513003213dc38584ea826f006420c8459026d1c2e1b591bf17aa426c278868b2182482220cc5130832200429944f789ee162e385858a8e83116483e470b89d241f22c5c9c908b21f8c6cc44f78b161c2c95f84f68e17133c3ce458b9612045227bc50f08b213aa1a5c01900aa13545f984f70a6611642c589d1161e0d2c3ff458b8dae1ffa27bcbf3100236621a7ca910dfa2a4a02ac34f00aa162c569868d162200646a08aaf147a13dc53646178d161d9a2c5c1c106250d3e00c834f0b16015c267850f0fe214ca117c12f045d162e02a834f003215ac934858b20fa116c9a588b48b17133c287858b0a6515ae3ca88e701621f7c9348740884b4c04536434f8032109402a87170ad61f241a745f5825e04b44c7456b934a4c0453744f7825e15aa212c055003210920d3c7190c2e489415e81a709e217b43d2866a89770a2c8ca44258bea1a943858aaf069f268c9a58a3c845f0b543d540558f1a006425d805509ee48f4267853308fe1ffc24686d7069e108c21289ff036608ba3c6c0190976015455784f786d6006497081c1016213dc267850f0f1a2d1c3e7896d88b614ca3e7c11f168622aa3e6c1b3067236223c6c11f099e1e342948b73013e1394665478d8a223ec227bc1c10162006447387df00e2047c0438be480ab12ec00c8bf300aa2ad44b68aae80ab0dac00c8bf30f9a01545a380b124d246740ac8cd10f9e1e3202ac01917e61f340d08055099e13dc4ce8809825e22623e6c36b00322024934919d02b225b43c6c0b111ce1f7c3c68cd10f9a2642404c019101225b6267896b8dae218e3ff8532901306844048979268e265a404c1a126022a1a27bcb63151912ee25d801909ee48f494e88630a6513de00c848505820454228907c89770064404449d86ba4ae2170c12f09390b063b582c126821a242f291ad09ee13c41b685f30b3219cc5eb92b9097616941ae800905c120262f9811f17e614a43b484e509aa37146d784230a650aa615492888c27262c153896c85671c648d6934109e2203c33b86890de6184c01641d9825e04b4447408f8a4a0e5c6a490b31b8e06341b582b31676023c0ec45f5858a17d4352909b269a16c43858ba68f570de43d5480188b22bc23f7c9f11fbe28e2376c3930dd91f5e5898019103e2bca3e7c12f025a26723d5c3330f551bee0ce859b0205) (ReplayFast.packedGroup 6 0x256c0cb836915620e2c4e0874b151214841bd812b24460c0a1b4c19706d22ac22c9cad3016a1a6c8118b4e832f2bd450c8197066e158c1a392068a2b0dd4393448f86ee29921c8c5930d9d065e0cb8391091e270406485152476256a247c391032e27042478515a53e0a9c97f839d0dfe4a2a247c48f1fce14343ca8a5a891f25a430d89010a2a25821c8c399000206b40cb83910dea489c3858b87032e0a9c247470b8d660e4237ad1e912010e460cb83990002142c15386f507222e1c2fb848f031a149456980b521661a6c0c381392045123e5e9899887231bd40cb83990002142c1538391176226244e3837304161a9484d83410c0211fc13081c7063a0d545ea86e30d06164c3a6848e8deb065c153892512020dcc6a08bd31265065e0cb8375054e2bdc37f83a28c3724942ba8968832f0dd41538197174a0e720cbc3750732000437a861b024e46fc28681968c370c9c1c8850b0d4a186a37ac3750e15186e948874e835b0e542fb861b035a0d5437a81ab043200b237ac689209d186e2af861b0de91d3e1c886a517aa1f0c84d874f0dc51e562ba8af68def132c0b6456386761c2a245c1790002004c9a08683091515262a492388917122c3b188531511122e5668aef079a11fc264848a83bf214c54b41798f2a1bdc00087c900261e744f68a2702f225ec0cd8729024e287c34881ca82f327b419482d50f92289c94f8bd302f2287c27088530d0649642a582e9024e02dc0ef8ee90d1a41ac40c86cd21b61b7432a85628f3b000437b87950f924a7c08e479580021bdc0098a19034e00543c6cbb902391bde37b8a5a8efb0b548d186e91d451bde37b8a188e2f0a4c93646f786e60472000c00115b9184615a82110c21000655880010c322bd20a4c14909c20622376c6ff202d19de19a90168c330ab437f8377074500060008ab08c230054376460b80f60082000caf50c322bdc0008473872a1842000c013000211ca1dbc4bf10320edc371412586da06340924473970e1df2000c36d07220d043528bd52136427434486e30bd6182c2c98001063a0c843d882db02ee0284239810d047e3aaa30ccaf50e2e18641cf8af68c331c5c0098af724561c3c3a589c08c231844278921d0dee186433b477d94b62a2414d8bd28e972bbc5b18a888e2f28649008a5a8e1f46fc352909b068213e4278861b0c321a7c016868b16821b72385c2a70739172e09a892e853b147c859839702d247a475c407f8dfe24ea009c07f12b64734009420992be24bc34889588027004c4ad807f053a0aec1b5916b2302420c341832704124b6c484429d92a21c5c385829d056223cc38788f485631424158429d853a2c942ec85cb120e029c43e45cb8b96440c43d47178c520b148dc80890d9245aa387cb250bb2172e10585ca8e17470459289171252222c2ec820b051e47fa2e5c28b23fd15061558bd2813b0284125401392b601fc8e6895b00fe004c04e893a875b0eb41f0409d921e027422ec377023905e616a870e813b2d844af401392b601fc0098951124224ec487828d04160dcc04e845d12bd02764a885411216246c440809d051e05e22a0c541120e21f45ff809d02f302c40bc454186261504479887b01720354058829d1971150614680b1053a05e666b877d2435004e4ad807f05ee256c03f801312a205e447c88f3120a23d44b7820b051a11720bcc1791236241c276c375023905e60bc893a85cf1a443a5417985260dfc93640138a1211c40b485412336131400988fb125a2d8c4a94013802623e447988f511ee0dc4146817880271c5c009892b16c624f2009c2e7051a1e3400942e786fe1e540bcc20b02f20e740eb84ed05ce123a22ec6d702f109de10581b303af027c1144179813e0b8c1ce407f92b601fc0eb836b0a1246748cd893512c605e45b1890283af075c8cb91c10a12117413b891f12ae220c88182b111f509de22e81d7232e47041b58509233a466c0bc85cb04ee11741b5919d0a12466c0bc85cb03ae465c8e080d51242180c43b86231a71172e0ac811f10f2355213bc905013609da22ec1d7232e45ac8e082bf0112188c38586c7062f0c5c31d92c6862f38c43268e7c83af2574592916b0b0e17fc2e593132382117408f81d7123e255c3018d7e83af047c1b5919d03ae0c5c48382e11ad911768b58b250b0e46640df811f016211744868b8d110511768cc80b1053a2e22158d19b02f101fe03f895d12760ac422e890d123e1e744ab8169125a0ca422c479d8dfe3f7a22ec45d121d1c5e48c8b63124511761588317a4022482158c93b12a20c5c425890f0562176c22e816923fe0d2457d839c862f464442586ff0e2e0a9c479891702d248ac1ca890912220c5c8b747178dfe464438b88f3122e05a4915879592121e365b189108e2f46442ed878d0e2e05a48ff908b1b151e361ba884c85630a9c158887a80ff257403f8950875b1ef41d6471791f21bfc482442d84220e343fa407f80fe1c5c1b685090dc61b842c383d30e1610b41e6862312420e94729471780fe1c5a3a0c1e51ad91c5e38b836d0a121b8c370858707a646bc59986c50e8208fc3b3c08721311d06413842d079a38943268e4e8e2f0844284836306da1b8c3708587056a4334413842d079a389431d864d1ca61694727470b8c463a2c343c3a5124119fe20e905a8ad7)) (q (ReplayFast.packedGroup 6 0x48e491f83ff07421fbc193851123be2c5434684c50ebe06241dcc07d077d066e7b08063027f1ee419a83a081930ffc5198fdf13d50056436819b027204fc394801501920ee425d82fb1ec20ffc54344bb803e028c08284510a6d0bee25d8ab50a620bec4fb880b0dae29b46008a3c8a631ca455744bb89761b5c23f84c70a1e14c43b98aa48977143c55687a715450ef60d984ba85b7143c557406385b611bc2f8857d1fce0ef4031457d85b61bd43778a6d0afa2aba37aca7513fe1bc619592e28ddf48dc1a98bc685b7120451e8ab50702276c3774063977a028c16d838f00c51bae26389c8849b02bc1264649913e131c2b788e68b6b026c04c89748ae3436c2da90b689d7144c4b343b9833604fc09c83b909f60054064839300fa096c2b884ea8c3714e43fe8b7d11bd181e33286de8a57026c295460592ca1c0449e45fd826e1c0c49d45df8a1e1f8a2dac5b5097d177675f8280803741b48b8801a8b933f6430e45b1855a0a8c44f459380de238a2b5d2bb0ad64acc3ba931e803f144400f458f87ee3e6a2bbccad184a126464840e98a5211ec0748e6e85df40ec3bd82ef1e7d13ae27591ea8a9b211c46442d7967a0b5c44145219d7a148431886371f8514867e586431f89145e49a86fd126d139e2ac85550d6d12764438884891f04dc4ac448ba5fa0062244d147005911a603e860a88bb271430189c284bf082c145825e88b3116414d828d12f911664d4829112e1111626990ba87a3139c1e84441915e1c0445d442d8932009a175c525031a0baa1e1c9b91d4d0eee084912f1db50ece22d83698a1e0b0217dd23f155d0bae285859285b34b0422042d788ca116c4aa42c1898e14ca11bc0370062040a05dc5190dae0dfc105835124b2152c16982d905ae049c18f868d0de2181c3028259017508d60c5858f0da908be43381e9040633f20efc37524d907362378b7e838747b48bd866a837707c469f418786aa44720afc009000a057a0adc0f91b8d05366bc8d5502ca30120a4cc9f1f260fe46474145800e00145a6413b836625ea015c00708d1000601592cf0001030e2fe82fb08de453c89f40018056030c15f87830056030c15f8399000205848c0811f101e121409d82b302b60b040ac88710ed217cc314836d043a356c6b48d651abe1c242bb87570e7e177c2a685c9084e359c65f92b90d6a3e8411b80fd0eba355a09dc161023e460454487850c462bdc09d8bdf131104ee5ef89cd0c060a5c6cf40c3800200ac0a28211056a030c2f28473157e04ec0e68a7102920f0c1c9860104fa485c0a68ab682932f7c4d3413b816e03242a589a6818700ac0a285e5000200ac0a2847301860ad41088161027606341e180c90726013413e814d0eee066a09dc149066205841b68187101e047c866813b06d235cc324802703761bfc3759061139906ee4e781df0256122444c4187a53e4aaa0a4d29f152a052454b40c380560ad4108836d039a0e3406180c7088a10b481e80a1004206ec1238033039e40442d2801a828b2ac40008337028a05841a2813a828b00040b0802b028a4d0408f8769030e2aa454f84d7079a36bc36483391b49061e0a2802b00020b0c0b0811f26821d1c2f9836d066e090409d86c7257219ac10a86270b623b520a2cab1028a000457a837702931bfc9554145828a052455f8d41134d052600081871a8227340a4898883730dcc393418780022994580814986e60a6c39341459562000457b86b301c62bba09dc161045d000601592cf00560004161836d027612741d9413b9562122c56e40d3828a04ec050400180564b3c00040bda2ae070c03e818a800300ac0098761000100ae50c802b01a621a40a480bd0a1617c40d38bc70dba0d541a9868300c649fc54482d503660baa031c34100c50526015814901a621a422e8ab0829300ac0698869017a142c2f886dd0d0605240bc81df157d05e628585f10dba1a245e383530bee1c640c391250059052601580d310d21d1c3c68abe817b00ac06988691562034c015886902c205e205dc20b23fe075c2a585dd037202f405d855281a7286401580d302924bf49a380128293052454440d3956200ac0a48235002624cc28585f101a61b721b4c87102b23552181c5e70bda02ac39d8206846b0cdc1a2822f823e35c20a4c02b03422ac40a48a18834f0af428585f108de17dc28b86dc829300ac0a481a7045e0cdc0158149057a047c14f81b30606361c0e291ed212e45ec8978d951b3a33146cd8c0b084e1024563422f88ba25a20a4cab1029200ac3a3822f066e08d2181c50b0be211bc36e8673023e1b1c6c94235853e00ac3a3872708b2123a117c92512d20e0408e4197851a49b20a4c9dd06e61c5a04bc5d9012d00ae0158af4811f0d040a4402b9432065c015886d06d100ae0cb818d06d20dac1c4808f0776142c8ce901f24120ec48cc86e125c22ccc31186bd00563d2c3af823522b900ae015896914ca2a5c1178afc811f065c1b49199011e188c30d811f0a4235fa047c56f011d065e50c8303032e2ac41b58343233a4b84544832b201d0c0e1818a188c3729949008aea86070da418182b906d6047c9708b848607186c1b4836b06064b84311802b8a4200aa30dc30315ed14863018a5a8607286418181971562142c778868312b60bc619c81b305e10da60cb8ab08607) (ReplayFast.packedGroup 6 0x1041cf81c10a1e12440d6870f08250106020836b233a0104263836b078e010404b812507721bf40e0851705222d8c4824291925212141d2891704160a448d143b980820dac1dc84cf078f04dc2858b6d17150ee60e0809712b904960929179008104960208097023e0dac0928b3b0f0a0afc97083b9078e133c09b850b166635e21e3d34512110ee604b832705aa0ee45b1845305d1049602080970922106204bc041241601048d882bf024a025c43686fd0a1e0f1c5b18a7b08be21ba1e3c99d0de225fa04bc041241601040e091b105120afc436853905de025c1c8c20b099a1a0c98181b320410bbe4be86f1133504fe195877c824b3c14020409796c627ba020c0970e061bf455a8391012e1c0c0208a3d12764d2c4d140418722025c0e0849115a61a8405a87030a5217f485e850b0082047c36e86bb0d72371431f8dc2812f0e440e080970e0204942c98a6711c64b3c1b98b27171d049609f8d410a5a04944938b0f131504962878125259e0bbc9a5895c85df14b448183a10e4d049609b8124827f0f1c09f92cf0a6d04fe09b813f05dd0f1e2878ad3016a1a8426384cd0d0614cc85e86dd0a1604dc1e343b9899e202204bc3910382143c4a08a43099e04dc299934b259e202422889a913fa29cc1058d4115821b5c1c083510a1611fc766848d09de1a0c17283cb082e1b7404b844687230e440e0891d07fd0e461c883ff0e0607042878491077214dc967841388261bac4dd84e90a6514e64c58b63146d14de209852d13360e845e9441396c62a2a1ffc4130dfa2ad41ff8391a1360d048df86a509e213ac1c843ff87fe148e4d18b6314d90ffe0c983fe894f0d54977439187221b72087c15f021d104e55981c18a1e070415984a708a20b020e0c41324d2104c43481c103424bf409b852316c6242449689190a5706cc145820b03ad148e47b845305aa0cac1744453836623ca227c4ab225e15aa209c523089e104c38084c70a1e14cc568845315c1104e20985238a1617c436e84eb8d0613362638b8a894f1794126448386ae2e42227c7c9056605e43a3844f0826131c9a18b6314fa27a451880dd08fe108c246444f82f2143c1dc84c70a5614ca209c50f14be0b021ffc9a307732b4c859868d024e2c1a1d3d11920660196032810285df240c02a89ba84f7162c49d413f96c624d2092c3c704f62572050c00d0ec2003405092cf001a0acc09240a1801a04fc15a8211074e04fc050800d0bca02bc7f9413f814204fc0068ff308a202bc126c36d058617cc2cc9341101e19cc25392790b821f02050c13f0141066e4ed8ab48143028400682c3024b14a412640a1801a028430889a3001a028410883a7024a0284006861108e626d44e284e92459049605085e5001902860cd80a1024a268c4c289c306e6104a050c0a113460284275819b130a27142ba89c2814300340cd80a1003e188c745826507fe0be2050c4e10a9248e405084830771066e00682b3001a030c1774139901629141bc8a74818b2a6c2668aae814313842a492372472148c09c84f309fe120c1a9835d018a066c05092d885df17bc29b89a3001a46b4278844f001a4d0434485f3101e095435a8215005a17041774537801a17cc3b491ad09e214e429b844f80fa09541ae8213089d14e6275857c8a6f38d47438e57188214dc21184030526291a29bc5370a7214442038ad08bdf00348d684f10ec63f9c2ef857d8a6e14ae4da84531359018e031898c84b7276c51e414386de25bc91b87b88273050c0c140c1858606a46e390b3018a03042f7813904b602844024125824a0032289c0db0a5513f61c69220824b0acc0924461a5d2207216bc2d70025097e1bc825e839b030c0e643c79092004a026c18d0099081e34e820680df05840374055883e015209bc161026d0bee06d883a85c70e343c9427b8e0614da12ac36d257104fe967800c81d30d0c0c4401596e6228c2308a00801b0054171857d01d2003497e851304aa04fc17d827b1419095600a82e30afa00340749095098e4bf405883990ade09541e3413f827e14da1e3c64921290bee45084d321290b8e00a82fa84634bf41e383d2802b003400a857d0686186c11884d3098e0dac97e908301620b8c27e856f0cee144c3fe85368cef26cc13d89aa89fb131c12a42e38afa02c400a800d0686206c4738b17116215bc59f8d0d04160dfc46e84fd05c508c626984c711ae19dc2b782311a062b3a118c9b31362144411846778e7a3fcc4d7461b81d215f400692fd0c35184e3099041044a3e02309cec51a3a3cca305d183225e062a074c0e90afb00341a1836b233a47d49708e471c1e07840fc8bd88a9b14c44c745358dae234a298c1b306564ad220dc41b0c16041225dc45d130911660c4810f821e048a1ffc4cd0a690bee00a8976801b003417d84d315350bee00682fa877f0cd499e400d801a0cd492a400d802a00344bb43a188b2184a17dc015212a268a0cdc123031e1d4a09fc8ab08b62852064cb4711c9018e5228b2314c5005600a91e900c5005600a813e80c70054031819b0a223d8429a853709a60324591854c833704fc5918ab4827f3d84064c86d00ad018e33b800d1439005600a886d073e2ec49138f6101922aba00ac01500c604fc43682fa827f3d841d0813e80c70054436819b00c60e8691b836f0286))) (q (q (ReplayFast.packedGroup 6 0x25c239801b035a02bc294847911aa02c407a8ad3016a1a6c0d58a0701e204745df8e28823b19344a2809b1a2503c60788cde81eb007c060809708e6006c0d6922b00ae02bc294847911aa02c466f80f10bfa1c3c2da8b630a2503c604d8aaa815f006c42d40978036030407a91e900ae350407880af0e06007c08e809714b903d607880af0182007c381801b0a52035434980f5259e235496240f58e061a4c00d80d5059a168469540f18036007c42880af8182007c078801b01ea47a402b80af023b02d45b585d115a61a8485e91e90a4a063428582eb0dba416c16c40f5803614a4559846501aa20ac17d8479259e0b341548d2a81e3030400d88cc818b124c01340c1803e006c0608115259e0312060c52900360dac2b7801f018206b446a847925c2380c1b4879a818b23541b440c18036007c1b582cb21c1028e232845b1375007e05186170146006c1b592fd0e8e15bc3e482b30bbe4384144801f018216d406287ad0f9603c2062c4c70189030644686f1111d007e2ef80c1003e1f2c603819906f628ca00fcb4b003d030606088e6818b1f6c29940c196c6230a051c0a3018102be24880ae8183006c0928179015f1fc416d80c4814702bc58880a3003622d400d80af05662c443a380a31062230c39c88a4815f028c00d81250e8e015c4618b631129028e00d812500ae05e43a382b30f92025c25e8a3113b20ca458c40978a1e025c53e84c712d9025e14c871a80ab0cd4155839c80830cd499f401f96c628c200dc01f06d6010402a80190a161b8496785f72332025c04486c70d920c3400d4097803e45e48cc836b0082015400c850b0dc24b3c2fb81bf0016025c1d8838901461b1484c8b6f1591028e3538bdd0da628942d484bf21520f9a04bc01f23320dac02080550032142c37092cf0bee06fc36386c9061a20f408080af173614bc70281e51ce1015600f836b008246c41a18b1d09c20cf48cc82bf06ba182c5ee805500161a9c36985a920d604f40a380a3144a01f408080f50835015600f8041236246641b5833d09c22f741a182bf0c16015404b40af9c2e14bc70c4097944a0404057847c80ab007c02088690915010602a801f0082025c1b5811d018201bc28586e10d064b3c178860e823b007c0208055012e0dac8d88343067a0afc970860f036637f4195834e8183259437e8962812f015400f804125fa01bc434895880ab007c020856f012e01541b58419035a0f1496790550a1a176452c9179018224444bc906113d50306145820b036608aa04bc01f0ade010424780559e0a007e060801f123a015414283530d660304381801f012e142c370868310a62a2a04bc05501821c0c00f922b23d214b400c84e1012e049c8de89c28183007c42b80550d6647a414283530182006428586e10d0604dc47c8861131d030602a84e1012e049c142836f23d246f44d14097850a0d6c10383530d4615a41db88190d161b8202ac041003e1ab4060401f803e17940d380550e02025c5708a1d01870a7c08e81b30692075a02ac01f0082069c02a801f0bca069c04b80c10902297c061886f13e5030e3b184e1057a030c8bd81bd03860014926844f0de229a2061c6f114d220e40d984d30185015600c805481873ac492791550c25007e04b801f0262006406181330e0204e44f0892919420cdc34182ed068e047209cc13306e61c0400f81310032025c5e38ca10d060a4c09c813f0e4e077c48241398e4e217a099c01f02620064061813313a6328408f9169268904ce098801f0032030c4fb80410262007c00c80c3027232848b4811f1ad617c46be86ab004e18a417981430dd20e041058133038e088c13041338262007c09c8019178e3284061916906a60d54355831d0d9204ca0a1c5510e0e1d643a4413f86aa1aac0a98be1030e1b241864139803e04c400c81391456246c65082d5065a351209cc0970272007c09880190186328408f868322d20d1409f86d7028624ac3e689e282870b541a8820b10c2242a09fca7510c2250a098c01f02620b0c270813e8263025c00f8d0102621c04978871713c228e419492968263007c2708131058604fe9a085f3235a203c34484f309e2095410a802d0e761704414866a8263007c680813119421a0c27081cd0266278c16a832b05d904ce23781b30fc2380a098c01f1a02065c0a1801f1a02025c09c813f13fe25c44f187d50dae0b548de81c906560d44099813105d20bb4180820d041e06dc0da86850d1e154a09fc097003e3404105852b155a29ac145813e8287007c6808143032f274c3788a2a828748e44fb80b704be29b200fc041012e007c0618ca10d06050c30281970e021ee45318b271445065e17889f88287010400f809701860304380814314c6065c511401f8082025c060870100de18140a1811d1446093400f845110de2b5a04bc7c90082025c0bc8125091d015649e8055154d04de212893a812f010404b82b30e8e049455787d114b2285c39c8a86824b0f04142835b06a6081c18187fb10b903060208aae812f01048f480c11a822b4c859868d024e2abc38681cb023a27aa020c0412332025c092870310a904960e0809711362aca062c0c50a65007627c801c812f01048cc8097008204940d685fc824b025c02081c1035a04dc4ae409780821d44020839f012e1c0c3878522812f) (ReplayFast.packedGroup 6 0x2bc35481cf0b4a13f20a1d2190c461a0c2718ad109b6040407b8139062e0d841ae86c70d7216ac18e80d710a628e205ec0bd15a104fe1b6876904220ad4371813918a104f63118e791cca3a2c5658e5681a7138c28485470f0e486437f80d3026e25da09dd1772066446433d40d38dfe0db43b486e301a6084415a83ad026e04e462889ac827303f468341379cf2399424a925881a71bfc3118e791d16132413240bd899239e205dc4e323f2138c90c80bd14522bb405d8ad8817b486450d8787243202f44e182e7151502f6284836d06c6157c27191d3101e0ddc1a080ad015e16ac05e832121fe034c123828924d902ee3b480ba82670a7c957411d8be232842608415177903ae6328f0901d633fa08ac00d036627ea060c0c101eb00345ca40f3801a04ea078c00d13f60a8446740cd801a2b3205cc00d1482269c54f8aa90172115c33e40c1801a233c453828d116d02ee1e684c91c9902ce0068a18814f00345444097801a025a051c00d0172296a050c00d14b5013e006804e812f06cc4f6406f801a23a200fcab1001b003400f40638726053c0e79007019a0c9200acb330641003600a80a10019007e08f80151b0900360068115002a3d8200dd2cf0595005600a86fd0e06006c00f8ab4802b018c3808015003e006c42b4063802a007c57c401b80de025c00d84d50d29006e0318015003e006c0518245022a4b3c05d84c705ae14ca051c015003e200a04bc06f01320a8404b406f86d6018c00f80a300de4b3c28580b30dc21a0c17840a3802a007c00d88890dfa222a031d26700c5025e0d980a7045217641a692ad2605018e04b8399002a007c00d886d01e2018c05186d70a221bf4079897d1376030408a40f3980e0f4407989de814703d4051897f048a04545f982c081eb301c1e889e101e70da408a4063802a007c07980a306d2205c0318b55137903ce00a801b180e03cc37e834b0a9503ce00d801507a2007c53389bf161903c6436834306d6005400f801b259e002c82a85f70a1617a4370868301e2133430784e10e761b4c1658d010b520ebc25f836f024e46f417786fd12fd03c61b5850b0dc21a0c82a85d9012e46a4078844509a6224a078c015003e293437e8a4a8167005400f801b1151025e00d801f002a23b437e88ea802b007c00a809701e203cc07a80b300dd03d62f280f481e703c400f80f30e0202cc03780c312ad02ce079870101e2005400f85f1194217dc34186890166086401685c10cd211442fc811c81e703c404b827b012e007c24080f1002a17c465085f70d1202cc10c802d0b8219a4228887281e300542f2801f012e03c407989f681e304cc00f809701e204dc04c801b002a1794058852908ea337a09bc01b112104ce00f80970036201a078c015012e007c00d85f120aa32842fb835506a60d5c34186890166086401685c10cd619a4144845101e204c408e84c502661c0426380571fba02dc143906303a215c45b4854c82674b9c04c871b246629ea098c341015a2d7a08ec8930a6503c600f801b106a21bc464870111b902ee287851112c9025e93480148033454c24b8c1b1bc207c46ed40158036025c00f8015023a1c0497480bb003224a403783370e4e32841a38d44803302ec08e8701003e005497480190e3628e400d80f11a02295c1d9805681e30474380801f003202ec00d8ca10d06214c26680f11471047600c80bb147903d64858701122d03ce3808a1c8177006400a80bb0e021444079844513e503ce00a828f00360064079811f058e35ba079c0bb0e0200644fb820b002a0a3c05d83810e021b5c04c835105aa08a41728019003629b426680f08177007c05d8a1c81e3340402b40bb802a007c00c846101322caa00cc77100324bf400d80b106d6005497080bb1692089c4ec40bb8f8e275a00cc01b0032025e9a084eb0229006600f92fd002a02ec00c806f012e2d1448b811d1221025e04b890c81774bf400a886d01e216d414a80bb08b603cc13b807512e503c6603801481770ef44ba409781320ef200ac01f017601bc00a813101ea03c400d81330dae1c0428888cb0182015c08a8d011642025c10592bc8267007c00a80bb026201bc07a80f10036234c26c813300ae0454680929b17a6025a099c01b003e239428784c708fe1334299848d0d06108c9a08b2111ca03744694131803e01bc00d886d0032220c44588e7023b1b5c28880c1898e218a05dc015003e006c97e8ca1259e03c43418b21099a082c02b80bb247e025a05dc8530a6a4af2057c341015a1b4a00ac01f015e01bc00a80f501e2006c5f180bb00ae04546808b210182025a07ac01b11021c0444540f180361102060c0b10416030495e80c9165902ee00f801b098e11fc1b487f30dae1c0427784211195005600d8895003e02bc037801b002a21f400c837f22f221e48de4015803622d400d801511ce045468080bb01831b5c46192bd0416229205dc01b003e22ac37888c6802b02bc00d801f17c6005405d8b5d16c622fa05dcb631181005600d801f17c602bc060876b23020a24078876b070a0d0c05d801506d102ee10580bb034a075a078c01b0722228a060c8e516ba2372057c01b003e4bf440340978036231c38088bc803f030400f801b0a52025c23981ad0162235423c80af01e21c0c66f809b0132284a078c01f0182)) (q (ReplayFast.packedGroup 6 0x370c1f68db084670fe4119428f87a6493c329426386a2209431786351fa508fe0b284111ac508ee798872d1e3d08ce1f78dae83973d247a983f118f106de0db81cb0702070a0dbc37706e606da102d1ed102107c61478261052609da0ddd331040d05ce0b98c031a8e078c6a1417382e62ff40f28bfa82e707f40dd415b820a0fd465341499c063bd41318c58820b02a405e840b07e6324a05ec40f081a163a034c069064a05cc2d940a982923e4c20883fb1f2901e600080790c02041405a810500f202a416182b5057e0a2412d833b073a0dcc05e4105856a0b0c0548079020a12ec15f825b12de056c3b4854702020994284836d02ce1b8c26d85a9047e1ccc41e415b89ba2c3c17c410580f2180418386a102cd01e61d7849b0ed20b0c15a80791ca6392c5d481011f4230c47278b7903fa08140f88dff1c6e08cc70a4079875e486c187846d075e056c15a82c3175243740808fa1020a02a407f807907660afc144837e846708cc11d830523950dfe4d6837f0a2a28ea1bfc37f0e4e2a6a1d9c4091046101458590c50b5e30dc76c85d1005901e67d08ce300f20ecc41140799f422b0c2138e7b047e01e441e43b384f23b046bd430f875e14741618e6b020203fc2368c3d19ce0c3c2048e7d03b61bca187cac3084e3a0c11f8e0b03c607f470e830f1cf90ebe15a82c30c460414435439189e644da054c105001a11b428380a907220d3422341df83be23f21d2c3e3215a0d6a1c8c105072220dc006439fa4ca3d746a88f548723041400682b5072211b40548145a0e605141ec4391820a00342368507015217ec764436f86a62f221adc35b101a1d9441743699bee37d41f58df0869719d409589b686670cec1998a6a820b041416182bf1566041406982c3027d041608280008693146c25c84f323350c0e81a914b0cf5066e2c685a2820b0414069c509236a034a082c2b506920d8c181810506960afc2de8aa5056a0afc51e82b506920d8c181810506960b0c15f83cd165e066c3118e53209a39f21a5c30306c60b0c15a82bf135a2a6c1ba8b2f04ca2b4437f91fa820b11b405488450696041401591d486c7138c000435b901a0d6c20183eb19250d6e64383f71ecd0d467eb8fd50c823f0212dc25b033629121a7c54700010d3627a8eb28697141c939859e86931dbc000409580f601f407e80f7012a11a21a3c3710a810ca619482d523de1c6a186c51b09be1a62184c8db14960a6455043038f0e0002180c60315190bf617e930918d90bf6992840707f63c3a179d2d705e63c7c2088f2085e70fec1fe8f3085e342cc6e383972322147c0c685090612486c597908f08da2b4c5b587dd095a49243bf91f085df033405e82f106e60a6c41b82ef0e4e0032178c0cd047a2a6a177c787019908f61c486090a3e407c07c823c817b02f48db919114b102f60c982ef106e02f2177c787083e0034265847f232229241e6848c85d7138c36a42e781660b9c175897d05de058408f8d7909ae2822177c4c509ba28840968b6302da27bc19b917913f90bae175897305de131426e897908fe2e2c3418ca1091a0f344ba42ef85d605848e18547111a11ac05885b517110bae0b0811f05d60bc40b482f31af2137417782fb94160bf450242f389ae280a175c12b20c2226428682ea85e305844f284d71af213740ac857913d50bbe19c933685cf02cc28f82e705d7131434c42e785ce0bac177851f0a120ac42a282f105f60cdc17942fb913e11c44fe42f38562142428f81611ae21b2c3648b331af6444c1a9834523da067c6b5830b0e810bc60b080db010e2192177c0010d2a081a175c161023d0b9e0b0811f1af106a6569869b016a16b43e281a88143028415d804f01420ae403742e59ae21e4461742dba05a172216cc12d025e266a16bc2d5256103be07788ad0c7a193c7e841e99d3207a462541f59c6207d473e820304020b5c61e41f59c6207d461e913b1c1607cc16bce43262235fa0face3103ea382c2c291ab1afd0b063288e8a856708040f981ff1c9e37fc89d8c30802739c424a8e5c801b0034009404b801a012a154c00d10e10a7e006927e8523003494f428f801a4342146c00d170d0a2e006891284f700344624277801a22da130c00d119d097e00688e0849b00343824245801a28d2115c00d14e108a60068a96844f00344cc4223801a269a10cc00d112d0856006893e841f0034554420d801a24ca105c00d1295081e00688a683af00344f641d1801a28420e6c00d13f5072e0068a40838f00344ad41c3801a2afa0e0c00d15d506f600688ee836f003453241b5801a289a0a7c00d11b1032e065814e835736b46df83ef1b71069e34883331bd5066619d83331179065e14b829311a1050e0a1814682cf14241b14147872a45ba0a1c7b7243d04fe0068af4827b13245c5413781a60006006800081a7138c59784e3243202ec3c3854708a211b409d80d315f22b842ed842f15a1034e271854708da11440698137136a176c21789ac826f1bfc09b816715b5034e90c84ed138502f65279191136902ee05d8af324322bc437f8a1709c614242a3813b2432203c1b18769027a0ad409f8147202e0ca453c40bb89c602ec09d80d3017a287427185090a8e04ec3c3880f06da474c1b187690dc6050c10882b50272051c4e284db16c629ea0a3c55f0682) (ReplayFast.packedGroup 6 0xd5c2eb84fb037e150c27186c90ecd02e60a08cc080e3025c03080290b86199c2e0802d22f20b1c03885cd0a12444c2eb86c52235025e344869f09e61b72038d17b00de02c4038406180524604337866b00c245ec05c80df0002025a06fc5c10b8600a46508bc70d120d5c24440b9805219ac2e085c30a12444c37186890d8a0d5c01685d7016713ec2a14097816201bc078809680c3473496780b2805318a40148001003e1d1c03085c10cba460406f80b90bca09542e9862681bf01843148029003e32845e386c701be030636286b906aa0d4c08340b980de03c48bd80b1012f02640778ced0682045419a8cfe80c318a4014801f22f218a4014801f01e60d0406080970ce6055400080b9058e037c139827119421b7c1aa9089063605dc03040b98c5200a400f80f30002030403780970ce60a243a385e5259e46b43b481b709e23f9c06a926d017103ce0aa811f01e64d0496786c9001a0ce46b840f38052030404b86730002056c97e80f2818305ac3148029003e19648c085ed0bce02b42f985f100020d04367868901be01bc05880990ef203046828cf703de33fa0b5c0290be617c40adc00101dd055604b86290052007c00081550c420d0436a86d30b66033405485e3215e08ca0aac06f023e021c07a8075182a304c2058c1681eb021c0378865041503ce65080df058d033e06883e68053025c2a380290caa1b14889402989c6131404b822d239a00a4650911322d6003408f85ed0bce47b486280cf01e60bdc061812702b202b4367832702d903ce0a080b1010e2f9466681fd1985030e271800d098a473417b80f30186358c6ab81fd02d5030e06189910e8e04b417d84ed1539030e4cf80c312e5033e27180291942444c9278097023e00ee0d5803b1b7a0fac6d8403b87ea10046d54029812e08b4271868b01be00a401d85090cb21b8c59290c5239a0b1c17b80cf01f615141ad811d07a5033e0df82c709c6047c86286bb028a0d6c0aa80cf089244540c3800d06a206aa01dc5090cb203d431283d300763b2207ac5090cb242c408f800d164a473416382f71afa03cc6bb84231ae503ce54c89ab01c62b12014c0970d121a2c36491cd005215cc1dd40cf81a20e9204bc6290cb6033c34580f3003e11ac23891cd19e60f4c0a0809709ba138c86280871041025e32b862901e6007c2358471239a33cc0a08509019e1a2c1e98b2501be196c32f815b012d03ce06786890d16037c32b865b0cbe4604079850908d611c48e686e319e60f4c1aa835306b205040ad80f5012f2f0404b40f589ba03d20add19b21890506149925a812f025c3f6823a827b021c05e40f58a761aec364831d063e15cc2e8905a81e71d1c32f9181019e1a2434580df0d06196c00080b3259e2f1c28580c106aa0d4c1ac80f301ea1aec18e831f0ae641e42e885050946149c0a084e481eb1b4c3558057027a0332079c3410481033e32b80ce81df02c403780991711037e3458428819f328488980b3800211d2053c5c10d5218540e785b880ab0dd402a40a38d16444a050c263115a03bc32586451e71025e1ed823b07da0fe478a407180e202646694071836602ca030c0b1238a081c13084ed043101060588cc0807342cc0308dc6803f04fc0388125003e003497e821500720a94967828a8073003497e82150e36083200fc125027e028c04b91bb024a036c09f80a3012e007c2f281f0803f04fc09280a3012e00e415b801f04560104122401f868e007a01cc13f024a028c06d8097007217cc1b6824b0e42036c9a08a8113720ed423a80de80730a7c2f9836d107e00e4067824903aa084c9528c4526821b1c5da403986da00e454040978166025c06d82a10325025e14480db012e0b1c3e4829f0142097c107829124d9028605381cc812f026406d80b106d60aec05092e119a603cc04b8cd481e71e2c901832f01e5025e0e48096814704fc09292fd01b60a7c05192cf02f203c4053c2910739028e97e822b05aa0a7c17492cf0229026606d809880e304fc05180a7000201c410c800102c20c4c0de86d704c209ec1b8833105aa0ca40dd82ec80e303d405380a3027e01c409f815b032a089c393829116220a320cac15b066e49420adc22b022a0b5a038c1610002056c115832d068a01c20adc15b056e0a34393415b82c2090207ac0a7014604fc07a81950532056c10f41958456056e998886081eb04fc07a819505aa075c11181cd1622056c0e141d7854a0b9a0e8c09306cd065611582a503ad03c615580f0832702c466b8099813602640e840a7827e064c9a0868310c2029a0c9c0b3000204fc97e8099016205845c44125800201ba051c13f05860004051851924d2418413d91030489028e934819302c2028c09582a9024a08a2051c19302c2028c13d81bd04ee0e2c14281c91dee05646e440a38146029c1bd81948587029c0b0811f065a13da10fc5e5048901c603882e482b70df416b86d7043d04163628668817b0b0c00640a98152041405e815b19210d461a8836908020fd46f643518f3604b4097899486970d2c33a8a7e864b088450d430f82b226446aa43058c721944322864b1c6238bc8808e2c8587047c0ae42bf8a12000215ac7f905be055a12fc0c3003d026604c809f04bd0a4e10e8099162d059665f816517c908ce1198dab1b7a10146dd42338466)))) (q (q (q (ReplayFast.packedGroup 6 0x157c030409787a6493c0514067805a00a41a180710c52005c00f850909c648648e6919b00ae04ec03391130d161af41e980970ad605d493288fe812f02c40a08ce1018a3372033c629003e4734058854724ee19948f680670282338c66981f719ad019e26488fe805318a400b801f0a1200b427191cd0f12466c2a3806722221b4c3f480290cca0eea014c629002e007c0168067243247340148b250cd60b1c3148017003e1424371835706a600b427180672222466c3c486d30fd248643c38029050e1cc483b81231765019e3148017003e00b427185090a8613ec2a380290b861704330850900cd01c631480170856007a033d1130dc61a241ab86ae8087318424b8c1c805b18a400b801f0a12010c038916b0d9200b48e692fd0d8e0ac4118919b010e056403340718086005c1a240699b6636d43748db680cf003408f806700d208fc60b8405181d01a66e18c15081236ba033c0b1001a047c0a0816519950186819800f00222f32029c14d0019010e0218629002e007c235850900c2014c03480670752047c006802d239a021c03183e3017101a63148017003e142401486610b82199c37183530905019e0218629002e007c016846b027901860218629002e007c59286650111014e030811f0c52005c00f851f031a010c235800d005a14248cd854300a6018c5ba8b8306a61b8c37085e70cfd018e6b889871aa9014e02983c3033901863148017003e010c235800d005a14248cd805702b2047c6b88d55066e17d2021c069001a00b43148017003e4734043806700860ce408f8096808700b43148017003e01848e680690162010c033811f00e2081428481a90562021c00680290b821b1435f866301561b8416f835705062f04031833901d501c63148017003e00a4082911280d300a42f880df0cd1019e3148017003e00a403340618c52005c00f8509005201842a2811d00cf0f4c92791352225018603380170c52007c1168159005a021c8e685090a8a047c08e800d00c2210c6b8833308ae0662033c629002e007c021822d005a4734592916b25fa47b4362808700c20d6c80d87d880c3047c058800d02b226440a08cbe808718a400b8547003d00b63148017003e11c42a38629002e007c284802d16660dac1a2402d8c52005c00f8471045a0bdc8e68509005200b43718bc70dc20a3c00686c50ce20af48f6811f061e00ec39991191d5500b63148017003e11c411682f7239a00a401686690ce217c492786d9057a0034367921323da3aac08f832300760c3a016c629002e007c1aa85c10d8a1afc88980ab0d0213e41344017805a17b42f380ad00c214240218069243201c400b85c10d8a1b2c05586e105ba0d4c18e831f00ce0ad200bc06100d2026490c8471045a010c0688071005a17cc8568127005219c415e84c523da17c400685ed0bce02b40b683270d9e005c3998eaa802f01840348471045a4864021809901a200a433882bd005a17b42f380ad0be61a2436c80ab0b72074c18a831102ae432c00b409980d2018490c811f00d200b40308471005219c415e85ed0bce02b42848071002a1ccc2f8924f007601a401685f300c211c403891ed045a06842f880c2802b061c00a407180d2470c030401786ce005c10d4069805a17b42f3806100e2029c2f885f30162010c0568747005201a404c833f058e018c06a8087151d026636984dd22f20262034c02d0bda179c030807100d2029e27180ae80d30e3403880610a1200b42f685e7015a030433282bb045a151c2a28099166613e41aa869f0156029c0e780692065030601685f100e217cc0308509005219c48cd9277010e0eb405c407180c2142401686610b8202ac34f84f90a89010e0308509005a17b42f380ad0be617c4014851f0f0e0bdc1c7811f0162010c33085c107be413429f80ab040a1b1436582df256e1f0c3708ba706ae0a0a021c02d0be201843c3811f05ee0ac42f9802900862f04163867124ee021c0588d9b198a36540388c0a80c7047c06440438182018417b802d0be217cc0588787023e0e3c28f85090bda179c0568029008619c493b820500c61b848c280ca80c7010c0c6802d0bda179c05680290d121b6405582e3042e018a021c02d0be647b403082f70be202c43c3811f071e147c28485ed0bce02b401486650a7e2ccc85a924f0086032c185826f0345032e1ab838f030e032c14340c981622f041638da31b3e368466286e90191030603082f7005a0ac42f685e7015a1b4c26e809980ae1b3c34186d3098a2e2a04bc0b1198e30346d48da500e310240a04061a2f2000401685f10be617b42f380ad0bb21d1c0148629016201bc04c802719ce33ac374824d036a07040e1875501ba153a016c02900c201c44078097235a13d45b3802d0b8219a496791cd08e901860308029057a000415f847122261b8c33486c7018101c604b8061005201c497e85f7178e037c1aa835306ae19a48a3846b005a01bc0838725023e03d403a8c0480e303bc3718509005201c423a866881df03c404b80f30d1600b4030835506a60dac36d810701de0b1c05381cf00d2466c819410782620b1a079c02900e219a4889847481e300a4038866900c203c430386dd06ae2162078c02900e219a4078850908e903c601480710cd211d401486e300e203c205cc11f0162208405c40f18aae) (ReplayFast.packedGroup 6 0x61e0c3812702ca39220c3ce5b023639320c1d1b5030313cc40c91891a1d05e627386bd22264c4c2ff85670d6d02ce27a80b282ef007c0bf91f882db3c5479081191e6103d678981271e1d02b601e80f5115d004e0098dd4803f0d04056801e8037101c00d416b8b7a006a0b3c40900350596202801a80eb01d400d415d88ae006a0adc46300350556201801a82a7100400d414f879e006a0a0c40d003504f6268801a8273132400d413187fa006a097c3fb0035049e1fc801a824b0fdc00d412387ea006a08ec3f10035046e1f7801a82330fb400d411787d6006a08ac41100350446207801a820f102c00d4105825e069a07ac295032d03ce134800081e312cc08b40ef847a0002075c907077e246a06fc55f0aaa00ac2ff40cfa382015a066c01b05fa4134179406fa36e013e000806f002e013a065c2c900f20b3a062c4d7003502f69048056817714f429d915081731754282407380e6006a052c66d014223aa048c4b1096e10da01ec2ab055e0a54521402b800200f401591b7223100ae000802b09c600f40488ec121a902461b682bf00561b843628001017211b41b6803d0122025600d8d7b1ae60fbc6ba402b817200f407b80fd000201e405280bd0056147c882838f0df500ae052803d017a2cc400080b9165e0db423680910056006c8e682bf00f2087406584fb0dc6031403d817b012a044409c80bb06ba084412d84670fee2a941e68f4f1e32079c77640c5823e029205ec001057e4852052c001236e000405c803d165e0db423680910056006c8e682bf00f2087437186e10a8613e405280bd02ea031410882390fee02ec12d8aa5079a3d3c78c81f31d6d031601e80b9057e0db43718079027102f603d807d02320312052c0a5000202e4236800d007a0afc1b686e10122006c84886c704650296000803d057e150c28f80ce812300d4058403d8122029400080b908da0db4066851f01ba00f422c80bc81bb062c0ae800c819b0afc0008543012303040528001017211b415f807906da14ec37186e10bb217ac01280910a0a419c83c848702260604031800c818346dc00040a5800202948e9403d80f200f40608236814b0afc00080b906da11b414780a5019a146c00d86c70ad640cc8bb813b00a73b0402940cd857e000405285428197000415f85428193060c02940a5857e0db459940918872107404881028057000405c846d057e01e41b6916b0112407c1ae8815018a00ac05291b1203e0e14158801b001a2ccc2a1851b02b2053408d80112066136a015c36d017200048b58079203e0d7406291990562091c081802b2285031603c80fd076a091a061ce6b079238a2042c00900220212053c0a70035030603c80a5206e00aa05cc00106da0afc05c8b330a8d02e600091e3259e003411691d3101e02e43628546817301e41e980b92036446476d40b982c2047c01dc03b003502de22a801a816344340cd83d6815f006c4168e56815b18a4055c04f024902a68a7824a814f072c63b8c7507ee3d1a03bc0770035028e054801a8133208400d4067a322000202ac35b003501362b5801a80530f3400dc0291536033415880cd003601341b58509023e46748cd830e809b251c00dc04d09c6478c8d8834300361b4436a86670b8d006e02684e32362015400d8079235e4b3c00dc01b00aa01348f191b10686019c236876c80cf45a42c085c50b562cd4512401ba4ce015402691e32362019c236801a80cf01541a1804d09c61b4c8f191b108ee4c1403c8189046a077441e4055809a478c8d88343243246ec235866722d205040588cd319c607ec66c404d8002053c027862906d60cf400f402d805a191c31f8e2c805b38d43218e808053033403385090f12251c02a92cf005a00a402683750132158c4ea4099a59e0134016829b0a290136016804d05de18a4014839913020e840dc405580ce00b402682ef019a05a4069809914ee003426e85e1023e0cc40ac89911ab90136026805515a1026659780cc80ab03340b48a77005a00a4809871a805b0154066839900ce05a453b80990146003405384dd005a015a053c0cd165e019a051c0cd09c62cba04cc0cd00ce05a453b80550732026469184dd09c6015c016894c813343ec0664055819a019c00b805500ce005c066816914ee00b4069894c80ab2b5426e8b2e8053015403380cd16c200a41ba8099159e0a9c39380d301450156014805511ad028e033809b835a0032014c04d15a226b401480cc813301345688395019a1e045014067809a2b42014c1ad0051013630c8017159d0106271801723620d0c592916b241646bc03c93130d1617141284029802e0ac43c3800d023e019c5508a9900520bbc04d80991476010415891d302ce013434182d310c23b341768a77153a0c9c0a9825c8133005c158802901362a84900873713e602dc8e9868310c23b3453b91651539019e3c3811f002e019c04c919105e2188c1328d7e8133005c3c3800d066e0ac404c8ad906ee1c9c7f6830923a647cc02640678f0e047c03382ef15a202663c3800d0a1205a4597861f185629dc0a080b10662331a033c6ff06ee019c00680d320020e8a033c377255500b609783310ded00a655082ef1191007628d8cf4802f18a400b801f0a1200b4271802900ce170436086c722261b8433080ab003a14fa030c3e10ac2)) (q (ReplayFast.packedGroup 6 0x5ee0bd801b025e39220dccf251e32046479a4193a226064c23d413382663c7a0dbc4af0b6506d6635811d1e39064e8898000831330d408e8e5881830c1c0a38ba8816330c40928e48809726940958a6e803f02c4025801f01822aba0bace731876045400d812f1cf639442b68e5e826b30c40a98c38825b305c0918c10820335dc6bd8111180903e608080f902aa054c63e41019e9231e40b38f5a81f331d40888f4c81e704747d440e39bee05546f8408f8052392a025c08f01c60e0c587804a81c7124400085090096023c096816101e603e4071816902b2047c6ae85e1239d038e071801f156903e6071801f156a012c0b0801f000205a484940e3811e038c02540dd823a37ca047c08f0163012c19b81748097000402584e30015012e00091f90095023e079801f1345012e000800d009604d40c9834f020211c407c808f01ba007c0658001165e02c480d8097009902c61c681b5009a0f5c0c480b0836b16cc8629177200d03760029033009a00fc1a080dc832700042a38001003e11c407c81db01960e340b4834122ce099c14381cf0b8a16043df41799bc2309c0f18de6827704ec08b8125191904ee64d81551edd04d61b1800c821f3dfc7b5812f1911012e000800d09c600048db804a80f306d403c8127026232a203ccc95022a3e72025c001012e000403c800d021e0d3c080847102762cbc2848179036e04d402581b9032604540b38f648327064c64841b9824e04c408d8c84809706e40258ca70232321a025c04b023a3dea0dccf671f36006c64941b78d8e1e942e280df0db904d609a8fa71932059c7b641b599623f0c0978fa28367310472b811d1cc906c60e88504821f0304087800c83130d5c8058286821f000427180f323c604040c4810f01b906b60d08f8681e7000428f80f300ce007c06541ab986e049c61941879872061c61b410da2aa3bf4086415182a206ac72781171cb906ae0a981231c9106a608e8c7e834f38e471b811b1c7d05ae0b58e2c8347419c36741a182ca04647d1419b9e363c9c08e8c7282a33964725811b1cd1050e652811d1f31033e37380b592be02d40e3809b8136147400687a100de033c0b481430b9623f20a1c49d00de05a40ac9080816b257c0e3800d0a0e438c0e3806f001a0e5c0b485070a4a02d4218875a816b071c1cb916f02a2050c503806f016a0034862883702db021c04c4151801a20dc14e413398da047478940f5825e046463340d582da03d408d81651e3d002e027800d0a164b3c135800b002e0354592916b06d6007c5b881510876021c09987450d8e20f4136818282670dac00b813282a3003406a800b003e0dac28592cf002e03ac099cb330e8903ae2a3804e81ab013c006800b259e005c168883705120682005c1c7001a005c96785f7037e002c0d1800d259e005c06a8133122903560a8890e801703ac8b586c90a8e0034075916b0d921b1c35e85f7259e06fc2368087001a470415891810016142c00b901f236e150c1c381590fee127406a81730b6e07d40cd82f881d7022400685f7259e06fc00b81a303520ab40d38dfb02d2050c57d816b01d62f2c0d982e083530efc48a41a7801a17dc96781bf002e0ab46fd81a70366245a0d3c2ad0b2a1bfc0fd81e11e7e498476f41a39282054448541a183be24ea0cdc19b0342125c24c8d4c83431d0c690419b9a9e354c24a8d2481ff005c07f419780ae04f461b419597ea041c5fb419399020594649418782ca30c20c0cbef17e204645fa40ff855603fa0bdcc33023230c2077c013005e2eca046c08d01dd051673481671c9504fe27182af002e04fa09ac135024e04647c441359f8e046c7c14129855e0a5415089de820b0aac15089f681ff0abc55940fb80522a92077c4350839027e1c8851b086e493a020c00507b1007e000801f058a0ae403c91c122d60ac48db91790c46010404f80ef01f604d416a837903920cac17f40fb942e2e7c57940ef88ba03bc90b8b9f12f103be094897e813f45a41808a8713d204e40b581b31d9e1b147634041800245ac8bc91b723820b148dc86bb15162be438f8af0803f0b1400082b9003e1c7411691e3238245e4530892714ce0fa451b401f8002470400082b900f2007c4f0916b22f21a0c2988a38803f05ec07782b90002027c00f91b722f203ec2368a2f130601045ef800c81f745ac3459179236e0dac28491e30a8e0d340ac814516661aec80e8a51145e0414006401f80020ae403c80fb01fe151c284836b22d62c948bc8b330d8a45a413a801f1d55027e00082c500f2107c05b809f030203ec07f822d22aa2c949898b2907c201520c0c0ef00020b1415c807903024c4c284836b22d61a248db91790082423435b811f001a05643c78101029a2ccc0314181964a00020bdc2b900f227620bbc13d0aed05d6062807702dd007e399918d16de0152009c34302f643a40bf801f0a8e06040bd9119006a004c00f817502fe06c42ad817708ee447c02b8193087a2e5c28e8187032a065c06580a8832f00d4108828706a6093a0cac3412241061e0e2818682ef05ec0bb8efc8327004c00f817f19de11da0bdc19302fe05ec363932a832706040bf91190305061e168906c8307061c72e8e710232393a0c0c17f02ea007c0c0919a8027007c0ba817f23861ecc0c1911900ae2e5c36080131dfa) (ReplayFast.packedGroup 6 0x14120c3c55507a5043e07e82070b5215541e9817a81fb00042e2801f006e130c2c28001040e07cc01b801f0649023606b8a5c80a70004046403781fa090c01b8217042a014c97d817a818718ec0874053806e085412180fd016500de12180fd040e00dc0e5817b00a602ce0c380c302ce04547264053a06a452c1818052811b08645594037806e02342af80b3046a083c1f04235806e02342af855701fa090c00085c50131070611a8fa91ede059c64d410f8382043c08c824c806f086c12a8249048603f400092fb02f600dc4a49078806f095412180fd25f605ec05f824301fa095497d817b0492000404d86cb00c600dc97242558492140412180fd03fe0264252825081e7191c32180f284a30f8481985610022121a11ac235023604c464642498a0a063c8ac8b530a09090e1039154846b32dc08e8f8a837b37446e781171b99052e6d88111181d00c6598859b00620e3c0a5872e8357308c60f8153184d04de06280291dd6095c7bf41219e6231b40988f1e818704840c3401b81863c54798801b18dd0486738801b1c9d042e0d581150262396a041c01f222e16fc085405b837a007c0758477021a020c2d585a50b4e157c2aa856101960b44121823500ae2e5c02d824902f5016e09b80131fc6016c2ae8120849b047465541c184a23e7a041c24d037a088c1a185ab0b4a007c59a82471fee4b3c0e0405b80b6057c041424d849a05ea128c10f0036325a126c1bd068609343df824f9fd2062a126c01f006a004c5d98fe90f7d0926108914d0b56169493b910f229e001c002836f1741070600f82cb0e8a0e1c7fe41bd8cce03aa0dcc217021a07fa0d0c10d047504de003800f0105035608681911ff5034e00f82d0813b007c04e407980f2148432186311f4a04bc659408b80f6025c026407b81d601ec009808b260a000410b8137156501ee00980d500f601f62c08a070da101ee00f807b0116085c819820700fa03543898001009e07cc0848013260a156c2e285ab003e0a0401580d305460a5c4e94109837206f431681c081ab004c045807d0ab60004103820d01aa037c81681a104924c1c3f3801f02110926000820701be007c0eb838d0b9e03642ff41a18026161c12440d58026022c03e820700f6085c819801f034203541eb858d04910686045820700f6085c8198efd0342191c3218fa91f9204647c541cd80522b7a027c1cd009d0306060804e84930bac0274097812e013a04fc09f009d091e372804e817702ec0274245a3a2013a059c0b3009d090e1a4804e803b007402742418486013a069c0d3009d08fe186804e847b0d34027423ba36a013a11ccccf009d051e0a3804e846f0c1c0274235889a013a119d113009d08c690f804e845b4c3c027416982d2013a115c813009d08a6419804e844f45ac0274223a3c6013a10fcb1b009d0876592804e8437466c02742198e3a013a10bc51b009d085629d804e8427137c027420f89ba013a106c51d009d082e28f804e840f11b4027420588d6013a100c545009d07fe2a1804e83a314fc02741cb8a7a013a0d6c509009d0436283804e817f138c027408b809e167c009807d035a022c71c81d11c79022e02781ad0b3e004c03e801f0396396c0458e67021a045c726408b809e007c238855b01fa022c88391e48117013c6708d330116396c028801f1c56036c0c182b3039a39d412c80bf0e221cfc39a8e7303e7037c59441cb809e06b42cf807d003e072c71381ff030600ac89c81f31c0107fe7139107040239720e5c01f0396046477e82b2835b1a5c00f902b035a41b20e8c127023238dc3898e3e8137026c4ae416b82363b0a067c5bb03a204c40b38f0e8187030c789816718d9030e08a816518cd026e06781ff2332007c04d893b055a05aa04dc04f01360034236801f018638c471486391c69030e04d80c30c7a0b02061c04f01360034236801f0185026e0278629001a081c033846d009e169400685070136081430e902d221e17442254207819e07fa102c04f0a0e169416d41ff809e1a1c3148623001a11b400f8e6b060a3a2a0fec1fd03fe328c0a98cb483ff059c0aa8fb883fb3e2464581111eed07ee3c4804e83f339ec67184271c9d077e19d88cc82b7056c0ef88de826716bc032d031003e017c03240f5826607e407a8f0e82f705ec61b8e5b023a39320fac1fb1bf607d45da41fb85ea07fc25a41f9826603d400d8c6883eb07840fc8c5283e3007c71a41ef822e30820f3c1151e41077e05b815b11d5077608a810718d5050e6378f2b02823cc209dc13b0285075e00f80f70bb90756793811b1e350006238800083533d5c0d48f508363007c044419b83360e6c0d9419b833606c4761811d185906c67838ecb1e4d02e60d880b881e73e2c0798cb68387191c0e141d38d9602620e8cc6718d2046c63741cf9e0e31940988f0a815b02b415688ea839704bc0938119185a38b48838e248157072c32d80ab0396196c0e6c5a50b8a459c50380c08397110c0e4ce511cf6046c72f41ad87ca155439141a1839206840d681271ed107267be8fc302363e720adc15b02ba2b7a0e3cbed023a34220c4c1891c9506d60da8f108287050c7bc41c58c623f3c7d781191f21070e3188e8a83833c6c79381191e6d06fe7e58fab02323e320decf171e46046479941bb82f630dc72b811d1cb5))) (q (q (ReplayFast.packedGroup 6 0x475481c80b8819b141482d80f10d9d00ae028802b022236e2064c2d10aca032a063c3e302a1030e0d580e302ce04446f740c183de307a05cc0d10163082c10040938002007c04981b4815702c408b81551865017e02f80aa815f38dc08b8e388157000400f91171fc219c204ec4c1021a0802049c093022e0554634409398ce0494787407980f230ec049809c810b072c10a9053007e10c41ec85050ab202140898213090d027672f81311cf5025e36281928127024c3628232812739cc61d812f00f2397a046c95d027e23aa045c1cb042a0f541e980070ab2155c83c9186810b00fc9724079808201e461d81671cf501e697d821700ce07fc086817480cf083c97d4041a05639440338e510b06010481a4069821a10c40db4067a29e06ba032d03307c215540204053839608542188505093e0942028c12d182500de00f90b4805b041c0a08cb4805704c40918c1280470004111401b800203aa001c12702410006000801b009e000c000820703e6006a007c0c30375000e00d8207001e0f4c001801f004600ac01680371e863c5c36580890f2e03ea01bc02d0006007c01b862d1c6100de0f8802d8006070c0018e830c763a1a015c109005600b431d81be805b3eb47c781191f9900ae32381c48047006c01b801f0d2e4524081401b8006007c011802b005a006c02980651e7100b60158023040e003c1e98003003e0144029802d01e632c47c3811d1f45014e0328fd30c763f42016c207001e0f4c0158003003e00b405540518046007c716402b803e003c0158003062e3a04011c207001e0f4c0018001003e008c2ec80df0056021402881d50c6e019a015c207005648c2011c003003e008c02980ab0036033c32681c080a7000c00f863f0c86006c0ea40238006007c0328003003e008c7eb86371e85008e32686331e81003e00f80030002003c805805300ca008c2aa820700d2021403c8e7c810b19343198f4124ee3c640b3811b18e20f9479240798c763cf479c86e924ee3c540148ae080d3014c740801f00060004007900b00a601942aa80690c6e3d0c93b805103a901a600f80030002003c805805300ca15547eb927700a2019e7c8811b1f5d019603280670c56190c7a2406780ca3f543188f3e80cb18b4323863f1e75014e2bf85810465012608f806280470004007900b0aae15640018037040e007c024805324ee0f54011800900ce08d2029ca0700920004007900b00a501262aa8050801f155c2aa8001041a003c06086f906a606b402440538006007c18b80ae8047413477e80790199003e00781cb0036014a007c01f00022ea401180c7040e003c82880c100220e541068559006e0194029810321a60d841ab83650172019e250848680cb40ac862827d06ca12ba011c279006e007c011800117520e5403385570ab2081c02980c102d21b0c05f90a300ca03dc034841d012647aa034c559006e007c011827900a6000406086c31752019c05f90a300ca083c0e5820d0a0a02142434065800202fc04d820f006e081c00f810300c61f7405d405380a600045d48147140e060a029c0011752019c1068037040e007c8268efd20a60f54003800520a2008c13c80530a0a03040e5808b21460322029c20707aa00242ac806f090d000e103809700060004027800300ca007c0008037040e2b7c029806900360234055809d01fa07e40b5810e813b000c00f8001006e081c56f805300ca01a400d808d015605fc0fc810f023638940f58e150f3207dc6ff408d83a6066c0d487971d86109c0e3406980d2060c000804f000501a600d800280cb000c1038001003e037c85e902d072a051c01590df24e206b41d5835700ca060c8b68abc80cb0004001820701be40b485e83950056051c0d683ab06ae49c486f8053003e12a40fd809b066e02640d380f721e609f200dc0370265000e0018207012d000e046801b00a2007c04c80f70006035c12993068007006c028808d013208640008ab3026e007c07b8281013a08c400080031d8643cc988806915f1000e0c3801b00a2019404e808d0002007c08d80d91c7e05fc001809a81b30e6c7164003826e007c07b828102c21e6408d820700022b7c0a780670036023401b80db208a075c1c680d91a6a381c6718dd522fa06940014187826e007c07b828100ba006c0288065013a02347658e3902fe462c7138e5d03ee380209bc00114b9049e093812f03cd049e634812718dd027609b8207095600dc00f81c9013a061c93b8220830f000450d409d830e002410384ab24ee02720e4c001003e081c09b84ab006e44341258324830f081c777408b806e081c00f808b04260f4c1ea85590aae00242438234826f006c0468051015d0196046818280a300dc032401b8002081c00d818701be023456f8051006e007c10783a680a300dc0fc801f01b602640e480f7021e046c6978e2519b6394c12c80510e2a1672087ccdd084e392207ec1f91cca046c72b401b803640ac04682070aaa0f4c0c1401b803e03f400d80f701ad006e103801f0002023407e810f0136155456f83d3026e006a087c207006e007c045806f074d03f6103808d01fa03dc05984ab107903f6000801f05022972046c0fd0b56007c08780f705020004046410f81fa16ac1038001003e043c0c386cb039a315a11ac2150396001c002841d0046) (ReplayFast.packedGroup 6 0x8fc00f402f805e005c1a191b100fa016c2e2402f8b5208fc8fb80e8805b0014059402b81520412014c10d04350086002801a803f1b4c36a85b3049e013200ad153017204540bc4011828200b40838497184d00260a4800902e5003600d818b006a2eca004c0e101ca0652003c0eb000b005c00280070d921b2c11980590012162483981008013001c02c80050d96083c004800d223200ea006c0db00da05540a54009800e001436581450012001c02c80050d96304c01b8241018e00340038059035a001436186cb041e00ec6b0901b002a017a006c005000e1b2c0284009817e002a002c0070d9208cc05f820f042a072c0048007001a40cc00283e10aaa0f6412886cb086600a4282400da06600140308191031e2d4c76080208013000405f8087000e1b24365809924ee08ca003c0bf000e007c000800902da007c006820f000e00240148011086a00ac0008057040a02fc80d911907c640cc3de85b31d820c84013806301b202d44ae807f008900a65c08b790236059c5bd911916150046006801f042a043410785050022094400480070129004600f8215001a04342828009041e01aa004c0310052083c97d800700123984729811d1879002600f86bf006200bc0048029046e00340158001040a02fc0058a3f002201cc31d8c2d259e0b32018c049003d00be107801f25f6000400380bf010e06ca004c00d003e08144a486bf0052083c006801f25f61b1401580bf001200bc21982328023435c0134009841e003400f92fb040a0004003802b017e13fc2809079090e02ec00480110102018c05a895d00fe06ca017c2150002043428280d5031a0d7c0c7836500ca3fd492981568053003400f8205009d007e01580bf005224ec107802f017e00a400f92fb000e005c01c8087027500be01480bf002e026a014c00d021a083c01480bf005e02c40ac402f802e007c01785ab000e0034594809c805f007c35f86c5001a00bc18e835523ad00be00f86c5001a0d4c8eb4029801a001c014823d0f3d00a600f8029041e4bec35f8007005602fc01790290642424c0578e3a8053083c00f92fb000e016405380c102c6210c6088117181d007e003801f00aa0f8c0618029041e001c00f80bf016a1b9c02a901b0b6607f41908208803f001c107911902a10036003820f017e00340188083010a007c0e5803f223200a607c8163026a30d200fc031041e446400f82150106021401880bf001a083c0308b7702c62c2a00fc031041e16cc00f8067010602141078031203602fc0068007009600a40c6820b00c100a607c816306420d2c02f80b70052320a02fc2d9152204ac4e4401f8162019c0418085041e00c405f800d000e00ac2d9901b06420d2c044805f003e3b6a044c05703b20574047408387c600c201fc20f0062406c35f832120ba445c05f800d0056072c76080831ae200fc4214085841e021497d803080cf019c01840858062001c107804b018608540e58b6500c101ae05d811323e2068a025c031041e4462018c06b0062001c0de808900d602fc00680070056083c262804b010a022c02b801f012601b404b8ec121c9025e0b78db707363652049c0a702760e6c049408b8d7e001c02c8096810b012c0358031017e003410780ab011608e41c787d3010a38e2045c20f01121afc3628031017e00340458029069502ae0558089017e1afc01580270932424c71c40ab81121afc36280310115025e6da84991b55012e035824101121afc3628031017e0034015804b011617d2025c0890d7e1b1401880bf001a00ac107804b0117129c122408980d6001c0a8406b8002005c23b403180b2001c01880d7009300040674031817e01240438049041e01ac598820b0061021608b8e3a80d735dc0038d75022e35ca02cc0bf023d012600380ab000e062201fc33302ba066201cc0b50dfe2572003c089041e02fc01f9277010a001c01c8059040a025c0244059801a3bf40314049807e072c10a8089041e10c428285970012121c8f886790d9d00e60e5821501a20f641ea8559086201aa003c03f03960854044820f000e0e3c0cf8039011610c40664039839608548268583040a10c4282893120f1001e01f82150002083c05f800701ba443a003c0bf007e000410a80590fca49dc024914f0056083c06f8039000e00143d1884e807300fc0e5820f017e0f6431283d50d9e10c4273877f216600e40be40df9fca08a41b78bc1058e424c0e74059806a016206ec7a3033a067c1c989b881b302d4348887e807f012406c8035007e35d460281251aed03661ec85f707a9022605f8b0316a50196000805716ca10b45bd4049841e0192015c20f0056019406e81b1019e022402480d901850376033802a81b300ac0d880cf0112012405f820f0016089c36280f902c6036442180db981e054c60b40d99d8240ca060c0c11bde037461140c1818204940aa8dec805700ac3628226805706c40678049017e047c01540cf817e021a044c0bf0092083c00b8089003e047c067810d0402082c8bc815880930dac02440d79ae635d408e8c048093012410780bf076246741c48158809302fc0058001010e0122063cdc11b7e19346cb40b9984a307c0b28c2680a3083c05c402b80a200ac6de81251b7d02e605f80c70172035c364823281af031c877914f2131033e0ad8d768173)) (q (ReplayFast.packedGroup 5 0x84002801f002e01342c2804f0b8a004407a800f01fe23aa008c00500b60132006c003229e000c0028017001200340098011009a161482585c500b60a02008c021000a0042009c009000600840028017009e0134008c0330026008c5d9400d8042007c00b80cb007a00c2001c021000a005c001800d0046004402e85ab21d617142c0932a802300340018021003e005c00a8031007a00441088021002e013c140827f07263fda00ac00d000600140048007002a016c18c4015804200140868015045a3fda00ac017009e007c06980210046001406480ef06dd003600680068023008400f8017020a0042006c003001200140bd801703b60084002801f0b0617142d5800d097e015c395801503da0e7c2bd8497092607846f2401588761b1c119400d800a04340068341047608b40af910e801b005c2c185c50b56001402d81f4800700140048003001a028c21e804c801b000c0108005004603ba001c0090006008c0098005001a060a001c01f002e0014051804d0876000c069802106da2d6a001c005009a008400f80170006092c01580118b6223aa004c021002a004400491d90059005600880092056001400d8029223216cc8bb8eab002a015c3d4801f029a002a00ac01522a600bc24b8165022a322a008c02925f5002600492fb042e00da004c021007240ac08680090876453c574805322a600442d99177017a00bc08a804303ca00646274011a05600e457480530371002601a914f00720024815810d004a00448bb83e3003900962d984a9003b085c0e84011829204340029153003a0122004c005007240ac02381490bb2009413a91530076027c3de85b300120044473403b812245da01ac035087609d48a7902b007231140a4803f045e03b400b88ea806b00e48158045008219b405080a500ea453c622803b0eba00d46254049802202f2020d14f00921834218801700720f2c020902b021a2ba4622824b045e089402583ad0502085c28283d909624c5c398404b988a04a447593291139012681580390aaa16442c6907f15d2140c024806900a61b32024cc450292039c052404580de431201ec03d015900de01b8b38806b00d4022810704061ed201ac0350285011677c80351e6100fe0a48c450eba193c0f4403b988a23ac43a808c807300843f54037800a087a01ac1dd18da044479440318042007c00b803100ae068401a84771c5100d600b81a10042056a018c005027238aa011c171004500be8a98179092e32d478081e31da1008e00280230026178c0c2401f800a088c8d8801f00f6004c00b920b043a0dac1ee83b1070e1d145b792cf166a2b2200fc343005e) (ReplayFast.packedGroup 3 0x8400b800708ee01c400480050006006c00081db009e08dc00588eb110a23340ef86ed11d9002e001800b00ea001400d8009001a00a40cb4009821a086c00b8003001601dc002801b00020034004810d03b6013c1158027048e003c59485ab0022004c6558caf0c7618e43748c6d193a10ec21f8181002a05dc0ac80d1067e2cdc0f6401591ce4b3c3584013818a002a008c0c51956435c657400f803601e405e813d195632bc31690d680030014006800300120434051804d000210ec014800b017a01dc09e810b194d003600180070002021a001c003004200240069129229e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29052 : (runProg 6 (evenMask 217) (s29052,get4 s29052 0) p29052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h39 h42 h62 h80 h84 h90 h100 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u26 (R u14 Z478 14) 26) 42)
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u29 (R u26 (R u14 Z1506 14) 26) 29)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u142 := (R (R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u30 30) u46 46)
  have u206 := (R u142 Z3451 142)
  have u207 := (R u142 Z3452 142)
  have u210 := (R u142 Z3454 142)
  have u212 := (R u142 Z3455 142)
  have u213 := (R u142 Z3456 142)
  have u215 := (R u142 Z3458 142)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u136 := (R Z3393 u208 208)
  have u140 := (R Z3433 u208 208)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s29052 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1007 20),(R Z5464 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1830,Z6740,Z1830,Z1830⟩,⟨Z2787,(R (R Z7402 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z189 u100 100),Z4740,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1197,Z5675,Z1197,Z1197⟩,⟨(R u109 Z2121 109),Z6839,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z398,Z4932,Z398,Z398⟩,⟨(R Z1382 u155 155),Z5865,(R Z1382 u155 155),(R Z1382 u155 155)⟩,⟨(R u109 Z2324 109),Z6974,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,Z7621,Z3274,Z3274⟩⟩,⟨⟨(R Z612 u80 80),(R Z5225 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7199 u10 10) u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z4036,Z7751,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4522 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5495,Z1107,Z1107⟩,⟨Z1925,Z6770,Z1925,Z1925⟩,⟨(R Z2836 u103 103),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z276,(R Z4803 u100 100),Z276,Z276⟩,⟨(R u20 Z1213 20),(R Z5713 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2218,Z6858,Z2218,Z2218⟩,⟨(R u124 Z3030 124),Z7505,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4971 u39 39) u103 103),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1410,Z6018,Z1410,Z1410⟩,⟨(R u109 Z2420 109),Z7059,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3633,Z7654,Z3633,Z3633⟩⟩,⟨⟨(R Z774 u80 80),Z5259,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u160 160),(R Z6398 u128 128),(R (R (R Z1629 u16 16) u30 30) u160 160),(R (R (R Z1629 u16 16) u30 30) u160 160)⟩,⟨(R u49 Z2590 49),(R Z7236 u10 10),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z4108,(R Z7781 u128 128),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4576 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5537,Z1137,Z1137⟩,⟨Z1967,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1967,Z1967⟩,⟨Z2852,(R (R Z7439 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z328,Z4840,Z328,Z328⟩,⟨Z1242,Z5749,Z1242,Z1242⟩,⟨Z2240,(R (R (R Z6902 u10 10) u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3087 124),(R Z7538 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z544,Z5008,Z544,Z544⟩,⟨(R u124 Z1449 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2483 u80 80),Z7083,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3818,Z7678,Z3818,Z3818⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5287 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6486,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2659 124),(R (R Z7271 u10 10) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z4232,(R Z7814 u128 128),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4646 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1170 u151 151),Z5573,(R Z1170 u151 151),(R Z1170 u151 151)⟩,⟨Z2048,Z6816,Z2048,Z2048⟩,⟨Z2878,(R (R Z7457 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z357,Z4871,Z357,Z357⟩,⟨(R Z1304 u90 90),(R (R Z5795 u39 39) u103 103),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u124 Z2278 124),(R (R Z6939 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7578,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z6210 u10 10),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z7180 u10 10),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3984,(R Z7731 u128 128),Z3984,Z3984⟩⟩,⟨⟨(R u20 Z991 20),Z5430,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6666,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2757,Z7314,Z2757,Z2757⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4484 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R Z5469 u100 100),Z1042,Z1042⟩,⟨Z1834,(R Z6751 u10 10),Z1834,Z1834⟩,⟨(R Z2810 u39 39),(R (R Z7406 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4747,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1201,(R (R Z5682 u39 39) u103 103),Z1201,Z1201⟩,⟨(R u42 Z2150 42),Z6844,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7484 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4954,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1391,Z5966,Z1391,Z1391⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6983,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R (R Z3290 u60 60) u62 62),Z7635,(R (R Z3290 u60 60) u62 62),(R (R Z3290 u60 60) u62 62)⟩⟩,⟨⟨(R Z616 u80 80),Z5230,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R Z7204 u10 10),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z4056,Z7757,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1116 u30 30) u150 150),Z5505,(R (R Z1116 u30 30) u150 150),(R (R Z1116 u30 30) u150 150)⟩,⟨(R (R Z1945 u46 46) u166 166),(R (R Z6779 u16 16) u80 80),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨Z2840,(R (R Z7426 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z289,Z4809,Z289,Z289⟩,⟨Z1217,Z5720,Z1217,Z1217⟩,⟨Z2223,Z6864,Z2223,Z2223⟩,⟨(R u124 Z3034 124),Z7515,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z513,Z4978,Z513,Z513⟩,⟨(R u26 Z1414 26),(R Z6034 u10 10),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2435,(R (R Z7069 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3645,Z7660,Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5264,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,Z6414,Z1637,Z1637⟩,⟨(R u113 Z2604 113),(R Z7242 u10 10),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4198,(R Z7786 u128 128),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4592 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R (R Z5543 u39 39) u100 100) u103 103),Z1143,Z1143⟩,⟨Z1973,Z6799,Z1973,Z1973⟩,⟨Z2856,(R (R Z7444 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z334,(R Z4849 u100 100),Z334,Z334⟩,⟨(R Z1249 u84 84),(R Z5757 u100 100),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u42 Z2244 42),(R Z6909 u10 10),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 Z3094 124),Z7550,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z548,(R Z5015 u100 100),Z548,Z548⟩,⟨(R u29 Z1474 29),Z6130,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7110,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3853,Z7689,Z3853,Z3853⟩⟩,⟨⟨(R u20 Z941 20),Z5299,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4240,(R Z7822 u128 128),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4676,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,(R Z5653 u100 100),Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z6820,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2887 u128 128),(R (R Z7462 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z365,(R (R Z4878 u39 39) u103 103),Z365,Z365⟩,⟨(R (R (R u26 (R Z1328 u10 10) 26) u30 30) u154 154),Z5807,(R (R (R u26 (R Z1328 u10 10) 26) u30 30) u154 154),(R (R (R u26 (R Z1328 u10 10) 26) u30 30) u154 154)⟩,⟨(R u45 Z2303 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3216,(R Z7587 u128 128),Z3216,Z3216⟩⟩,⟨⟨Z585,Z5050,Z585,Z585⟩,⟨(R u93 Z1528 93),Z6242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z7187 u10 10) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4002,Z7736,Z4002,Z4002⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5446 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1817 u103 103),Z6718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2768 126),Z7346,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5476,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R Z6755 u10 10),Z1838,Z1838⟩,⟨Z2817,(R (R Z7411 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z233 65),Z4773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,Z5694,Z1205,Z1205⟩,⟨Z2189,Z6849,Z2189,Z2189⟩,⟨Z3018,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4960,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5982,Z1400,Z1400⟩,⟨(R u45 Z2385 45),Z7009,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3384,Z7644,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5248 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z6354,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R (R Z7214 u10 10) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4080,(R Z7765 u128 128),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1121 u30 30) u150 150),(R (R Z5524 u39 39) u103 103),(R (R Z1121 u30 30) u150 150),(R (R Z1121 u30 30) u150 150)⟩,⟨Z1951,(R (R Z6783 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2844,(R (R Z7430 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z297 u78 78),(R Z4816 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1221,(R (R Z5727 u39 39) u103 103),Z1221,Z1221⟩,⟨Z2230,Z6869,Z2230,Z2230⟩,⟨Z3043,Z7524,Z3043,Z3043⟩⟩,⟨⟨Z524,Z4996,Z524,Z524⟩,⟨Z1419,Z6050,Z1419,Z1419⟩,⟨(R (R Z2456 u46 46) u176 176),(R (R Z7074 u16 16) u80 80),(R (R Z2456 u46 46) u176 176),(R (R Z2456 u46 46) u176 176)⟩,⟨Z3691,Z7667,Z3691,Z3691⟩⟩,⟨⟨Z883,(R Z5273 u100 100),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),Z6442,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7251 u10 10),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4208,Z7797,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4627 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,Z5553,Z1147,Z1147⟩,⟨Z2030,(R Z6805 u128 128),Z2030,Z2030⟩,⟨Z2860,(R (R Z7448 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R Z348 u103 103),Z4855,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1253 u84 84),(R (R (R Z5767 u39 39) u100 100) u103 103),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2251,(R (R Z6917 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R u124 Z3101 124) u128 128),Z7555,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z556,(R (R Z5021 u39 39) u103 103),Z556,Z556⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R Z6170 u10 10),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157)⟩,⟨(R u49 Z2496 49),Z7153,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3866,(R Z7696 u128 128),Z3866,Z3866⟩⟩,⟨⟨Z981,Z5309,Z981,Z981⟩,⟨Z1735,Z6570,Z1735,Z1735⟩,⟨(R u113 Z2719 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4314,Z7833,Z4314,Z4314⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4696,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1181,Z5658,Z1181,Z1181⟩,⟨Z2076,Z6825,Z2076,Z2076⟩,⟨(R Z2891 u128 128),(R (R Z7468 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4900,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨(R (R (R u26 (R Z1333 u10 10) 26) u30 30) u154 154),(R (R Z5824 u39 39) u103 103),(R (R (R u26 (R Z1333 u10 10) 26) u30 30) u154 154),(R (R (R u26 (R Z1333 u10 10) 26) u30 30) u154 154)⟩,⟨(R u109 Z2313 109),Z6952,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3237 u191 191),(R Z7604 u128 128),(R Z3237 u191 191),(R Z3237 u191 191)⟩⟩,⟨⟨Z593,Z5211,Z593,Z593⟩,⟨(R u29 Z1554 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2520 113),(R (R (R Z7191 u10 10) u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z4012 u100 100),Z7741,(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩,⟨⟨(R u20 Z999 20),Z5453,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨(R u126 Z2774 126),Z7356,(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4514 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z6764 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R (R Z7416 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z261 14),Z4780,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1209,(R Z5708 u100 100),Z1209,Z1209⟩,⟨Z2209,Z6854,Z2209,Z2209⟩,⟨(R Z3024 u60 60),Z7495,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z455,Z4967,Z455,Z455⟩,⟨Z1406,Z5998,Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z7014,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3500,Z7648,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u143 143),Z5253,(R (R (R Z748 u13 13) u16 16) u143 143),(R (R (R Z748 u13 13) u16 16) u143 143)⟩,⟨Z1606,Z6374,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7231 u10 10),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z4090 u39 39) u103 103),(R Z7775 u128 128),(R (R Z4090 u39 39) u103 103),(R (R Z4090 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4559 u39 39) u100 100) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5531,Z1128,Z1128⟩,⟨Z1960,(R (R Z6787 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2848,(R (R Z7435 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z308,Z4822,Z308,Z308⟩,⟨Z1235,Z5739,Z1235,Z1235⟩,⟨Z2236,(R (R Z6886 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3080 124),(R Z7530 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z539,(R Z5002 u100 100),Z539,Z539⟩,⟨(R u26 (R u20 Z1427 20) 26),Z6078,(R u26 (R u20 Z1427 20) 26),(R u26 (R u20 Z1427 20) 26)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u176 176),(R (R Z7078 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u176 176),(R (R (R Z2461 u16 16) u46 46) u176 176)⟩,⟨Z3773,Z7673,Z3773,Z3773⟩⟩,⟨⟨(R u26 Z900 26),Z5280,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1659,Z6466,Z1659,Z1659⟩,⟨Z2626,(R Z7257 u10 10),Z2626,Z2626⟩,⟨(R (R Z4222 u39 39) u103 103),Z7806,(R (R Z4222 u39 39) u103 103),(R (R Z4222 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4632 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,(R (R Z5560 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2044,Z6810,Z2044,Z2044⟩,⟨Z2870,(R (R Z7453 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z352 u103 103),(R Z4863 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z5785 u100 100),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2260,(R (R Z6935 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u126 Z3202 126),Z7571,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z561,(R (R Z5030 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1487 93),(R Z6182 u10 10),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R Z7175 u10 10),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3889,Z7705,Z3889,Z3889⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5423 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6606,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2734,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2734,Z2734⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨Z163,Z4734,Z163,Z163⟩,⟨Z1192,(R Z5666 u100 100),Z1192,Z1192⟩,⟨(R Z2080 u103 103),Z6831,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z389,Z4926,Z389,Z389⟩,⟨Z1370,(R (R Z5834 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7612,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z601,Z5216,Z601,Z601⟩,⟨(R u29 Z1564 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7195 u10 10) u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z4020 u39 39) u103 103),(R Z7747 u128 128),(R (R Z4020 u39 39) u103 103),(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨(R u20 Z1003 20),Z5458,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1826,(R (R Z6733 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u126 Z2778 126),(R (R Z7398 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1008 20),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨Z2796,(R (R Z7403 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4742,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1198,Z5676,Z1198,Z1198⟩,⟨(R u109 Z2122 109),Z6840,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7479 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z400 u80 80),Z4933,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1383 u155 155),Z5954,(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨(R u109 Z2326 109),Z6975,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3284,(R Z7622 u128 128),Z3284,Z3284⟩⟩,⟨⟨(R Z613 u80 80),Z5226,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7200 u10 10) u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z4046,Z7752,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4523 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5498,Z1108,Z1108⟩,⟨Z1936,Z6771,Z1936,Z1936⟩,⟨(R Z2837 u103 103),(R (R Z7423 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z277,Z4804,Z277,Z277⟩,⟨(R u20 Z1214 20),(R Z5716 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2219,Z6861,Z2219,Z2219⟩,⟨(R u124 Z3031 124),Z7506,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4973,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1411,Z6022,Z1411,Z1411⟩,⟨(R u109 Z2421 109),Z7061,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3635,Z7655,Z3635,Z3635⟩⟩,⟨⟨Z776,(R (R Z5260 u39 39) u103 103),Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u30 30) u160 160),Z6402,(R (R (R Z1630 u16 16) u30 30) u160 160),(R (R (R Z1630 u16 16) u30 30) u160 160)⟩,⟨(R u49 Z2591 49),(R (R Z7237 u10 10) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z4120,Z7782,Z4120,Z4120⟩⟩⟩,⟨⟨⟨Z87,(R Z4588 u100 100),Z87,Z87⟩,⟨Z1138,Z5538,Z1138,Z1138⟩,⟨Z1969,Z6793,Z1969,Z1969⟩,⟨Z2853,(R (R Z7440 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z329,(R (R Z4841 u39 39) u103 103),Z329,Z329⟩,⟨Z1243,(R (R (R Z5753 u39 39) u100 100) u103 103),Z1243,Z1243⟩,⟨Z2241,(R Z6903 u10 10),Z2241,Z2241⟩,⟨(R u124 Z3088 124),Z7546,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z545,Z5011,Z545,Z545⟩,⟨(R u124 Z1458 124),Z6114,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7089,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3823,(R Z7681 u128 128),Z3823,Z3823⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5288 u39 39) u103 103),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6490 u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2665 124),(R Z7272 u10 10),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z4234,Z7818,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4647 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1171 u151 151),Z5576,(R Z1171 u151 151),(R Z1171 u151 151)⟩,⟨Z2049,(R Z6817 u128 128),Z2049,Z2049⟩,⟨Z2879,(R (R Z7459 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z359,Z4872,Z359,Z359⟩,⟨(R u26 Z1309 26),Z5802,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 Z2287 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7580,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z573,Z5043,Z573,Z573⟩,⟨(R u93 Z1494 93),(R Z6218 u10 10),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z7182 u10 10),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3990,Z7733,Z3990,Z3990⟩⟩,⟨⟨(R u20 Z992 20),Z5443,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6713,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2758 u62 62),Z7318,(R Z2758 u62 62),(R Z2758 u62 62)⟩,(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4492,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5472 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,(R Z6752 u10 10),Z1835,Z1835⟩,⟨(R Z2811 u39 39),(R (R Z7407 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u1 Z195 1),Z4750,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),(R (R Z5683 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u170 170),Z6846,(R (R (R u42 Z2157 42) u46 46) u170 170),(R (R (R u42 Z2157 42) u46 46) u170 170)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4955,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1394,(R (R Z5970 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6984,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3321,Z7637,Z3321,Z3321⟩⟩,⟨⟨(R Z617 u80 80),Z5231,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z7210 u10 10),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z4062,(R Z7758 u128 128),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1117 u30 30) u150 150),Z5521,(R (R Z1117 u30 30) u150 150),(R (R Z1117 u30 30) u150 150)⟩,⟨(R (R Z1946 u46 46) u166 166),(R (R Z6780 u16 16) u80 80),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z2841,(R (R Z7427 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z294 u78 78),Z4812,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1218 20),Z5721,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,⟨(R u124 Z3035 124),Z7516,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z518,Z4991,Z518,Z518⟩,⟨(R u26 (R u20 Z1415 20) 26),(R (R Z6042 u16 16) u80 80),(R u26 (R u20 Z1415 20) 26),(R u26 (R u20 Z1415 20) 26)⟩,⟨Z2441,(R (R Z7070 u16 16) u80 80),Z2441,Z2441⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5268 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,Z6418,Z1643,Z1643⟩,⟨(R u113 Z2605 113),(R Z7248 u10 10),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4199,Z7787,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4606,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R Z5547 u100 100),Z1144,Z1144⟩,⟨Z1974,Z6800,Z1974,Z1974⟩,⟨Z2857,(R (R Z7445 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z340,Z4850,Z340,Z340⟩,⟨(R Z1250 u84 84),(R (R (R Z5762 u39 39) u100 100) u103 103),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u42 Z2246 42),(R Z6910 u10 10),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3098 124),(R Z7551 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z550,(R Z5016 u100 100),Z550,Z550⟩,⟨(R u29 Z1476 29),Z6138,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),Z7129,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3854,Z7690,Z3854,Z3854⟩⟩,⟨⟨Z962,Z5302,Z962,Z962⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4250,Z7823,Z4250,Z4250⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,Z5654,Z1178,Z1178⟩,⟨Z2070,Z6821,Z2070,Z2070⟩,⟨(R Z2888 u128 128),(R (R Z7464 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z366,(R (R Z4879 u39 39) u103 103),Z366,Z366⟩,⟨(R (R (R u26 Z1329 26) u30 30) u154 154),Z5810,(R (R (R u26 Z1329 26) u30 30) u154 154),(R (R (R u26 Z1329 26) u30 30) u154 154)⟩,⟨(R u45 Z2306 45),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3217,Z7590,Z3217,Z3217⟩⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u140 140),Z5053,(R (R (R Z587 u10 10) u16 16) u140 140),(R (R (R Z587 u10 10) u16 16) u140 140)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6246,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2517 113),(R (R (R Z7188 u10 10) u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z4006,Z7737,Z4006,Z4006⟩⟩,⟨⟨(R u20 Z996 20),Z5448,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1819,Z6719,Z1819,Z1819⟩,⟨(R u126 Z2769 126),Z7351,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5477,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u164 164),(R Z6756 u10 10),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2818,(R (R Z7412 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),(R Z4774 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1206 20),Z5697,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2197,Z6850,Z2197,Z2197⟩,⟨(R Z3020 u60 60),Z7489,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4961,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5986,Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z7010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,Z7645,Z3385,Z3385⟩⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨(R u93 Z1593 93),Z6358,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R Z7227 u10 10),Z2575,Z2575⟩,⟨(R Z4082 u100 100),Z7769,(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4552,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,Z5526,Z1122,Z1122⟩,⟨Z1953,(R (R Z6784 u16 16) u80 80),Z1953,Z1953⟩,⟨Z2845,(R (R Z7432 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z298 u78 78),Z4817,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1229,(R (R Z5728 u39 39) u103 103),Z1229,Z1229⟩,⟨Z2231,Z6870,Z2231,Z2231⟩,⟨Z3044,Z7525,Z3044,Z3044⟩⟩,⟨⟨Z529,Z4997,Z529,Z529⟩,⟨(R u20 Z1421 20),Z6062,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u176 176),(R (R Z7075 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u176 176),(R (R (R Z2457 u16 16) u46 46) u176 176)⟩,⟨Z3729,Z7668,Z3729,Z3729⟩⟩,⟨⟨(R u26 (R u20 Z894 20) 26),(R Z5276 u100 100),(R u26 (R u20 Z894 20) 26),(R u26 (R u20 Z894 20) 26)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6450,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2615 113),(R Z7253 u10 10),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4210,(R Z7802 u128 128),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4628 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5554,Z1148,Z1148⟩,⟨Z2041,Z6806,Z2041,Z2041⟩,⟨(R Z2863 u184 184),(R (R Z7449 u16 16) u80 80),(R Z2863 u184 184),(R Z2863 u184 184)⟩⟩,⟨⟨(R Z349 u103 103),Z4858,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,(R Z5774 u100 100),Z1254,Z1254⟩,⟨(R u42 Z2253 42),(R (R Z6932 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7567,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z557,Z5023,Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R (R Z6174 u10 10) u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z7156,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3868,Z7697,Z3868,Z3868⟩⟩,⟨⟨Z982,Z5420,Z982,Z982⟩,⟨(R (R Z1759 u100 100) u106 106),Z6574,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2720 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4322,(R Z7836 u128 128),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z159,Z4706,Z159,Z159⟩,⟨Z1184,Z5659,Z1184,Z1184⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6828 u128 128),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2892 u128 128),(R (R Z7469 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4922,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,⟨Z1360,(R (R Z5827 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z6953,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7605,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z594,(R Z5212 u100 100),Z594,Z594⟩,⟨(R u29 Z1555 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7192 u10 10) u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z4016,Z7742,Z4016,Z4016⟩⟩,⟨⟨(R u20 Z1000 20),(R Z5454 u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1823,Z6723,Z1823,Z1823⟩,⟨(R u126 Z2775 126),Z7362,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4516 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,(R (R Z5484 u39 39) u103 103),Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6765,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R (R Z7417 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z262 14),Z4783,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1210,(R (R (R Z5709 u39 39) u100 100) u103 103),Z1210,Z1210⟩,⟨(R Z2211 u171 171),(R Z6855 u128 128),(R Z2211 u171 171),(R Z2211 u171 171)⟩,⟨(R u124 Z3026 124),Z7496,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4968,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1407,Z6002,Z1407,Z1407⟩,⟨(R u109 Z2409 109),(R Z7015 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R Z7651 u128 128),Z3503,Z3503⟩⟩,⟨⟨(R Z771 u80 80),Z5254,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1624,Z6378,Z1624,Z1624⟩,⟨(R u49 Z2586 49),(R Z7232 u10 10),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z4091 u39 39) u103 103),Z7776,(R (R Z4091 u39 39) u103 103),(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4560 u39 39) u100 100) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R Z5532 u100 100),Z1132,Z1132⟩,⟨Z1962,(R (R Z6788 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2849,(R (R Z7436 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z314,Z4825,Z314,Z314⟩,⟨Z1236,Z5742,Z1236,Z1236⟩,⟨Z2237,Z6889,Z2237,Z2237⟩,⟨(R u124 Z3081 124),Z7532,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z541,(R (R Z5004 u39 39) u103 103),Z541,Z541⟩,⟨(R u20 Z1430 20),Z6086,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2466,(R (R Z7080 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3794,Z7674,Z3794,Z3794⟩⟩,⟨⟨Z928,Z5281,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6470,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z7258 u10 10),Z2628,Z2628⟩,⟨(R (R Z4223 u39 39) u103 103),(R Z7807 u128 128),(R (R Z4223 u39 39) u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4634 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R (R Z5561 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2045,Z6811,Z2045,Z2045⟩,⟨Z2872,(R (R Z7454 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z353,(R Z4864 u100 100),Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2267 u60 60),(R (R Z6936 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u126 Z3203 126),Z7572,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z562,(R (R Z5031 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1489 93),(R Z6194 u10 10),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R Z7176 u10 10),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3974,Z7706,Z3974,Z3974⟩⟩,⟨⟨(R Z986 u84 84),Z5425,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨Z2750,Z7307,Z2750,Z2750⟩,(R Z4331 u100 100)⟩⟩,⟨⟨⟨Z172,Z4736,Z172,Z172⟩,⟨Z1193,(R Z5671 u100 100),Z1193,Z1193⟩,⟨(R (R Z2081 u100 100) u103 103),Z6832,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z391,Z4928,Z391,Z391⟩,⟨Z1376,Z5853,Z1376,Z1376⟩,⟨(R u109 Z2319 109),Z6963,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3263 u125 125),Z7613,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z605,Z5217,Z605,Z605⟩,⟨(R u29 Z1565 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7196 u10 10) u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z4028,Z7748,Z4028,Z4028⟩⟩,⟨⟨(R u20 Z1004 20),Z5459,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1827,Z6734,Z1827,Z1827⟩,⟨Z2779,(R (R Z7399 u16 16) u80 80),Z2779,Z2779⟩,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4482 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),(R Z5467 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,(R (R (R Z6749 u10 10) u16 16) u80 80),Z1832,Z1832⟩,⟨Z2802,(R (R Z7404 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4743 u39 39) u103 103),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1199,Z5679,Z1199,Z1199⟩,⟨(R u109 Z2128 109),Z6841,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u42 (R u26 Z2956 26) 42),(R (R Z7481 u16 16) u80 80),(R u42 (R u26 Z2956 26) 42),(R u42 (R u26 Z2956 26) 42)⟩⟩,⟨⟨(R Z401 u80 80),Z4936,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R (R u109 Z2328 109) u125 125),Z6976,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R Z3285 u60 60) u62 62),Z7633,(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5227 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7201 u10 10) u16 16) u80 80) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z4048,(R Z7753 u128 128),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4524 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,Z5499,Z1111,Z1111⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R Z2838 u103 103),(R (R Z7424 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z285,(R (R Z4805 u39 39) u103 103),Z285,Z285⟩,⟨Z1215,(R (R Z5717 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2220,(R Z6862 u128 128),Z2220,Z2220⟩,⟨(R u124 Z3032 124),(R Z7511 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4974,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1412,(R Z6026 u128 128),Z1412,Z1412⟩,⟨(R u109 Z2424 109),Z7066,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3642,Z7656,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5262,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1631 u16 16) u160 160),Z6406,(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩,⟨(R u113 Z2602 113),(R Z7238 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z4194,Z7783,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4590 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5541,Z1140,Z1140⟩,⟨Z1971,Z6794,Z1971,Z1971⟩,⟨Z2854,(R (R Z7442 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z331,Z4844,Z331,Z331⟩,⟨Z1247,(R Z5755 u100 100),Z1247,Z1247⟩,⟨Z2242,(R Z6905 u10 10),Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7547,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z546,(R Z5012 u100 100),Z546,Z546⟩,⟨(R (R Z1460 u84 84) u90 90),Z6118,(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7095,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3825,(R Z7684 u128 128),Z3825,Z3825⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5291 u39 39) u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7273 u10 10),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z4236,Z7819,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4648 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u151 151),Z5580,(R Z1173 u151 151),(R Z1173 u151 151)⟩,⟨Z2050,Z6818,Z2050,Z2050⟩,⟨Z2882,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z360,Z4875,Z360,Z360⟩,⟨(R u26 Z1316 26),Z5803,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R Z2290 u100 100) u106 106),(R (R Z6941 u16 16) u80 80),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7581,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z574,Z5046,Z574,Z574⟩,⟨(R u93 Z1496 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z7183 u10 10),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3992,Z7734,Z3992,Z3992⟩⟩,⟨⟨(R u20 Z993 20),(R Z5444 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6714 u10 10),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2760 u62 62),Z7323,(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R (R Z4340 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,(R Z6753 u10 10),Z1836,Z1836⟩,⟨(R Z2812 u39 39),(R (R Z7409 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,(R (R Z5686 u39 39) u103 103),Z1203,Z1203⟩,⟨(R (R (R u42 (R Z2158 u10 10) 42) u46 46) u170 170),(R Z6847 u128 128),(R (R (R u42 (R Z2158 u10 10) 42) u46 46) u170 170),(R (R (R u42 (R Z2158 u10 10) 42) u46 46) u170 170)⟩,⟨Z2999,(R (R Z7486 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z405 u80 80),Z4957,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1395,Z5974,Z1395,Z1395⟩,⟨Z2382,(R Z6991 u128 128),Z2382,Z2382⟩,⟨Z3325,(R Z7642 u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5234,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z7211 u10 10),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z4066,Z7759,Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1119 u30 30) u150 150),(R Z5522 u100 100),(R (R Z1119 u30 30) u150 150),(R (R Z1119 u30 30) u150 150)⟩,⟨(R (R Z1948 u46 46) u166 166),(R (R Z6781 u16 16) u80 80),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨Z2842,(R (R Z7428 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R Z295 u78 78),Z4814,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1219 20),Z5724,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2225,Z6867,Z2225,Z2225⟩,⟨Z3038,Z7519,Z3038,Z3038⟩⟩,⟨⟨Z519,Z4993,Z519,Z519⟩,⟨(R u26 Z1416 26),(R (R Z6043 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2443,(R (R Z7071 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3689,Z7662,Z3689,Z3689⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5269 u39 39) u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),Z6426,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2612 113),(R Z7249 u10 10),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z4206,(R Z7790 u128 128),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,(R Z5550 u100 100),Z1145,Z1145⟩,⟨Z1975,Z6801,Z1975,Z1975⟩,⟨Z2858,(R (R Z7446 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z343,(R (R Z4851 u39 39) u103 103),Z343,Z343⟩,⟨Z1251,(R (R (R Z5763 u39 39) u100 100) u103 103),Z1251,Z1251⟩,⟨Z2247,(R Z6911 u10 10),Z2247,Z2247⟩,⟨(R (R u124 Z3099 124) u128 128),Z7552,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z551,(R Z5017 u100 100),Z551,Z551⟩,⟨(R u29 Z1477 29),Z6146,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z7138,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3855,Z7691,Z3855,Z3855⟩⟩,⟨⟨Z979,Z5303,Z979,Z979⟩,⟨(R u42 Z1723 42),Z6546,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2713 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4251,(R Z7826 u128 128),Z4251,Z4251⟩⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1179,(R (R Z5655 u39 39) u103 103),Z1179,Z1179⟩,⟨Z2071,Z6822,Z2071,Z2071⟩,⟨Z2889,(R (R Z7466 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z369,(R (R Z4882 u39 39) u103 103),Z369,Z369⟩,⟨(R (R (R u26 (R Z1330 u10 10) 26) u30 30) u154 154),Z5813,(R (R (R u26 (R Z1330 u10 10) 26) u30 30) u154 154),(R (R (R u26 (R Z1330 u10 10) 26) u30 30) u154 154)⟩,⟨(R u45 Z2307 45),Z6947,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3234 u191 191),Z7593,(R Z3234 u191 191),(R Z3234 u191 191)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u140 140),Z5208,(R (R (R Z588 u10 10) u16 16) u140 140),(R (R (R Z588 u10 10) u16 16) u140 140)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6258,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2518 113),(R (R (R Z7189 u10 10) u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z4008,Z7739,Z4008,Z4008⟩⟩,⟨⟨(R u20 Z997 20),Z5449,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1820,Z6720,Z1820,Z1820⟩,⟨(R u126 Z2771 126),Z7353,(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5480,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u164 164),(R Z6757 u10 10),(R Z1840 u164 164),(R Z1840 u164 164)⟩,⟨Z2820,(R (R Z7413 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z244,(R (R Z4776 u39 39) u103 103),Z244,Z244⟩,⟨(R u20 Z1207 20),Z5698,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2198,Z6851,Z2198,Z2198⟩,⟨(R Z3022 u60 60),Z7490,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4962,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u45 Z2394 45),Z7011,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3390,Z7646,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u143 143),(R (R Z5250 u39 39) u103 103),(R (R (R Z745 u13 13) u16 16) u143 143),(R (R (R Z745 u13 13) u16 16) u143 143)⟩,⟨(R u93 Z1594 93),Z6362,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R Z7228 u10 10),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z4084 u100 100),Z7770,(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4555 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,Z5527,Z1125,Z1125⟩,⟨Z1954,(R (R Z6785 u16 16) u80 80),Z1954,Z1954⟩,⟨Z2846,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4818 u39 39) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1230,(R (R Z5731 u39 39) u103 103),Z1230,Z1230⟩,⟨Z2232,Z6872,Z2232,Z2232⟩,⟨Z3045,Z7526,Z3045,Z3045⟩⟩,⟨⟨Z531,Z4998,Z531,Z531⟩,⟨(R u26 (R u20 Z1424 20) 26),Z6066,(R u26 (R u20 Z1424 20) 26),(R u26 (R u20 Z1424 20) 26)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u176 176),(R (R Z7076 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u176 176),(R (R (R Z2458 u16 16) u46 46) u176 176)⟩,⟨Z3756,Z7669,Z3756,Z3756⟩⟩,⟨⟨(R u26 (R u20 Z897 20) 26),(R (R Z5277 u39 39) u103 103),(R u26 (R u20 Z897 20) 26),(R u26 (R u20 Z897 20) 26)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6454,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7255 u10 10),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4212,Z7803,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4630 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z5555,Z1154,Z1154⟩,⟨Z2042,Z6807,Z2042,Z2042⟩,⟨Z2867,(R (R Z7451 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z350 u103 103),(R Z4859 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5775 u100 100),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u42 Z2255 42),(R (R Z6933 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7568,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z559,Z5025,Z559,Z559⟩,⟨(R u93 Z1485 93),(R (R (R Z6175 u10 10) u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7173 u10 10) u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3887,Z7698,Z3887,Z3887⟩⟩,⟨⟨(R Z983 u84 84),(R Z5421 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6578,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2726 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4325,(R Z7839 u128 128),Z4325,Z4325⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4718,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1187,Z5662,Z1187,Z1187⟩,⟨(R (R Z2078 u100 100) u103 103),Z6829,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z385,Z4923,Z385,Z385⟩,⟨Z1365,(R (R Z5828 u39 39) u103 103),Z1365,Z1365⟩,⟨(R u109 Z2315 109),Z6954,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7606,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z5213,Z599,Z599⟩,⟨(R u29 Z1556 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7193 u10 10) u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z4018 u39 39) u103 103),Z7743,(R (R Z4018 u39 39) u103 103),(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨(R u20 Z1001 20),Z5455,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1824,Z6724,Z1824,Z1824⟩,⟨Z2776,Z7364,Z2776,Z2776⟩,(R Z4382 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5487 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6766,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2834 u103 103),(R (R Z7419 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z263,Z4799,Z263,Z263⟩,⟨Z1211,(R Z5711 u100 100),Z1211,Z1211⟩,⟨(R Z2212 u171 171),Z6856,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R u124 Z3028 124),(R Z7500 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4969 u100 100),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1408,Z6006,Z1408,Z1408⟩,⟨(R u109 Z2411 109),Z7017,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3613,Z7652,Z3613,Z3613⟩⟩,⟨⟨(R Z772 u80 80),Z5257,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1627 u16 16) u30 30) u160 160),Z6386,(R (R (R Z1627 u16 16) u30 30) u160 160),(R (R (R Z1627 u16 16) u30 30) u160 160)⟩,⟨(R u49 Z2587 49),(R Z7233 u10 10),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z4092 u39 39) u103 103),Z7777,(R (R Z4092 u39 39) u103 103),(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4566 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z5534 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1963,(R (R Z6789 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2850,(R (R Z7437 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z317,Z4838,Z317,Z317⟩,⟨Z1237,Z5743,Z1237,Z1237⟩,⟨Z2238,Z6893,Z2238,Z2238⟩,⟨(R u124 Z3082 124),Z7533,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z542,Z5006,Z542,Z542⟩,⟨Z1445,(R Z6098 u128 128),Z1445,Z1445⟩,⟨Z2472,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2472,Z2472⟩,⟨Z3795,Z7676,Z3795,Z3795⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5284,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6478,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2647 20),(R Z7259 u10 10),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨(R (R Z4224 u39 39) u103 103),Z7808,(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4635 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z5562 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,⟨Z2873,(R (R Z7455 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z354,(R Z4867 u100 100),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5791 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2274 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7574,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z563,(R (R Z5032 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1490 93),(R Z6198 u10 10),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z7177 u10 10),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3976,Z7716,Z3976,Z3976⟩⟩,⟨⟨Z988,Z5426,Z988,Z988⟩,⟨(R Z1788 u39 39),Z6630,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2753,Z7311,Z2753,Z2753⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z178,Z4737,Z178,Z178⟩,⟨Z1195,(R (R Z5672 u39 39) u103 103),Z1195,Z1195⟩,⟨(R Z2082 u100 100),Z6833,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u113 Z2933 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z392,(R (R Z4929 u39 39) u103 103),Z392,Z392⟩,⟨Z1380,Z5856,Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6965,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3272,(R Z7617 u128 128),Z3272,Z3272⟩⟩,⟨⟨Z606,Z5218,Z606,Z606⟩,⟨(R u29 Z1566 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7197 u10 10) u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z4030,Z7749,Z4030,Z4030⟩⟩,⟨⟨(R u20 Z1005 20),Z5460,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1828,Z6735,Z1828,Z1828⟩,⟨(R u126 Z2780 126),(R (R Z7400 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4483 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z1015 20) u148 148),(R Z5468 u100 100),(R (R u20 Z1015 20) u148 148),(R (R u20 Z1015 20) u148 148)⟩,⟨Z1833,(R Z6750 u10 10),Z1833,Z1833⟩,⟨Z2805,(R (R Z7405 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4745,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1200,(R (R Z5681 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2133 u106 106),Z6842,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 (R u26 Z2966 26) 42),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u42 (R u26 Z2966 26) 42),(R u42 (R u26 Z2966 26) 42)⟩⟩,⟨⟨Z402,Z4952,Z402,Z402⟩,⟨Z1389,(R Z5962 u10 10),Z1389,Z1389⟩,⟨(R u109 Z2357 109),(R Z6981 u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3286 u60 60) u62 62),Z7634,(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩,⟨⟨Z615,Z5229,Z615,Z615⟩,⟨(R u93 Z1581 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R Z7203 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z4055,Z7754,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z1943,Z6773,Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R (R Z7425 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z286,Z4808,Z286,Z286⟩,⟨Z1216,Z5719,Z1216,Z1216⟩,⟨Z2222,Z6863,Z2222,Z2222⟩,⟨(R u124 Z3033 124),Z7512,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z512,Z4975,Z512,Z512⟩,⟨Z1413,Z6030,Z1413,Z1413⟩,⟨(R Z2433 u103 103),(R (R Z7068 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3644,(R Z7659 u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u160 160),Z6410,(R (R (R Z1632 u16 16) u30 30) u160 160),(R (R (R Z1632 u16 16) u30 30) u160 160)⟩,⟨(R u113 Z2603 113),(R Z7240 u10 10),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z4195,Z7785,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4591 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5542 u100 100),Z1142,Z1142⟩,⟨Z1972,Z6795,Z1972,Z1972⟩,⟨Z2855,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2855,Z2855⟩⟩,⟨⟨Z332,Z4848,Z332,Z332⟩,⟨(R Z1248 u84 84),(R Z5756 u100 100),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u42 Z2243 42),(R Z6906 u10 10),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3093 124),Z7548,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z547,(R (R (R Z5013 u39 39) u100 100) u103 103),Z547,Z547⟩,⟨(R u29 Z1473 29),Z6122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7101,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3852,Z7688,Z3852,Z3852⟩⟩,⟨⟨Z936,Z5298,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,(R (R Z7293 u16 16) u80 80),Z2681,Z2681⟩,⟨Z4238,Z7821,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4674,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,Z5583,Z1175,Z1175⟩,⟨(R Z2053 u39 39),Z6819,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2885,(R (R Z7461 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z363,(R (R Z4877 u39 39) u103 103),Z363,Z363⟩,⟨(R u26 Z1322 26),Z5806,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2302 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,Z7582,Z3211,Z3211⟩⟩,⟨⟨Z575,Z5047,Z575,Z575⟩,⟨(R (R u93 Z1499 93) u125 125),Z6238,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2515 113),(R Z7184 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3994,Z7735,Z3994,Z3994⟩⟩,⟨⟨(R u20 Z994 20),Z5445,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1815 u100 100),(R (R Z6716 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2762 126),Z7326,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z5475,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,(R Z6754 u10 10),Z1837,Z1837⟩,⟨Z2815,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),Z4772,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,Z5693,Z1204,Z1204⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u170 170),Z6848,(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u170 170),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u170 170)⟩,⟨Z3017,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4958 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5978,Z1396,Z1396⟩,⟨(R u45 Z2383 45),Z6994,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z7643,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5247,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z6350,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R Z7213 u10 10),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4076,(R Z7762 u128 128),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1120 u30 30) u150 150),Z5523,(R (R Z1120 u30 30) u150 150),(R (R Z1120 u30 30) u150 150)⟩,⟨(R (R Z1950 u46 46) u166 166),(R (R Z6782 u16 16) u80 80),(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨Z2843,(R (R Z7429 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z296,Z4815,Z296,Z296⟩,⟨(R u20 Z1220 20),(R (R Z5726 u39 39) u103 103),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2229,(R Z6868 u128 128),Z2229,Z2229⟩,⟨Z3041,Z7522,Z3041,Z3041⟩⟩,⟨⟨Z522,(R (R Z4994 u39 39) u103 103),Z522,Z522⟩,⟨(R u20 Z1418 20),Z6046,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2452,(R (R Z7072 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3690,Z7663,Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),Z6434,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2613 113),(R Z7250 u10 10),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4207,(R Z7793 u128 128),Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4626 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z5551 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1976,Z6804,Z1976,Z1976⟩,⟨Z2859,(R (R Z7447 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z347,Z4854,Z347,Z347⟩,⟨(R Z1252 u84 84),(R (R (R Z5764 u39 39) u100 100) u103 103),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2249,(R (R Z6916 u10 10) u128 128),Z2249,Z2249⟩,⟨(R (R u124 Z3100 124) u128 128),Z7553,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z555,(R Z5020 u100 100),Z555,Z555⟩,⟨(R u29 Z1481 29),Z6154,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2495 49),Z7143,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3857,Z7693,Z3857,Z3857⟩⟩,⟨⟨Z980,Z5306,Z980,Z980⟩,⟨Z1725,Z6554,Z1725,Z1725⟩,⟨(R u113 Z2714 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4252,(R Z7829 u128 128),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4694,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1180,Z5657,Z1180,Z1180⟩,⟨Z2072,Z6823,Z2072,Z2072⟩,⟨(R Z2890 u128 128),(R (R (R Z7467 u16 16) u80 80) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z372,Z4897,Z372,Z372⟩,⟨(R (R (R u26 (R Z1332 u10 10) 26) u30 30) u154 154),(R (R Z5823 u39 39) u103 103),(R (R (R u26 (R Z1332 u10 10) 26) u30 30) u154 154),(R (R (R u26 (R Z1332 u10 10) 26) u30 30) u154 154)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173),Z6948,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u173 173)⟩,⟨(R Z3235 u191 191),(R Z7596 u128 128),(R Z3235 u191 191),(R Z3235 u191 191)⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u140 140),Z5210,(R (R (R Z591 u10 10) u16 16) u140 140),(R (R (R Z591 u10 10) u16 16) u140 140)⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R (R Z7190 u10 10) u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z4010 u100 100),(R Z7740 u128 128),(R Z4010 u100 100),(R Z4010 u100 100)⟩⟩,⟨⟨(R u20 Z998 20),Z5450,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,Z6721,Z1821,Z1821⟩,⟨Z2773,Z7354,Z2773,Z2773⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z6758 u10 10),Z1871,Z1871⟩,⟨Z2822,(R (R Z7415 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z247,Z4779,Z247,Z247⟩,⟨(R u20 Z1208 20),Z5701,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2199,Z6852,Z2199,Z2199⟩,⟨(R Z3023 u60 60),Z7494,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4965,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z5994,Z1405,Z1405⟩,⟨(R u45 Z2395 45),Z7012,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3430,Z7647,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u143 143),Z5252,(R (R (R Z747 u13 13) u16 16) u143 143),(R (R (R Z747 u13 13) u16 16) u143 143)⟩,⟨(R u93 Z1595 93),Z6366,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),(R Z7230 u10 10),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z4088,Z7771,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4556 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5528,Z1127,Z1127⟩,⟨Z1956,(R (R Z6786 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2847,(R (R Z7434 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z300,Z4821,Z300,Z300⟩,⟨Z1231,Z5738,Z1231,Z1231⟩,⟨Z2233,(R Z6873 u128 128),Z2233,Z2233⟩,⟨Z3051,Z7527,Z3051,Z3051⟩⟩,⟨⟨Z536,Z5001,Z536,Z536⟩,⟨(R u26 Z1425 26),Z6070,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u176 176),(R (R Z7077 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u176 176),(R (R (R Z2459 u16 16) u46 46) u176 176)⟩,⟨Z3767,(R Z7672 u128 128),Z3767,Z3767⟩⟩,⟨⟨(R u26 (R u20 Z898 20) 26),Z5279,(R u26 (R u20 Z898 20) 26),(R u26 (R u20 Z898 20) 26)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6458,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2617 113),(R (R Z7256 u10 10) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z4215 u100 100),Z7804,(R Z4215 u100 100),(R Z4215 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4631 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z5558,Z1155,Z1155⟩,⟨Z2043,Z6808,Z2043,Z2043⟩,⟨Z2869,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4860 u39 39) u100 100) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 (R u26 Z1260 26) 29),(R Z5778 u100 100),(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u42 Z2257 42),(R (R Z6934 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7570,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z560,Z5028,Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z6178 u10 10),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z7174 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3888,(R Z7704 u128 128),Z3888,Z3888⟩⟩,⟨⟨(R Z984 u84 84),Z5422,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1761 u100 100),Z6602,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2731 u125 125),(R (R Z7305 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z4326,(R Z7845 u128 128),Z4326,Z4326⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4720,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1190,(R (R (R Z5664 u39 39) u100 100) u103 103),Z1190,Z1190⟩,⟨(R (R Z2079 u100 100) u103 103),Z6830,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4925,Z386,Z386⟩,⟨Z1368,(R (R Z5831 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7607,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z600,(R (R Z5214 u39 39) u103 103),Z600,Z600⟩,⟨(R u29 Z1557 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7194 u10 10) u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z4019 u39 39) u103 103),Z7746,(R (R Z4019 u39 39) u103 103),(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z5456 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,⟨(R u126 Z2777 126),Z7371,(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z5494,Z1096,Z1096⟩,⟨Z1924,Z6769,Z1924,Z1924⟩,⟨Z2835,(R (R Z7421 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u14 Z267 14),Z4802,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u20 Z1212 20),(R Z5712 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,⟨(R u124 Z3029 124),Z7501,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4970,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1409,Z6014,Z1409,Z1409⟩,⟨(R u109 Z2412 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3632,Z7653,Z3632,Z3632⟩⟩,⟨⟨(R Z773 u80 80),(R Z5258 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1628 u30 30) u160 160),Z6394,(R (R Z1628 u30 30) u160 160),(R (R Z1628 u30 30) u160 160)⟩,⟨(R u49 Z2589 49),(R Z7234 u10 10),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z4100,Z7778,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4568 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5536,Z1134,Z1134⟩,⟨Z1966,(R (R Z6791 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2851,(R (R Z7438 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨(R Z323 u39 39),(R Z4839 u100 100),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1241,Z5746,Z1241,Z1241⟩,⟨Z2239,(R Z6901 u10 10),Z2239,Z2239⟩,⟨(R u124 Z3086 124),Z7537,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z543,Z5007,Z543,Z543⟩,⟨(R u124 Z1446 124),(R Z6099 u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2482 u128 128),Z7082,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3811,(R Z7677 u128 128),Z3811,Z3811⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5286 u39 39) u103 103),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6482,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2649 u60 60),(R Z7266 u10 10),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z4231,(R Z7811 u128 128),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4636 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1169 u151 151),(R (R Z5565 u39 39) u103 103),(R Z1169 u151 151),(R Z1169 u151 151)⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,⟨Z2876,(R (R Z7456 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z356,(R (R Z4868 u39 39) u103 103),Z356,Z356⟩,⟨(R u93 Z1299 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2275,(R (R Z6938 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7577 u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z564,(R (R Z5035 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z6206 u10 10),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z7178 u10 10),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3982,(R Z7717 u128 128),Z3982,Z3982⟩⟩,⟨⟨(R u20 Z990 20),Z5427,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1789,Z6658,Z1789,Z1789⟩,⟨(R Z2756 u62 62),Z7313,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z4334⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4739,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1196,Z5674,Z1196,Z1196⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6838 u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2934 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z395,Z4931,Z395,Z395⟩,⟨(R Z1381 u155 155),Z5859,(R Z1381 u155 155),(R Z1381 u155 155)⟩,⟨(R u109 Z2322 109),Z6971,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3273,Z7618,Z3273,Z3273⟩⟩,⟨⟨Z611,Z5221,Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7198 u10 10) u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z4034,Z7750,Z4034,Z4034⟩⟩,⟨⟨(R u20 Z1006 20),Z5463,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1829,Z6736,Z1829,Z1829⟩,⟨Z2783,(R (R Z7401 u16 16) u80 80),Z2783,Z2783⟩,Z4408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29052 ok29052)
