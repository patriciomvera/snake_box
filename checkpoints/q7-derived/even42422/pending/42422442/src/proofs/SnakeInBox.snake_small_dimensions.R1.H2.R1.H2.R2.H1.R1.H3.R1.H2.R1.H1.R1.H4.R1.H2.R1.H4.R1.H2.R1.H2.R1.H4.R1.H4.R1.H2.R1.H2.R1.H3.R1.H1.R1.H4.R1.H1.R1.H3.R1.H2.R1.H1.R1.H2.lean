import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 1153012773601722382) (lf 57349)) (node (lf 128104447402149) (lf 1135030262339436640) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200121478) (lf 9298059832039456702516) (lf 126458200121478) (lf 126458200121478)) (node (lf 13282196222757368004680) (lf 140747891458070) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900812293645844612) (lf 3539297) (lf 1044936278686892054) (lf 900812293645844612)) (node (lf 26941189365801) (lf 7896125283639350624284) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 136352327729216) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017630382) (lf 138005219033136) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 9076843009546522525732) (lf 12013723795)) (node (lf 135801968418967) (lf 9371864816135868874792) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117015867454570696) (lf 129752774959212) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9150697582724241866934) (lf 1071984265065775208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 319523) (lf 918834384642531382) (lf 17181638840) (lf 319523)) (node (lf 12685058221) (lf 9371954890327439704108) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 140754333827084) (lf 17248821465) (lf 17248821465)) (node (lf 9408965512754617893054) (lf 1062968268442927112) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3506485) (lf 9076861011850404134926) (lf 872488965)) (node (lf 11745468587) (lf 6715371533333206204444) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 123157382692916) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 1062939682415673380) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9076861016248450646038) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 9371954881531346681884) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 9150593976835685220424) (lf 14430134419) (lf 14430134419)) (node (lf 13724918087124272316468) (lf 135252279517302) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 810733704834072708) (lf 783720904101576748) (lf 972891879862042662) (lf 810733704834072708)) (node (lf 136901614297257) (lf 6715398563727063498796) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 891797947497889800) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 1099009161364930670) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692598437) (lf 963875879145463872) (lf 9076861042636729712710) (lf 125905692598437)) (node (lf 8523341871) (lf 7896026214343152943150) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1044920335231418382) (lf 1892515) (lf 1892515)) (node (lf 1157563659344150720) (lf 8707538819708075819020) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1044936278552674324) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 7379481341585722294300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 112162400469046) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 936839992360697894) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112710479093893) (lf 3441021) (lf 1044925280483147812) (lf 112710479093893)) (node (lf 134702591025317) (lf 9150359772062875484200) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854691476) (lf 123158993305676) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 1107994370387132486) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870385950048390) (lf 1144008871808360492) (lf 129754720993328) (lf 963870385950048390)) (node (lf 11585104751533025017898) (lf 7527091331768779194412) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2072797) (lf 140747891343368) (lf 2072797) (lf 2072797)) (node (lf 9445854496202495295672) (lf 972859992011096072) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88859811084653856798556166) (lf 112155421147203) (lf 1071984269159415912) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 963865983540903982) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 891797948303196180) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 118759604977676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 8560027923010472411158) (lf 11208351879)) (node (lf 61026184060943) (lf 9297969746852769595420) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480269) (lf 139650191573046) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413527748780) (lf 16845832240) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026924173) (lf 810737553593761820) (lf 9076689887159191650340) (lf 14026924173)) (node (lf 65424633159703) (lf 8264961092519480180776) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1135043453861691470) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672231) (lf 140751448268880) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10537312397) (lf 819754099167117364) (lf 17181638704) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 7896125292435443646508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 891797947766325260) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131228) (lf 118756382998536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 639011) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1876101) (lf 7527091336166825705524) (lf 1876101) (lf 1876101)) (node (lf 6912794663) (lf 137998776008726) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 828743704826249230) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1044936278150021134) (lf 1106053)) (node (lf 101716168319113) (lf 16644333688) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 112162266251316) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 90170355744804) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5033287691) (lf 3309923) (lf 972886381230080022) (lf 5033287691)) (node (lf 1369121227842879528) (lf 9371864809538799108124) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791076936) (lf 9372081002112122585152) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986896979) (lf 138001998348358) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329107) (lf 774711499381112872) (lf 936839987327270950) (lf 1946329107)) (node (lf 135801968320663) (lf 1134999473396236328) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007711) (lf 1130481580922486792) (lf 1007711) (lf 1007711)) (node (lf 66528440393833) (lf 1108013062084804712) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 1008906378532118582) (lf 1108015263054217324) (lf 1368227)) (node (lf 16980091053) (lf 9298276000423524368428) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 738675560569667598) (lf 876645) (lf 876645)) (node (lf 141304358969569) (lf 1153049057083326472) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 972859992816402452) (lf 2483134469)) (node (lf 15772016811) (lf 92369446043676) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 136351522422836) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 1098968479434702884) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 3252619) (lf 747687701318516772) (lf 10537246859)) (node (lf 64324987297813) (lf 9298275991627431346204) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 138551887888456) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 936857584546742342) (lf 16980549875) (lf 16980549875))) (node (node (lf 450583) (lf 864785697394393132) (lf 1044953871946678310) (lf 450583)) (node (lf 136902151184553) (lf 95669054717996) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956932425629850) (lf 118757658787848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956283577) (lf 140754334629998) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 125906229502117) (lf 12885450816) (lf 1044953874765250640) (lf 125906229502117)) (node (lf 17114341567) (lf 9297978763947629002798) (lf 17114341567) (lf 17114341567)) (node (lf 1089999768121016482) (lf 1071941932995690510) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 972891878654083092) (lf 4764803079)) (node (lf 130303739076749) (lf 8264925057125391384604) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1008906378532208694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1044926383417786406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154239499) (lf 3359103) (lf 891813892295540772) (lf 3154239499)) (node (lf 134702322458773) (lf 7527055300772736909352) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 138552156323916) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511271) (lf 118761215713360) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 153933104447496) (lf 864786796906020910) (lf 118760543928368) (lf 153933104447496)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 698139315498287116) (lf 16980353181) (lf 16980353181)) (node (lf 2072827) (lf 828752500516749320) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 13691543628) (lf 1071986468182671468) (lf 96218610196615)) (node (lf 17248559293) (lf 1144009971320078382) (lf 17248559293) (lf 17248559293)) (node (lf 16443547813) (lf 1130531059751780372) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 8707754992490189996044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 828753600967917590) (lf 13356032135)) (node (lf 61026049777679) (lf 8264961085922410414108) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232238784527) (lf 9371846814931498893376) (lf 52232238784527) (lf 52232238784527)) (node (lf 61030076637231) (lf 138002668585008) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1155209) (lf 819740898585133084) (lf 8707800041680603316260) (lf 1155209)) (node (lf 11437512784544503480342) (lf 7527136365566029725736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775440055) (lf 129756868862060) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 157234323701774) (lf 963869287243235380) (lf 1108019656671526960) (lf 157234323701774)) (node (lf 4362575901) (lf 9371864818334892130348) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 118757658820620) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 936849886690279432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241189) (lf 138546787237955) (lf 57727112241189) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 100067638165556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 891797948437413910) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 738668407435853838) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 972891878251429902) (lf 1138823)) (node (lf 828755251310133384) (lf 17046986878) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638012103) (lf 963869282075787316) (lf 15638012103) (lf 15638012103)) (node (lf 128108608430249) (lf 891802896575283236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3309929) (lf 1153035863883120662) (lf 13624270987)) (node (lf 3691421747) (lf 1116978477548552220) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 1135017065582280776) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 16846094520) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557007381) (lf 819747502097350696) (lf 140748628820006) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 9371909852132142661672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 738675560167014408) (lf 1810635) (lf 1810635)) (node (lf 206716307161192) (lf 1130534364192292972) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29140078370853) (lf 1135007172595253302) (lf 972891882009526342) (lf 29140078370853)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 85221681004558) (lf 942147) (lf 942147)) (node (lf 141304224751809) (lf 1153051256106614792) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 7305649324896429572116) (lf 11074084997)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 140748495478820) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3424633) (lf 972868789983297572) (lf 112711552835723)) (node (lf 11363716799950764670996) (lf 6641602578033813061672) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443482329) (lf 13690847308) (lf 16443482329) (lf 16443482329)) (node (lf 16980582645) (lf 1044943975603830854) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659603) (lf 963864884029186092) (lf 140751985229862) (lf 5838659603)) (node (lf 1116998273120780456) (lf 7379508371979579588652) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321693) (lf 1062934733338279944) (lf 6510321693) (lf 6510321693)) (node (lf 141303956185305) (lf 140754334695542) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8412526040113757855906) (lf 1144019869408149568) (lf 1108004269548552272) (lf 8412526040113757855906)) (node (lf 1144019871287656622) (lf 7896071250339426730030) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258149) (lf 140747891392526) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 1153011673955860492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3293515) (lf 1153049057888632852) (lf 2617434119)) (node (lf 1062952877763674252) (lf 9371729701549977747484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480331) (lf 1144014369366589494) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590573) (lf 1071947981182058534) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301723143) (lf 3506559) (lf 1062950678135930916) (lf 5301723143)) (node (lf 9002839869819446395028) (lf 95668786282536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 14362001486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975260759) (lf 1062963871671484496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 18790645768) (lf 963865983540813870) (lf 1044949469739221040) (lf 18790645768)) (node (lf 1564827) (lf 9298023798844391161900) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 738675560435449868) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 1153011673687425032) (lf 2072701) (lf 2072701))) (node (node (lf 127004935774343) (lf 1135019267223158860) (lf 140753998905462) (lf 127004935774343)) (node (lf 614467) (lf 9371909855430677545006) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130534358286712852) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 1153035863212032012) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4899282953) (lf 3391835) (lf 101165136478230) (lf 4899282953)) (node (lf 105015105872015) (lf 7527136358968959959068) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 9150503900445091135552) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538450182190) (lf 138004279394352) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114358739894408) (lf 85767142006812) (lf 1153035864822644772) (lf 114358739894408)) (node (lf 105015777091751) (lf 900812289685913640) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 9372081014206750490710) (lf 15101272279) (lf 15101272279)) (node (lf 135805995245751) (lf 138005085618292) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1288081174635397134) (lf 12080930868) (lf 1044949475108126800) (lf 1288081174635397134)) (node (lf 8389107765) (lf 8265105209906579554348) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818512) (lf 1062934733606715404) (lf 193520556818512) (lf 193520556818512)) (node (lf 115457101795695841518534718) (lf 140749837500424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786647049) (lf 14362001475) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 7527136372163099492404) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 118757658902550) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 972867688995258382) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 1062968268845580302) (lf 1335435)) (node (lf 1044936279962452104) (lf 1144052854756982908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906183) (lf 1144013269854961716) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 118758262923300) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 24740957888523) (lf 3162479) (lf 1108004265656238102) (lf 24740957888523)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 9150548940839411433544) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 138004548485228) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 1116985077504344104) (lf 1062950678270148646) (lf 99516339626117)) (node (lf 101717107974313) (lf 138549740404776) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 85221278351368) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 1108015258960576620) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88255274414891845003001860) (lf 918839888039215168) (lf 1062968272603676742) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 9371756733043346669614) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 1157564759124410560) (lf 6051171644292049518604) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1155205) (lf 3375425) (lf 1062930883168043028) (lf 1155205)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 101166211096614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119757) (lf 3219847) (lf 101166076002340) (lf 11611119757)) (node (lf 103916265447589) (lf 774711500119310376) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 8265105227498765598796) (lf 16443449493) (lf 16443449493)) (node (lf 16712114357) (lf 1071965573368102982) (lf 16712114357) (lf 16712114357))) (node (node (lf 118209782145159) (lf 1116987276527599660) (lf 9076897053841562697766) (lf 118209782145159)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 1098963530357309448) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812360920) (lf 8707493781512778776584) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 13422362691) (lf 1153051260938453072) (lf 1368103)) (node (lf 175926223028284) (lf 918829986730311726) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 1130494775867523092) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 936825693676109836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 828752501456273430) (lf 10134560903)) (node (lf 26941189349415) (lf 7896017197248293535772) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432077) (lf 123157516910646) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413930598572) (lf 1130538757541249062) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 136350381572163) (lf 972886382169604132) (lf 11745222791)) (node (lf 30239992635415) (lf 9150395800859894513704) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1144037459110920270) (lf 122610110881943) (lf 122610110881943)) (node (lf 113038991888536552793096246) (lf 1098992668690514000) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 127557845188656) (lf 1286173)) (node (lf 2056371) (lf 7896107278036934131756) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 85221546786828) (lf 778327) (lf 778327)) (node (lf 114852565098911132447113276) (lf 8707610875103090622472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6715398561535624495238) (lf 117658683621454) (lf 9076870070726705397868) (lf 6715398561535624495238)) (node (lf 1876169) (lf 138550143057966) (lf 1876169) (lf 1876169)) (node (lf 7449927751) (lf 1130493676490096662) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 1153049057351761932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3408225) (lf 140747555078166) (lf 110512261111943)) (node (lf 1071952929991475342) (lf 7896107269240841109532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 12885540928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017663206) (lf 138004682096688) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5570207763) (lf 10940022812) (lf 1108004266595762212) (lf 5570207763)) (node (lf 135802102669479) (lf 9371846801737359360040) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 9372063005305799114848) (lf 136904298930391) (lf 136904298930391)) (node (lf 135805189939383) (lf 17181638779) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843393) (lf 1135006070465912884) (lf 127557845844072) (lf 1843393)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1098963530625744908) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 8560226073697495678984) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920688686960707141640) (lf 1144031961552699459) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 126458200129735) (lf 7527172400960118521908) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 1130533258909286422) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9002749776382260445198) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 118756785651726) (lf 90117)) (node (lf 101716168335497) (lf 1144037461594194016) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 918833285265195060) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 140754333909014) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3162467) (lf 1062950677196406806) (lf 1138699)) (node (lf 35737416622125) (lf 112160655638556) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 138551351017536) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 17181138992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 1144003926019784732) (lf 1153049058962374692) (lf 14161207443)) (node (lf 105015642742935) (lf 963862685006020648) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 698134917183275016) (lf 778333) (lf 778333)) (node (lf 9372063017957162926262) (lf 1130534363923857512) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 352291) (lf 963870386754863158) (lf 1062977067757174888) (lf 352291)) (node (lf 12685058205) (lf 136350985551916) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 698139315632504846) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002361) (lf 1071975467697684488) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1153052356020912142) (lf 1409359877)) (node (lf 11611234443) (lf 7527028272577902870556) (lf 11611234443) (lf 11611234443)) (node (lf 14027399305) (lf 9150593965840568942644) (lf 14027399305) (lf 14027399305)) (node (lf 1117020816129196200) (lf 1130533259848810532) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 1153052356557783062) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 136349911810076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 9298167929425630068808) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 138005219573878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 783720897659125804) (lf 8560226090190170095654) (lf 1237015)) (node (lf 106115288703145) (lf 7379481350381815316524) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1130512367248523272) (lf 1728667) (lf 1728667)) (node (lf 136905775325369) (lf 1130537662861443182) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99517145063557) (lf 1008911880586788928) (lf 1153051260267364422) (lf 99517145063557)) (node (lf 1040447) (lf 8264961095818015064110) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 1130531059349127182) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 738667307924226060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1062950677062189076) (lf 1006706695)) (node (lf 95119232770189) (lf 7527055294175667142684) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9150503894947532996662) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130517866820010022) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 3473789) (lf 1098968476816900132) (lf 112711552966797)) (node (lf 134702591025301) (lf 9371720700947792756776) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 1130538759688732742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117659959222406) (lf 810743601377476654) (lf 130854232637488) (lf 117659959222406)) (node (lf 1564861) (lf 819749695416352812) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 140754333794312) (lf 1810589) (lf 1810589)) (node (lf 2056315) (lf 8707538817509052563464) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120682653817520134) (lf 963882481382768716) (lf 1099005866923688040) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 11677581358) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941733) (lf 1130512368053829652) (lf 1941733) (lf 1941733)) (node (lf 3293449) (lf 1062950676525318156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 9076536757075279380502) (lf 13355835527)) (node (lf 25841409253391) (lf 7527091322972686172188) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 9372062982216054931510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 108862053597232) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 810733699330375708) (lf 1153030367264423972) (lf 1171593)) (node (lf 11437260579116744491030) (lf 100066832859176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976533143) (lf 1144052852273938510) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672215) (lf 140754334384208) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861581) (lf 864790095440904244) (lf 140753058463792) (lf 12684861581)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1130512367516958732) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131196) (lf 1044909887320358920) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384489) (lf 639043) (lf 1384489) (lf 1384489)) (node (lf 125358017413252) (lf 819754093462863924) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040927463) (lf 101165472858134) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 6051207674188580175886) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 140749837549582) (lf 1138821)) (node (lf 128105521160357) (lf 16643981379) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 9150503893848021368884) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 137999715532836) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9814001136676590682123) (lf 3178857) (lf 1153030366324899862) (lf 9814001136676590682123)) (node (lf 1369129474381430824) (lf 963856087936253980) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513262256791060552) (lf 112163608428616) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896691) (lf 114361558589520) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941843) (lf 783718705078321192) (lf 118758396264486) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 8265105207707556298792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844770111562) (lf 698139315229851656) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693419988264583272) (lf 1130538761970434152) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400995) (lf 12215148598) (lf 140753327554668) (lf 1400995)) (node (lf 16980091037) (lf 9372080991117006307372) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 1130493675953225742) (lf 827427) (lf 827427)) (node (lf 141304358969537) (lf 8781713103371979554824) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 6125057704176870785044) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 9150341751067296202780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668971721) (lf 138550545711156) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960523) (lf 1130537657895387172) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988683) (lf 3277175) (lf 828753601907441700) (lf 11610988683)) (node (lf 11363464594523139899412) (lf 9372062967922403770396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2007251) (lf 139651399532616) (lf 2007251) (lf 2007251)) (node (lf 139104664576181) (lf 1130517868967493702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 712727) (lf 918828892922937388) (lf 1062968270456193062) (lf 712727)) (node (lf 864792845495992488) (lf 9297942734051098345516) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 138003205914632) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1108019659154571380) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125905692565637) (lf 1116998271643877440) (lf 1062968273274765392) (lf 125905692565637)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1130534357884059662) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 972867688861040652) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1153035863748902932) (lf 1543626759)) (node (lf 846771849111306380) (lf 95667980976156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 12214452278) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723147) (lf 3383707) (lf 936849888569327652) (lf 5301723147)) (node (lf 6936804533563976614036) (lf 783718699374067752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 139651667968076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69827109511255) (lf 138003206504528) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 18790662164) (lf 900815587817930787) (lf 1062958370958917680) (lf 18790662164)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 7674584199774221926408) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 13690830915) (lf 1108015265201700972) (lf 127005338443943)) (node (lf 17248559289) (lf 117659421818926) (lf 17248559289) (lf 17248559289)) (node (lf 1876133) (lf 1062934734143586324) (lf 1876133) (lf 1876133)) (node (lf 3195149) (lf 1153030365653811212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 972868789043773462) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 918839882334961728) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 14496784432) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026907785) (lf 864780749122306076) (lf 8781587017975575740452) (lf 14026907785)) (node (lf 101717107957927) (lf 864783492666884136) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 138552827412566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775308983) (lf 138004548747372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 157236471185422) (lf 963869282075697204) (lf 140753998102576) (lf 157236471185422)) (node (lf 8389140541) (lf 963864884029276204) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 138003205947404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 118759604944904) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663433) (lf 139646433083459) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 9150404814656219037748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1130512368188047382) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 828752500919402510) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 8781587005880947834894) (lf 1204359)) (node (lf 1044936279962468516) (lf 17046683715) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512009) (lf 1008905279020580916) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 1130512369127571492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3342697) (lf 1044953870872936470) (lf 13624500363)) (node (lf 7717953587) (lf 1134992876326469660) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734856) (lf 1144024264971239496) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 127555698122856) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 900812295390167080) (lf 936849888703545382) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1130493675550572552) (lf 2056413) (lf 2056413)) (node (lf 206716307144808) (lf 1099008061853302892) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 29140078338053) (lf 1135007169977540662) (lf 8707800060372300988486) (lf 29140078338053)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 137998239137806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 1153052355618258952) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122437) (lf 3506491) (lf 7674584206371291693076) (lf 1122437)) (node (lf 59926403964941) (lf 6715389547731715719196) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214667) (lf 7896107283534492270646) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 140754334023716) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3449251) (lf 8560036937906308562980) (lf 10537246853)) (node (lf 101716973740197) (lf 6715389554328785485864) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836757) (lf 1117004865827618892) (lf 14832836757) (lf 14832836757)) (node (lf 139104933028021) (lf 1130531063107223622) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832446984211) (lf 1008900885470511148) (lf 1153049059096592422) (lf 47832446984211)) (node (lf 1116998273120764072) (lf 7527082324569524437036) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369933) (lf 1130533257969762312) (lf 8389369933) (lf 8389369933)) (node (lf 141303956185273) (lf 6051162634893771505672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412490009117514285188) (lf 1144019866924638272) (lf 140751985573968) (lf 8412490009117514285188)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 140754333843470) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 747674507178983436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 9076861015148939018260) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 6715425576528734748700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 8265105215404137693238) (lf 13758980237) (lf 13758980237)) (node (lf 130307497500845) (lf 1130534359494672422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301985295) (lf 3539327) (lf 1107986674409717796) (lf 5301985295)) (node (lf 9002857884217955877012) (lf 9371729708147047514152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1135024762163740750) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 65428660084791) (lf 1130533262801600592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286299) (lf 1008901984982138926) (lf 1062963868517138480) (lf 1286299)) (node (lf 2056383) (lf 9371810775139363586092) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 1130493675819008012) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 747672308155727880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059360903) (lf 1135019264605519939) (lf 9076861061328427384936) (lf 100617059360903)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130537656821645332) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 1044953870201847820) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3539291) (lf 118757322522646) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 7896071240443822080028) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 9298077853035035983936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 129752774836272) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 963859940924637212) (lf 1044953871812460580) (lf 1204243)) (node (lf 105015777091735) (lf 7896107275837910876200) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 136354475212896) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 135254427000950) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1581213) (lf 12080144436) (lf 1071971072872398928) (lf 1581213)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802128) (lf 1130533258238197772) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304358953199) (lf 972886380290555912) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727649128485) (lf 1135024764781297750) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 7896071253637961613364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 8560027918612425900046) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1071975468100337678) (lf 1335443)) (node (lf 1400875) (lf 1144052852273938499) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020816129425608) (lf 138003206144036) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42333143932939) (lf 3285391) (lf 140751985098774) (lf 42333143932939)) (node (lf 16308936883) (lf 9298122869240100470812) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 9298122893429356281928) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 130854233006190) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 1134999476013858856) (lf 1107986674543935526) (lf 10537312389)) (node (lf 136901614297269) (lf 139649252048936) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 137997836484616) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 1130538762238869612) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88255274414894044026257412) (lf 918839882200670272) (lf 1071975471858434118) (lf 88255274414894044026257412)) (node (lf 516151) (lf 7379517380278345973806) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131)) (node (lf 9482770506747171569856) (lf 666609713886167052) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 891813891221798932) (lf 11074183301)) (node (lf 33538393350157) (lf 9297933718055750565916) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772246155) (lf 918834384776822838) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 138001058676774) (lf 1941613) (lf 1941613))) (node (node (lf 13758603405) (lf 3375485) (lf 891802890870849572) (lf 13758603405)) (node (lf 103916265447573) (lf 7895981175048344272936) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007261) (lf 117661435084876) (lf 2007261) (lf 2007261)) (node (lf 16980549861) (lf 1130534361642156102) (lf 16980549861) (lf 16980549861))) (node (node (lf 100065692762246) (lf 1135001675037114412) (lf 114361557975088) (lf 100065692762246)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130537656016338952) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812360888) (lf 972855593964519432) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724216359) (lf 1117002669690388552) (lf 1153052360450097232) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 85222083657748) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 118756651433996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 7305649325995941199894) (lf 11208302727)) (node (lf 26941189349391) (lf 8264952078723155656732) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 140748629696550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95667109314694) (lf 756694358065217564) (lf 8560181053094384680996) (lf 95667109314694)) (node (lf 65424633258023) (lf 7527091329569755938856) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 16643981390) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 1130537660848177232) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1279055281468375052) (lf 1135002774548742190) (lf 129756868476976) (lf 1279055281468375052)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 137998104920076) (lf 8523604047) (lf 8523604047)) (node (lf 141304224719085) (lf 9002758780282980319240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707362447522) (lf 117653516173379) (lf 9076897092324469669996) (lf 8486322024707362447522)) (node (lf 1646725) (lf 139649654702126) (lf 1646725) (lf 1646725)) (node (lf 7449927719) (lf 747682760361295894) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 9076861010750892507148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520453) (lf 3440993) (lf 891813891356016662) (lf 11342520453)) (node (lf 1071961176664260750) (lf 109961632350236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 117660629778496) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 134150821412912) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3422740499) (lf 10469531676) (lf 140751985213476) (lf 3422740499)) (node (lf 135802102669463) (lf 7896125290236420390952) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 9372081019704308629600) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363734) (lf 17181925592) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15033958556) (lf 1144013272338382900) (lf 129756869099628) (lf 15033958556)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1130537656284774412) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099734106302) (lf 8707800026287440527368) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940892388331913224) (lf 15033720928) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 117661167575174) (lf 7896107282434980642868) (lf 117661167575174) (lf 117661167575174)) (node (lf 66527500738633) (lf 1071941933532561430) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 9076536752677232869390) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 140747018207246) (lf 90119)) (node (lf 128105521160359) (lf 1144037459110920259) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 7896125296833490157620) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 747687708499165220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3195235) (lf 1107986673470193686) (lf 1006739467)) (node (lf 35737416622121) (lf 9150503880653881835548) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010252525640) (lf 139650862661696) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1990771) (lf 17181925424) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 9076861023945032040484) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1008898681950814248) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1130480481410842632) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 1099005862830047336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417827) (lf 963870381587324982) (lf 140753059119208) (lf 417827)) (node (lf 16980091061) (lf 138550008840236) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 698140415144149006) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304359002337) (lf 140751984984072) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 6051207677487115059220) (lf 2483101701)) (node (lf 15772000427) (lf 7895963154052764991516) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 9298167918430513791028) (lf 15638143177) (lf 15638143177)) (node (lf 1117020815994978472) (lf 1071946881670430756) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9887797121270128132100) (lf 3195253) (lf 1153055655092715542) (lf 9887797121270128132100)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 9371954905720602493000) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 17181376667) (lf 16712114419) (lf 16712114419))) (node (node (lf 188435) (lf 810742501865848876) (lf 8781587019075087368230) (lf 188435)) (node (lf 136902151184565) (lf 7527055302971760164908) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056395) (lf 936833943771676680) (lf 2056395) (lf 2056395)) (node (lf 141303956283625) (lf 1108016360619688046) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125906229469349) (lf 1008911876090257472) (lf 1153052359779008582) (lf 125906229469349)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1062934733740933134) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1071957876316946452) (lf 1543577607)) (node (lf 130303739125925) (lf 783712102304301084) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504266) (lf 9298077847537477845046) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788191944845590572) (lf 118758397141030) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 1107975676205858852) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 9371954907919625748556) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 140750777180230) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 819750793317302307) (lf 135252279214128) (lf 963870385950048390)) (node (lf 1548467) (lf 7896026213243641315372) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 698136016963354636) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 1153003977105915912) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 1108013066178445416) (lf 88859811120685952352403462)) (node (lf 17248559295) (lf 1116988373153202222) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 936833944576983060) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 140749837533196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 1153011674626949142) (lf 11208417415)) (node (lf 61026049810447) (lf 819740899323330588) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806791) (lf 8265042170506912530496) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 138001997414448) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026924169) (lf 819740897712562204) (lf 972891879727824932) (lf 14026924169)) (node (lf 11437512784544503578646) (lf 9297978760649094119464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 127557845606504) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 918833290969448500) (lf 1108015258624950320) (lf 14832345229)) (node (lf 4362575925) (lf 9150503889449974857772) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 936833944040112140) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 1098953083654111240) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940786663461) (lf 136347495546947) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 7896026217641687826484) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 101165137092630) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 828744804337893390) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 972886380693209102) (lf 1204357)) (node (lf 128104447385737) (lf 16912769148) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399367) (lf 9298077846437966217268) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 101166076878884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3211625) (lf 972891878788300822) (lf 9597722763)) (node (lf 1369129474381414440) (lf 1008892084881047580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027432137) (lf 963880277192065096) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 138002669437008) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 810740302842593320) (lf 1044926379994775590) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 206716307161204) (lf 140754334580840) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1466531) (lf 12214362166) (lf 140753864425588) (lf 1466531)) (node (lf 9298023808193998979228) (lf 7527082325669036064814) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843843) (lf 747682759824424974) (lf 843843) (lf 843843)) (node (lf 141304358772929) (lf 9003074032256896827400) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 738671705970737172) (lf 9463472261)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 139650057355316) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1107975678689460260) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3342711) (lf 7305658340891777351716) (lf 13758472331)) (node (lf 11363716799950764785700) (lf 9372080982320913285148) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728661) (lf 9298276015816687157320) (lf 1728661) (lf 1728661)) (node (lf 16443662517) (lf 118760544624710) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 94568939372588) (lf 1071975469710950438) (lf 5838921751)) (node (lf 1116998273120780468) (lf 9371729710346070769708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 1044920334828765192) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 140753864188020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229436549) (lf 1135012670153392192) (lf 1071975472529522768) (lf 125906229436549)) (node (lf 17114325175) (lf 7527136368864564609070) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 1098963530759962638) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8560027917512914272268) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 140751985082388) (lf 2617368583)) (node (lf 1062952877763674276) (lf 9150368772665060474908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432139) (lf 1116992771199713334) (lf 14027432139) (lf 14027432139)) (node (lf 130307900154029) (lf 1062940781927301158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863536651) (lf 3408255) (lf 118759605174308) (lf 43433863536651)) (node (lf 9002857885867424759972) (lf 7895990182247599030312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 9372081008709192351820) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69827109511223) (lf 1044949473161969744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 153933104447496) (lf 95668451000366) (lf 140750776483888) (lf 153933104447496)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 698140415009931276) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 972867688592605192) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 1117004868713644108) (lf 140753327816812) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 9150548926545760272430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130533258775068692) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 972891878117212172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3490135) (lf 9076545764274534137878) (lf 1122313)) (node (lf 96218744414351) (lf 9297978754052024352796) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556239) (lf 7896125303430559924288) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291503) (lf 16846094384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1712269) (lf 864776894858919964) (lf 9002947946860493013028) (lf 1712269)) (node (lf 101717107957911) (lf 7896071247040891846696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 139652339056726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 130856380489838) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 157236471513110) (lf 1008905283517022260) (lf 118760544862278) (lf 157236471513110)) (node (lf 4094074925) (lf 11543363628) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 1044920335097200652) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902398014) (lf 1044936277747367944) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128487) (lf 1008923970718318659) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 936833944711200790) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 7305649321597894688782) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1153035863346249742) (lf 1335431)) (node (lf 1044928033423917192) (lf 1135043456478969976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013063) (lf 12080234548) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835899561) (lf 936838892849070116) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 1071975468637208598) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 1144000075715428380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 138004280049768) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1008898686447255592) (lf 118759605190694) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 1130537662727225452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88253503491431971867082756) (lf 1144014371850010678) (lf 1153035867104346182) (lf 88253503491431971867082756)) (node (lf 532543) (lf 98967723868206) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 138001058480142) (lf 1892581) (lf 1892581)) (node (lf 141303956119745) (lf 1153055654153191432) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 33538393350181) (lf 7527046286976412385308) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291179273090748661770) (lf 8265042165009354391606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 91269867372582) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 3539321) (lf 9002758795676143108132) (lf 11610988677)) (node (lf 134702591025331) (lf 7379472340983537303592) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007257) (lf 1135019264605536332) (lf 2007257) (lf 2007257)) (node (lf 16712114405) (lf 1062958374113345606) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 11543085091) (lf 9076861025044543668262) (lf 5838921751)) (node (lf 516157) (lf 810742496161595436) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1071941932593037320) (lf 6241755165) (lf 6241755165)) (node (lf 141303956054201) (lf 630578717843881992) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8412526037914533249156) (lf 963880277192015907) (lf 1153049061915164752) (lf 8412526037914533249156)) (node (lf 1441187619047702576) (lf 900815588220796974) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 738675560972320788) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 101164465389580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 6125057705276382412822) (lf 4765048839)) (node (lf 1062952877763625100) (lf 7084360458003596869660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 117659958689846) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1130537658029604902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105863866925062) (lf 98966985793588) (lf 140749837729828) (lf 9961593105863866925062)) (node (lf 9002857885867424645268) (lf 6715425583125804515368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 1144031961552699470) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975162455) (lf 1071971070926241872) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 11678277678) (lf 1071971067906097200) (lf 1269907)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 747682759690207244) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675216444) (lf 828753600028393480) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005875364007) (lf 1144026466477916236) (lf 1153051262549065832) (lf 127005875364007)) (node (lf 1679561) (lf 9371954891426951331886) (lf 1679561) (lf 1679561)) (node (lf 7047274535) (lf 140754333892628) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1062968268711362572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11342520455) (lf 3318163) (lf 1044917583901753366) (lf 11342520455)) (node (lf 855780147877691534) (lf 105563585773596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 9371864829330008408128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485231) (lf 138004547862576) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 963856087936163868) (lf 1062968270321975332) (lf 1543675923)) (node (lf 135802505339063) (lf 109962437656616) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885015) (lf 138553498501216) (lf 16711885015) (lf 16711885015)) (node (lf 140204310323383) (lf 138005219836022) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1843357) (lf 1116991674574110772) (lf 1098992670636671056) (lf 1843357)) (node (lf 8389107757) (lf 9150548925446248644652) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 1071941932861472780) (lf 15101321433) (lf 15101321433)) (node (lf 141304358887647) (lf 1153030365385375752) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 57727112224777) (lf 1135024762163740739) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007083520135) (lf 105565196386356) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 1130531059885998102) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 8707601871202370748430) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 729663413244969092) (lf 3391797) (lf 140751985033230) (lf 729663413244969092)) (node (lf 3154485291) (lf 6346436651858344083484) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 1044925283906158628) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42333143932933) (lf 3309935) (lf 8707908120375079010326) (lf 42333143932933)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 9371909869724328706120) (lf 1728659) (lf 1728659)) (node (lf 68727597867061) (lf 138004682702958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990677) (lf 1144006675268616232) (lf 972886382303821862) (lf 12147990677)) (node (lf 106115288719529) (lf 9372080988917983051816) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 101165472743432) (lf 1826971) (lf 1826971)) (node (lf 141303956299961) (lf 140753327317100) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 99517413531813) (lf 105564055650368) (lf 140751985492038) (lf 99517413531813)) (node (lf 8523341879) (lf 7527091332868290822190) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351)) (node (lf 1157564759124213952) (lf 6051207673089068548108) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1220741) (lf 3440961) (lf 936849887495585812) (lf 1220741)) (node (lf 59926672416781) (lf 6641611578635998052380) (lf 59926672416781) (lf 59926672416781)) (node (lf 128656552321162) (lf 7896125297933001785398) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792478797) (lf 891803996086911014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758734477) (lf 3391869) (lf 936838887815643172) (lf 13758734477)) (node (lf 134702859493557) (lf 8264916056523206393896) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810581) (lf 9150548943038434689100) (lf 1810581) (lf 1810581)) (node (lf 139104664461493) (lf 1098987171132375110) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117657878806662) (lf 1135001672419401772) (lf 14497022000) (lf 117657878806662)) (node (lf 1007679) (lf 9150395803058917769260) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1107970729612066824) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812229816) (lf 8707502788712033533960) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88858040197222780681601030) (lf 1135017068199903304) (lf 1153056758496673872) (lf 88858040197222780681601030)) (node (lf 175926223028272) (lf 112161863598126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908965) (lf 101165472841748) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 1098955282677366796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 7674584207470803320854) (lf 13355786375)) (node (lf 26941189316623) (lf 98966515908636) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 136351656640566) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930401964) (lf 140754334040102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9597722761) (lf 774708756574732316) (lf 8707755005684329529380) (lf 9597722761)) (node (lf 65424633258007) (lf 819747496393097256) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 16912449614) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538391) (lf 1107999867945271376) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1279072875734867988) (lf 1144009973803499566) (lf 130856380121136) (lf 1279072875734867988)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 778319) (lf 101165472776204) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 1153012773199069192) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8486285992611741450374) (lf 123156241842254) (lf 1153056760375722092) (lf 8486285992611741450374)) (node (lf 1876173) (lf 9372062977818008420398) (lf 1876173) (lf 1876173)) (node (lf 7986798663) (lf 1130494776001740822) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 1153052355886694412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490004101) (lf 3490145) (lf 936849887629803542) (lf 13490004101)) (node (lf 1071961176664227982) (lf 9298059818845317169180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 9371909865326282195008) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 138005084799024) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 8781695104366632828964) (lf 10134659219)) (node (lf 100617327796375) (lf 8265060171711282511912) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 139654620758136) (lf 16711950553) (lf 16711950553)) (node (lf 9372063017957968363702) (lf 1062977065811017832) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1335331) (lf 1144013269854871604) (lf 130856380727406) (lf 1335331)) (node (lf 12953559197) (lf 9150593961442522431532) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 1107970729880502284) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099733975230) (lf 1153035862943596552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168335525) (lf 15033172035) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457260597382) (lf 8265042163909842763828) (lf 126457260597382) (lf 126457260597382)) (node (lf 57731139051561) (lf 1130534358420930582) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162407) (lf 1153011674090078222) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 936849887092932622) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 16643981347) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 8265060178308352278580) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 1130494776941264932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033271307) (lf 3260771) (lf 140749837615126) (lf 5033271307)) (node (lf 35737416605737) (lf 9298077833243826683932) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791076940) (lf 9372062987713613070400) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986913395) (lf 108864000450630) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 774711505823563816) (lf 101166210220070) (lf 1220629)) (node (lf 135802505322647) (lf 11274928168) (lf 135802505322647) (lf 135802505322647)) (node (lf 1007709) (lf 698136016694919176) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 1130537662458789992) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 1099008063799459948) (lf 1351843)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1130485979371716622) (lf 843877) (lf 843877)) (node (lf 141304359002305) (lf 8707908112678497615880) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 675621311187435540) (lf 1409392645)) (node (lf 11745452171) (lf 8264898035527627112476) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 9371954894725486215220) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227))) (node (node (lf 9887797121271134789636) (lf 3211639) (lf 1153056754604359702) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 139648446742556) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449555) (lf 136352864600136) (lf 16443449555) (lf 16443449555)) (node (lf 136905641320629) (lf 17181925560) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 188423) (lf 819749701120606252) (lf 1153035864956862502) (lf 188423)) (node (lf 136901614280873) (lf 783720898397323308) (lf 136901614280873) (lf 136901614280873)) (node (lf 1663131) (lf 1130517864806744072) (lf 1663131) (lf 1663131)) (node (lf 141303956283609) (lf 1130538762373087342) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 99517413499013) (lf 12886237248) (lf 1153056757825585222) (lf 99517413499013)) (node (lf 12953575599) (lf 9150404811357684154414) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130533258372415502) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1153030366190682132) (lf 2617319431)) (node (lf 130304812884133) (lf 7895990175650529263644) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052440094493458444) (lf 9371864823832450269238) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13429720636300764741676) (lf 138003206160422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 3539325) (lf 140748494602276) (lf 1171471)) (node (lf 134702859460773) (lf 7379481348182792060968) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 136353133035596) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511283) (lf 140754334302278) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1543675913) (lf 819750800632234030) (lf 17181376560) (lf 1543675913)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 1130481581190922252) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 738665108900970504) (lf 1040507) (lf 1040507))) (node (node (lf 100617059377319) (lf 1008918477656555596) (lf 140753059381352) (lf 100617059377319)) (node (lf 12953559225) (lf 1135002771931119662) (lf 12953559225) (lf 12953559225)) (node (lf 2007269) (lf 1044920335634071572) (lf 2007269) (lf 2007269)) (node (lf 3457291) (lf 972886380558991372) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 747680004737122326) (lf 13355901063)) (node (lf 34637770711055) (lf 7896026204447548293148) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 109964048269376) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438324271) (lf 114359611818032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1712271) (lf 819744752848519196) (lf 8560226089090658467876) (lf 1712271)) (node (lf 11437512780695877238806) (lf 9371765736944066543656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 9371954913417183887446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440087) (lf 138004280311912) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8117414155484147122316) (lf 918833285130903604) (lf 140753461166128) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 9298077842039919706156) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130517865075179532) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 140746615554056) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 138549404860494) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 8264961099116549947444) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 138001058545686) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 6125057700878335901710) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 1153030365788028942) (lf 1335429)) (node (lf 128105521160329) (lf 16912449603) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270279) (lf 9371864822732938641460) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 138001058660388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3228009) (lf 8560226081394077073430) (lf 13624254603)) (node (lf 1466419) (lf 10469621788) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 13422411848) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 14497022107) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329093) (lf 819747494782369827) (lf 1098969576328527910) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 9298122875837170237480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583272) (lf 1071986464089030764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351717) (lf 1116992774085738550) (lf 140753998643318) (lf 1351717)) (node (lf 1564735) (lf 810743595673223214) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 1130494775464869902) (lf 843811) (lf 843811)) (node (lf 141304224751841) (lf 9076861008551869251592) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 828752501322055700) (lf 10000343173)) (node (lf 26941055131685) (lf 9371702679952213475356) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 7527136373262611120182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1130538757407031332) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 3408249) (lf 7674593222366639472676) (lf 112710479093899)) (node (lf 11363716799950764785684) (lf 6420241649148895789096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810649) (lf 1008918473160114252) (lf 1810649) (lf 1810649)) (node (lf 139104933028069) (lf 138003206422598) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 963864889196724268) (lf 1108004266729979942) (lf 3691175955)) (node (lf 1116994424628740264) (lf 6715425585324827770924) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 1130531058946473992) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 140754334679156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6641602578041397330052) (lf 1135012667535679552) (lf 1098997070293794896) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 864786791201767470) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1107970730014720014) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 9002749775282748817420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 8707908119275567382548) (lf 4764852231)) (node (lf 1062944631225090188) (lf 9297942725255005323292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323595) (lf 1135007169977630774) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 1130533259983028262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3441023) (lf 1044936279626416164) (lf 3154239495)) (node (lf 9002857885867424759956) (lf 8264925063722461151272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1008923970718318670) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440148023) (lf 1130531063778312272) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 18790662152) (lf 963865988708352046) (lf 118761215098928) (lf 18790662152)) (node (lf 1564843) (lf 9150449846254446313516) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 1130485979237498892) (lf 6510338127) (lf 6510338127)) (node (lf 2056427) (lf 9002749773083725561864) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 1117004865827602499) (lf 140753462034542) (lf 127005875314855)) (node (lf 581699) (lf 9298122879135705120814) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1071941933398343700) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 8707800028486463782924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4899020807) (lf 3359067) (lf 1153012774138593302) (lf 4899020807)) (node (lf 131403384971431) (lf 9371765730346996776988) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104501263) (lf 112163071557696) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 127553751547952) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1712265) (lf 918823944650850332) (lf 9076734923155465437220) (lf 1712265)) (node (lf 135802102669491) (lf 105564391079976) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 9298276023513268551766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 138004682965102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 157236471513102) (lf 12080021539) (lf 118761215950928) (lf 157236471513102)) (node (lf 4094074909) (lf 1116987273641574444) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1062950676256882696) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 14362632278) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 9371765743541136310324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1130517865746268182) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 7674584203072756809742) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1044953870336065550) (lf 1204363)) (node (lf 1044936279962468488) (lf 1144050655733727352) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 1135006070466002996) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1130517866685792292) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 3244397) (lf 1098997066401480726) (lf 1155085)) (node (lf 12282405043) (lf 8265105201110486532124) (lf 12282405043) (lf 12282405043)) (node (lf 12470512451469747699730) (lf 117661166649416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 129754721378412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 11275624488) (lf 1044936279760633894) (lf 12147925139)) (node (lf 106115288719541) (lf 136350717116456) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 1108015261108060268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274378863047984037892) (lf 1144014369366499382) (lf 1044953874094161990) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 9297969756748374245422) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 1157564759124410592) (lf 1153056753664835592) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 118757188304916) (lf 11074117765)) (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 137999849750566) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3187075) (lf 1153012775078117412) (lf 13758472325)) (node (lf 99517816152213) (lf 7527046293573482151976) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777813) (lf 1144026463994495052) (lf 1777813) (lf 1777813)) (node (lf 136905641205941) (lf 1130533262130511942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782145171) (lf 11544059948) (lf 1153052357631524902) (lf 118209782145171)) (node (lf 499763) (lf 7896017206044386557996) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 1130534357481406472) (lf 8389369885) (lf 8389369885)) (node (lf 136904835801273) (lf 972854494452875272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526040113556504708) (lf 13423108168) (lf 9076861048134287851600) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 109962840309806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 1130493676355878932) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 891789696731316236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 738672805482364950) (lf 9597689991)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 9298122883533751631926) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930598604) (lf 1107976778201088038) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 100066497421366) (lf 7674737337554715590692) (lf 11745222795)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 15033172046) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 1130534362313244752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 11677491246) (lf 140751447654448) (lf 1269899)) (node (lf 1466523) (lf 900814488709169196) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1130494775330652172) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 972868788104249352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005338427527) (lf 1144026463994478659) (lf 1153052362060709992) (lf 127005338427527)) (node (lf 13758963845) (lf 136351119769646) (lf 13758963845) (lf 13758963845)) (node (lf 7986864231) (lf 738675561106538518) (lf 7986864231) (lf 7986864231)) (node (lf 3408153) (lf 140751985016844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 1107967979624464406) (lf 13490004103)) (node (lf 1071961176664260774) (lf 9150449837458353291292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 963875879145553984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 130852286480432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 1071975469576732708) (lf 3422724115)) (node (lf 101717107859607) (lf 9150485872852442087464) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 139653010145376) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 17181638811) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075613) (lf 1135006073083625524) (lf 140751448506448) (lf 15101075613)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1130534357749841932) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887615) (lf 972891877848776712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57727649128457) (lf 1144031964036055126) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023044231) (lf 9371810779537410097204) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 1062934734277804054) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 8781388847497343172622) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1153049057485979662) (lf 1089541)) (node (lf 3020251147) (lf 6420223628153316507676) (lf 3020251147) (lf 3020251147)) (node (lf 14564335817) (lf 9298122882434240004148) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 1130531060825522212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217805837) (lf 3342703) (lf 1153049058022850582) (lf 42334217805837)) (node (lf 16308953267) (lf 9150593952646429409308) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 123158724870216) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 138005085356148) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925125) (lf 783720896249823267) (lf 1153030367398641702) (lf 12147925125)) (node (lf 136902151184567) (lf 6641611587432091074604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 138001058430984) (lf 1728715) (lf 1728715)) (node (lf 136905775456473) (lf 140754334613612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95119098552453) (lf 963875884313002048) (lf 1153049061244076102) (lf 95119098552453)) (node (lf 516143) (lf 819750794927980590) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 118757658837006) (lf 1990887) (lf 1990887)) (node (lf 1157564758855778496) (lf 972859992279531532) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1351813) (lf 3473729) (lf 118759605043220) (lf 1351813)) (node (lf 59926403915789) (lf 6715398554930970476572) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1130512369261789222) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049477) (lf 3416479) (lf 118758262046756) (lf 95118293049477)) (node (lf 101716973625493) (lf 94569274638376) (lf 101716973625493) (lf 101716973625493)) (node (lf 2007189) (lf 9298122895628379537484) (lf 2007189) (lf 2007189)) (node (lf 16980549813) (lf 1130537660177088582) (lf 16980549813) (lf 16980549813))) (node (node (lf 117659959222418) (lf 1144008874291871788) (lf 127555697705008) (lf 117659959222418)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 1130538755527983112) (lf 1810637) (lf 1810637)) (node (lf 9187586568371679461560) (lf 6124985639985762959368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811120685952419553314) (lf 1144024267454660680) (lf 1062977069904658536) (lf 88859811120685952419553314)) (node (lf 175926223011888) (lf 9298077843139431333934) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241445) (lf 138001058529300) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 140746883989516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 972867689532129302) (lf 10134610055)) (node (lf 61026184060967) (lf 9150395794262824747036) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738445) (lf 138550679928886) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 12349300784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 783715955829489692) (lf 9002902910864219226148) (lf 1171597)) (node (lf 34638307581975) (lf 7896026211044618059816) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 17046683726) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538359) (lf 1130538760359821392) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1279072875734867980) (lf 1144009971319988270) (lf 135254426697776) (lf 1279072875734867980)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 1040479) (lf 138001058463756) (lf 1040479) (lf 1040479)) (node (lf 141304224653533) (lf 101164196954120) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322021408760414342) (lf 123151745400899) (lf 9076897093423981297774) (lf 8486322021408760414342)) (node (lf 1679493) (lf 9372080992216517935150) (lf 1679493) (lf 1679493)) (node (lf 7986798631) (lf 85222217875478) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 6051198666989325418510) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490266249) (lf 3514795) (lf 118759605059606) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 918820091125661724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 123158187999296) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663150) (lf 135250333057072) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12013707411) (lf 1116978477548462108) (lf 9003056033251550101540) (lf 12013707411)) (node (lf 135801968418983) (lf 112161460944936) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 139654889193596) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957968232630) (lf 1130533264412213352) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 303139) (lf 864791194952532022) (lf 135254427238518) (lf 303139)) (node (lf 16980123837) (lf 9298167914032467279916) (lf 16980123837) (lf 16980123837)) (node (lf 15101272273) (lf 140747891376140) (lf 15101272273) (lf 15101272273)) (node (lf 9445881521099197104318) (lf 1044953869933412360) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 92919941079177) (lf 1117015863829921888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789254) (lf 109963242962996) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 1107970730551590934) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 972868788506902542) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a4338536d80924dec039936d26f14dee011936ea6f343bc2f08181079e1efc3e287c3117220dc43a8885109e200c1f681c303821b4c12b85930c4e18a49bbd0eb26eb178c33e536da6da4dce82e9371828e4dbe25b9032a6db137c865936b85f604fa9b4c25d03814c0e1e787012606130c87585d907d94d9e1e781810bc2070c1f682d709861c029b2c25701b54d8e0798140a6c316042805345a68a20129afc70709be4d5e9ab8500a6bb04b41f6535b90ea200a9acc73521e14d5e2c090f0a6ab06040e1934703820b5c877825726a717ac3b993030b461a0a26cc4d909ae14a29a8d2cb11154d3e12f81c089db1dcc87844eb89d6145c276534d80d249529a5c49909d14d2634585c70b514d1e170932ca68b20dc4498602a687177426483eca68321d43e1533f80b20202189c5f100ba0ffa188c311069a0c4a99ec5bb0e5a188299dc04b010a001a996c18126594ce612b867ea66f200499ac8a90fa54cce26e83fea6630034004813aa65f002409e532d8baa01440e142d580c60ff2168c2d5068a0b4291ec06924794cae26d83f8a6531084993c5bd0c35050e289850d075a1df209fc143002604fa992c6e5250d4abe1ca8553255d198607e81208cbb19842cb865c9017228440553238ba6181a990c21d04d54c7e2e581b6a63b12b4294531b8d160bd62e386c285df0bd41778360a6330eac185531781fa04f298ac837112548ce2e19232832f05fc014823f032d4c4e3459302a6230474167530f81fa023400e47038e961d243cd46ff8dfe167c381530d83124c2e2f981e0a6130e9c923530791a620d61a0884510694c1617288cf104f22cc41353038bd61dcc37e530189361a5a97fc12109814bf644692fb9172229297cc18b0446007296fc04925bd4bde2f083eb879e0faa97ac3cf00aa0fb2979c29706c14bc61a4835b04954bbe0c485ef0b514bb634087bca5af101c96b52eb840617bc02d81dca5d301cc3fbc7f711721efa973c88f102b22a440a52e58c0a0704971c68111154b7645b8810a5af4b5c96e8072a5c34b2c42e52df879e0fac039884725bb22dc3de52db8816101469152d9844209d2348c5a90e9a1a4429452d7879e06043fe884703861b3c1f652d5884a186a969c5e30c3922f61c983b68f6322f43d892d190f215b2967c393077123061b483b89163230438687b38f6622c2966c7f5259722dc42352c982fe065a3a9c7450ea54b1e13a867ca58b1d141b88752a587178c30d468d8e9a1a32960c7cd0ff11a363468528a57f1afc3b252bd886214b422352afa55e15b295dc74b0aca1bdc3be52b98ef60be413e52b7873604a40b652b5873e034c0b7527f872649fa959c6bb0d5216a2958c3750c861d5a957c3bb255b21f443f88408ecf1d2c1d485630f1a1df42f5837f0a7a1d9c955c62d253d4a9e2b192a6a5531d242a086b10ed14a9e3a5878d254b0ea43bf52a3899e21ac3f652a18a8a1d9a94fc7490eca1d9c34585c10b514a760c380310b920b0410481b4a537001c3d4c7a90f4d4a66319843ca52f1d2c36d877d0a2e1a5a94ac56f0ede4a4e46488768fb322cc3ec5291875e1e02947c5bf0402187a946c18905ee08140ef528b8b9e1822944c5b1032d4a1e1d6877a897712ac25d8528a50b0a7c1b052838a7e118a940c297061949fe1b583baa4fb1374200527b916e222a93cc0fd02811e063a58780a4ef061c01f801ca4eb126429452738822499a938c2210495226645b8898a4df36ac6d48528a4db172c01f83e2a4d722e43fb526989ba10541fd4417882e499e2f383fca4cb137420a83fe81ff03fc1b0409582ae0252931c5ed24c317d413b524b8a6e14c45bf47e9a4961fa292fc66304f511d623a925d8f6a1fba92dc62d0cf1496683c83cb20e1495e3a581e10bde17cc3c052558bea0ff2929c5f303bd49460c481e0a49f040409d524d81fa04ea925c8cb10ed492608d81150039491e110827aa48b17d42005243831217d40f047cd91521f32920ccc10f0a332242bc8cb10ad225e4548896a47f1d243b3523d8bea077a42dc7df10f11ed63da885a901322fc404486d90fe21b2435c7b310d548ee436887f105148e61bd921ea46f207c45987e08ef71d2c3bd52358d3a0dc43aa52338c5a1962918c5eb0cf148be11082768c4b179430d46238c461654312522d8b3e168c33c522b8b2a165c33c5229877e2312913c0970c76487a912c5eb0df948661b79218a4470c541aa827ea443062c0c68360a43f0884128521d887214a290dc749071219543b448838e8a220a90cc7450a6e1a743aa5217872247f290ac8670771484e41d87df917e1f7a908c867076d483e0ce920d8702092a905c83b103b22fc40e520985664802903c1070d321302902c2972401480e1b5836914f94806110838106c147fe29b815c90cf47dc41d47bb8f76219c26751fd85220b92441c5370ea9210e3fa8681916e1ff233fc67f0b3a1a023dcc7b910851e963d288830b252036450880ca3f703f400e51f9893213028fbc8bf117947d641c91f391961fa28f8c8d10fe321fc3f848c9919623228f7c09704a147b61a2830ca3d70e0412651e98b26222c45b8882a3cf0eec3dbc8c9119620e21dfc7b70fc90ef61df833507794796298836902b9478e2a9839502d915ce663847f19b515c62b985030ae1478631c835b0a51) (ReplayFast.packedGroup 6 0x174c86593ed109a21d444890e503c24fac30053ed8f864f7c87781e121ae174c1e783ed2686130c9eb905ca7d707842d793dca6a7078499682d726a54f7e02d82030cd14d560f085d303da4b94875935527be4fa641b8804a7cf1dcc37f538383020f3c3fe884703864e0c1f653e583da42f29f1c43908c54d4e0c081c104ae097c9a990eaa7c3038c3e153598bd64d629efc1e10ba6224c30252e58302097c97253d5a5c618129e7c033084e4cfa9cec5652521494e0c4830924a54d469a88604a713062417c85f303b519a60c48668a6c31cd49b0532b8be24caa98ed213076912f625e931c8f871f0c85e537b8302070a9acc7730df54c2e032818906124c2a9abc161024148f60c4923ca69f14e42c247c3a1ca1f0c9ac90ca9e9706049a747c38f8643947a5937120664d5c26e9388a6af43943e1840f26ad4dc625b90e4a47b0bdc91e536f8baa4da23e1d0e51e9607840fb90d708124dc486587230e5e43bc87693cf112221d43e1936ea6e3432c86b81e11e9610249ea81f726e2417425b903300464dec877939d279e4f7625a90eca79f16bc3849322a73b01240f08409279d4dee9bd939c8cd317cc33453db8c5a1dcc33c53d583c217e410a937120ba01949ea93d98bea49f29eac1e10bf208649b8905d042a3d2c9ea90d6a7af0bdc09f53d58092078420485d3079e0bdc09f84c307da211c45b87bd26df4dbc02481e1081207dc9e9c02300e54d7e9af90eea7a3103c1fe53cf83ee4eb6448937f90ea1f0c039524580d249129b8d3711e954c563e293150c09439e98a87c483c3432c873937f03c14cce3e1828910ea205a26bc0672665078687385bd03c112a6254852883c3078420190e709ae179c30d53678a7e130294ac05d07f943a620183fc8fa701a41fe44d98aa24a5226bc4d726ce439a26bc4d71e96432c87490e689af135c020800921ae078420190e71c2e385487285bd096e0f8c819853f094a4eb42e685e90bc642bc8758181217a07ac12f814703824174400805f11523fbc3e9847101aa02147d4845309b14ebe9d78fa8912b22e444a44d7a1ce4d9c26b53cd80664f2e103808089af435c86584d721c91f3e45b87ce89af439c26b90e9841e0784201862321cd135e0f08403217a3d2c87385bd275a17a485784b72066051c82e90e9001a167470b8e15027a135c00584af07be10f426c50e983d643a29d6d0e703c2100c99350e98bc2012470b8e1507c614fc25284d908a611447d490e9047a4eb47f7825d26d24f2696e8288a75b4eb43fe88b7102202442c5c0db04ae0a2226cc4d90b1614a29d6c5e12743060444f81c105ae095c09d9391802e036a9c4c14720b94e060c093a0905700bc0404685919620ac1a041e183c21a1402e8f4b00ce4e229b9c5e727011a160f090d70d0a4dcc872538b8bca4e429b9c05b215e015c7f790bd00b241740748fa926e64dba9bdc3cb21e14dce07a802727591a160f090d726e642bc2f08f4b26f642f402f8fef008207ac9b487fd116e1ef43428072a6d306040f59368a6f73d2c82e90e526f64dcc86b90af00824e2c03985e1079e1f143e1883710ea213c40183ed025a227a9e3c68b0df54dce7a5937321c94f1623893ab27814dce0329372a78716e49c353c18bb211c41f553bf81a64b7a9dec5a30cf94eee0c4923ca7734cdc06a53b78dd60c429dac37b04954ece37584ea83c307847a590e7219610a410793b1806602029d7c23d21d14eb62f0805503020f3c12e933b0f5e1eb441b8875109e200c1f6813503894eae06a93a9a66a212a9d3c5970cf94e961aa8274a747038c7f753a183820a2c96ed2dd0ff94e7e1a38274a72310a49c8538580724e129b5c4df26d54e7617d8330a73718a432353338bce106499953998b4200729cbc3cf05c24d0c44f935ba6b621329c6c5b9007210449c2c46107c5117e22f84530a514e062de93848b1715d428041e1a1ce07849b3858b271a162c0f185ab260717a430e458ba6ce162a946c6db0b51162e2c5930321c90c16347836085ff0bfc18283608b17162c2c390d700924a342f485e3215e43ac872937b00e61f0c43a880327020702946d0e50b564b520f0d0e7251a07829cac4110c3d221645c88850b25077e0c481dea727179c20893918b7a18829c7c84d0ce621d444e528da1964a349c6d0af271707ac85e528d8bd24a349c4d05d26e243920f0d0e724e607829c3c62d0cb54e16208861a8cd30be40ef41e1a1ce078485793670cd14dde316867c8cd3435c3348685a6f64392334c5e1030201241e7807325be1efc3e287c3117220dc43a8885109e200c1f6889f0382095c34290ef0da6164c313866926ed1a162f081810382095c1e78684a707130c16b814083c3439c0f09367a6fe432a0f0d0e70bd207842dc938321951a162f293670b461a142c986690cfa43aa9c1c2050c390786873927303c14e0612f90bca6ff1ccc878537d8fbe1faa9bcc22906c14db60c085df05c2070a981c5e708320ff20f0d0e921ce435c0f090e4913f06042f081c28ce317a494644ed89da43aa0f0c04926f601cc3e28837109e0f3c9b690af03c243bc9a1905d0bd24a3486541e180924dec03987c5106e227c9b690af109e1c7c0f082f9219507862f4818903c2095c87893030ce217648758773245919c61e783ed09861bfc3b5877321d6)) (q (ReplayFast.packedGroup 6 0x5060f1805907f607848f092bd257e4ae410180e90282119c86d90ad25ca175434084b51116437c9b585af257643822c8c1c110024cd406a808501d23e92079c1e301e63f7c95885910ace1c1c28092569fbf42a497e92a71fbe0b5c93c45918b223e647f945918b2243bc7cc90b2a5fb16441e78fe921523e8c0c0905d254e0214013884f05ae4d8c3d752f7887e12120a0d2bd257203cc2028591216605047d652b1a5ee3fb47f392b120b94bde244885d0d024b2c97b90db20ba42ca97bd2e5215a1644975c5d307d54b96026825d0baa070296bc85109114b562f683fea57f433c20290c8a57b3fcc2028feca5771c2430152b9a176101486052b58ba60fac958d2e109114a9e82e92a5a6b6227a8f6d1ed07994a862c087310a014a3e2c090c6a51349a4280873121c549a62c090e2a4cb119c0a0c25d010a178490d40f39fda3e9c04290ad2176097402680f301aa03f499a814110020b5c0de52578b223fc485f90b121df178412e8ff5a1de41727ccc5d30c12222c44792cb10a20fac242804f087e3e642218ff52063170c1f147d18c2a1c7c39586970b5103ce85d8fed215a40c47d3818104ba0134013808501aa1f4499a8801037a070416b858d028203cc94d502ba5fa1a82054c0a900393f7e2c8902d1fbe40ac929d0eb0bc209748775243a45a4d6291ac5e324b53fde23384651fed486e06a93370381478686c840521e543be42793e9038143b62f781dca06b4ee40e248cb8e62218a45fc2d7027d22e681a8405206122de2fa83fe9167179c1ff48ab8bbe4b5a454c3ad257122862ea92e49137062492b48898e9e4782443c04326dd21fe023936890fb01549cb4875879e4d0a439c17f251121c63a292b090df1d2495f47678ece4a9a432c47f2579218e2de92d48eb31d143ac419b82fe066a0cac17f032906660bf8198838b06040e241bd830206f21f6c3cf07d907060c081c0837f06040df47718e8e1dc23b6c7470ed921163a292348eab1d143aa43e9879e0fa21f7c3cf07dd1d5e3a287568edf1d1c3b747f3908a1fca3f3c8450fcd20de43f887c8fb721fc3ed47af906e1eba3e2c8370f8920b643a882c886b21d421a47ad90ea1eb2426c8751099022e450808a90ab228442a48079142201a40fc8b3103d20be45f882e8f5722fc3d54853917e214a418c8cb1061208e4658822852b226c14a4861913622aa428c8a910c11f2e45c87ca8f4722dc3d145939112164a419c8870b25142e439850a906321bc285482f90e2142a24bc865092d20b64318496886b214421a434190660d0240cc82f06811f1e41883408f5720b41a0429590320a52045c7c70115001e3d580068f471e8c00347ad8f5a001a3d7c7af000d43ae2f0805508ce0faa872c5ed07f1435e02793c0913f015444f50cb830e4c7a85ec18925d542be3a69300832f16d40cb505d80aa4bda819c74925413fbe2ae92b49f531d2c9524e1780ce49a270ac06724c922b62f4928e820b055408246978e9a1a5a115c18b04551de63a587788efb1d2c3be477f8e961dfa0eec18903b9076e0c481da82cf054c0b341b7830e06da0dac187036906c60c381b08367061c0d941d98312076231cc74f0c711d963a487648ec71d243b147618e921d82151c18d054506be0c381ae8ed31d243b4488386ee220a449c06524a519c60328670908f0eb495d480580d2490a3fec5452435164602780551fcd116622c83e289db0d541a7830c83c3078486b84ed009e201212ac49909c907863e1859103c2095486541e18f86104c85787c30b2201640f083fb07fa138427185950bda43ac9f287fd100b4f847f747fd8f8607842ea81811c2a385c026826903821ff445b881100660f8c29f8529217a114c22893af05110956101923c849f093c1a382548b231f0c2c8805b21ca211c40284ec908f1f0c872859100b6417402990d7100b17d420d83fc8f4f104c1fe4591a0ba42bc87287c327461f0c0f0805109da180487785d505c242f40f6932d100a20dc44988ad26ba3ea438490ed0b221ffc45c87a7108e12e48194fa9a7d6180c0f048478f86060407a80e9108e3ea22c8c1e10b224d5436c535d8f86106c02e84c307f54d4e019841301014b960f692e4a4f70174878c5ed07f9180620d84db062513b60f0860121e213b420190e5096a43b4384935e89db439485e84ed24f643ba99dc62d0cad49ee300935503c113b69f590cb21e2180438381e121ae174c3e193df09be0bec85786ff03da4b9427650f18c021c1c0f090d70ba60f3c3e1905d26e240cc07a90cb21ca49ec2ff84b521da1c2487790f127be42bc0c080e301d23fbc7d4802726761eb485e887510064d4a93dd0bd20ba43949f590cb0c0207843e1927b215e4f7c87793558e124f7293dd0d70c021c1c9aa90f0914b174c9c1927b2645180687290bd096e180481947a98b864e12300c7c303c2435c3d4860103da12d487690cb27d606042e983cf01d2038c7d48fef004e021412e81c10ffe4dac45c90ef0f4e1a1c003810b11491ea630081e103da060486b85d3079e1f0c82e80f501c603a47f78fa904ba009c0e0933b0f521ffa423c0272675070e0c085d3079e4c8c44588b70ffa211c9ae81c2a40b0eac90246018f8642bc02d8601080600cc04082032195229645286a08fcb1f941a0887f1065180685781e121ae) (q (ReplayFast.packedGroup 6 0x6d485082bf26e3051c829526581d2499287bc70721ee1402932d26500fe49940f19189040644d48b293a92142014410791d30baa08248828fdb005208dc43987f50d02050481080570382097c8ec926b111a4dc487891a125fa03948db52fd880a1812932d2fd1fb6472c9d792650066109c0405265a2ca010402e805b00ae468489a926520414ebe8b291cb231200cc213808100b644d40f6902f23a54ea67ed91cb279e46248e5916503c608241078203220a474c89a85b1046e17549cb87f50ff249ac3408815111a4b9481080e5236e18141448403080a097c8d091d909ba43929d1c4c30afe14029a8d35107d5416e026905aa72f00a411b92c8a70b130c1f7538389ba4a9a9b8d1cb26df16bc25a91daa6d717240da5369852e0eac18752e785124b9c3045363806202029b0c381243d4d7e02d8080a6bb178c30f53598b7e06ca9a2d26b111a181299bc0e908c54ad623392b4a5fb03bc8db52f780aa17847a552d7a26a19c48c452bfa36e16f422c52bd8bd216fc0ef81dd036a48140d952b98b9606d2921c34f04a144062e581b2a1fb00c40d750f78afa4772876c5d503de070286dc77324853fd62f0805504be11947fa4ffd8ba610141f5884b2596214444590da9ff709cc2f79250896709cc87644a9896612a27f8c6a30b51001e0038ff09f5b21dc2b640079f5a10a40034fad9ff6001c20181e11ffa119c02792b927be03a487b91011f5a177404283eb10964cd406a8257217a43f413090c0a1ef3ff400392b91ff6109c0f08467009e100c2e983eb10964cd407490bf1f56021493480d521ee095c85e52b9800e109c86652a1874a0f32944c56d105e21e2934c04f21ae09849d55253852e0b2a87fc5f303b943e614f90aea1c708a42d450df84c219ca862c59d0cad3fee7fd8ff1800e109c7f84ffb800e3fec21390b09ff7001c214800708063ff40f090eb109e4fa42f0804f07ca437c12e81c5218a04a47fd50df800e109c85f4ffd9ffa001a864c56702f5431645f81c4a0c3178c82ac5b90c393ff6213841321b13fce1d683609fd748b43824fe98a7a1d827f3c059262d3f8e2f684009f3301349294c8d8e3a4f9a189c68b0e2a4d62079c62d2691001e189805b000e4ec41018fea800f0c4c02d93cd0626016c9d881e101e6001c1898c8d0096016c45b81e304064324233807b01d2433486785d31f320fac38390609f3b045c0824c8d80b64ec4101905886273f8c64683131fd640bc7f84c8d9fc6001c07981e11fd2323482a804f08ce04ac1f4884b10a24bdc8564c8d9fd2078423380f3000e3f8c7f390eb109e4fa47ce8ff3191a178402784c9026a071412e90c50b7a4d527f9c1e101e6001c7f48f9d21d6213c9f485e1009e04a40e2825d21713e76875884b266a013c233905704ba035404280e91f393fa67f1927903c2001c7f390c921c61ccc3114fe783c6083c7f384672156013c87790b89fcf083c93c90c8986704ac0948c329fc7001c07990df1fc63f9c7f98fe903da3fe486f82131fe24d847fe50e1825a0fb286fc00701e607849538ffb0256325a86dc4850c0a10fc99b50618a02212c2b392d6a0b702148f04ffba0b6119c8304ff982562bca0a0c25d0381001e0f0800702823f9c02d88b7279a4af20a0c0f3000e3f8c87c81e102823fe481780071fd53fe607980071fc6078487c81410627083c7f54141a57a3fcc02e83130baa00cc25a8ffb01023fe4170870903c616bc9a2932c800f001c02d93cd028140be39b86228283001c02d88b70066020410192bf03c1001e87c80f3000e050481787370a0205e419990db066140d62f0825d2069436e14b84b50b7a12dc9aa82d320cb0d0c18a502fa15643e4953800701e64a8407490652512078423383cf254212dc8638181009609747d2902f010a03d401390b3a5fa0352856c033117316f41f14141800e083c87c92a121a9001e95390f901e60784870804b215a060485990db01d24d7495c8141010a09741e7846701aa4cd4425880107de07140998007004e12dc45c50dba166078487c84b521be03cc870804b01d24d7495c808504ba47840e084670d02436c44585af0c061c1c9348500a16717542f090daa15b42b420290b2a1bf43fc20290dea6bb3eb42028fa6a3c3097490d50f983c2478487c8ff0a3c300cc02d88b70102081c8f050f983c203cc86692a723c2417c2de820f009603a485f8fab010a4d5486c8467216243e42f0825d099203549d483eea6ab17943908620a687213409583eea66f16ac1f15061a0aa013482d906120ae07b48774b9f978204d45cf531f853a0412980d0cf215607b485c52fda66a001a305c3e30b8e1302304c60b0b0e1822958c0f5004e021494d52a780ba0fea93cc05d1165495e21c8094a44738447098528a1c34184202905a9fdb0eac911459186aa0c52234c7ad100503ce01980f2847716e430f4141a1b642b40f690ba81e701640f083fb01e602040f18207041e42e48558feb21921784026825d08ce1642079c059010201641fd81e103c6050407480f304063fac86790c9009e174c2338f9907d61c1c4258851219a12242b3850081e7078c091821301e608ec2338ff108d216047fe44698a020c8409f423ba1b63fb485690bb1f4e1754234804d04ba4b949c08801072a20540b6828923e608ec7efc8390771) (ReplayFast.packedGroup 6 0xafc8509053274249947c780230106033407c9135008e4ea4237d37f1005070e2e5803f036905869328f8f0106033407c9135008e4ea4004806300be4684850816123a610248c493cd036a16ac0e1870706660f2c8ee42678b96107c22c4161819a017c85080090b7e4f340da40f980c212ca066d409019903de2cf93bc819b462482991cb24ca3e3c0a390212572474c9328f8f0046010c0b0913503de46dc03987bd0d0243b40c085d526f6099c06691a1010617b4850806724f90336011804300e61ef496587bf079e4b7c1f6846f019a4a6c07a80f901ee0b9491d84cea36f49947c78083081610248db91a10bda38549ee52b9a4ca3e3c0118161226a408402180830bc64ae488281e727be46848e585e10e6e45940a08803268201cc2039329236d4ae68b2820b0b7e020c2f192651f1e008c0b091352042010c0f593df2342472c2f0873710fe1884401840326fd05869328f8f02c2474c8c48671257e428287bc03b2809162610081b482c343dc04185ef0b1249947c7816126e1476e03282f703bd058687b80830bde05842c4c06503be0bdc8c441618b1243dc9328f8f2042459402190a1097e476c0b0801f004a4ae48824161a4ca3e3c810804322ca43dc2c490a1097e476c0fb80730f7e49ac9b79105007a50644398fdb045a49947c781f702c2048400b80c507aa2bd29b7c58924ca3e3c810804322ca43dc85084bf23b600ec95c51dba3b616bc9328f8f03ee0a94a0b87bf24d64f440cc936ea7a349949e88f8ea82f49947c7807327a300949b7d3cd2209162604185ef24ca16247c742c98076172416481b4a1ef020c2f790f7234201a49e850f7a4ca3e3c8e5941726de49947c784090ba64084021916503ee01cc3de92cb07da130c96f8467236e107c9a0889121ee4c8aa0bc025282d50662d89396a82f5034882541590760ee2a08c81505114f062e98409004a16c4a0751d988061f4e2de861e8b13100c20487d32341020e8ec93a90106474c2c48fdb278250448829165268b16c42e79345272d504e010804300e55046a0887bd0d0247649d492651f1e504c89a804705e24592a09d411268222449e091d90106474c2e793a90c0a16ac2d7803f23b6462416081fd036948f60fe923ca823504485092651f1e504c0208047009244d48d093d92395504e9e092651f1e16247ed8021275201caa08d3c124ca3e3c2c48fdb00424ea4022807323964d0444893c123b2020c8e985cf27524dbc302540fa62a01ca9e0d40f27824282a07c08323a649947c7840b236e10248d08e1723954f069328f8f257f472c0a384b720a5162604191d324ca3e3c2c4840b081246dc8d091cb27fe165425b8e1526e1437e9d4926500e63e3a2c4d3c1275249947c780df2042010c03980df20424afc8d091d90106474c2e793a90f7a4d0444c889122ca18142c485ab21be4ffc23591b6a81b07f48c4540184d243b29e8d3d123954f068ec92bf234249947c78025220a172c9ff91b7278211ac06f9020a7ff103422c53c18106474c9328f8f004a44140119053097e476c2d792bf234247642e793a90c0a223c4288485087e49b49a8c40f23954b5e15f8120a57f476404191d30b9e4ea49328f8f07ca012496b92df003e008c82992bf236e3c6c7fe85af085e12e48ed52d788e2119481080e1236d4afe9328f8f004a44142e58459083e472a78dc5cf08ca4d42459c5bd08421162041c08324ca3e3c45991a11e36478620391e09e37476445991a10bb249947c7804922ca4ea42de8f1b226a097c7fa81c1236e200c210934108b201cc0108fda9e37476445991a10bb249947c7808327523c6c78b80610f92441495f8025278246da3e4c03f0f914afe2de842108b23f6c8b29105049e08dc55a92bd840a462222cc03908b1478607391b69e97011402392d7214122ce041806324e51f2610092bc882f16f49dc42f18bb63d2a041d165275247649328f8f2042010c1309189280e1f2434092cb0f9e4ffc89a85e9040a105c06a8083010a3f6ca0091a100d24eec0ee82f104f608848f08161006a031421f80ed236e22cc039848510a21f028f0d021231249947c791d922ca1f2434093ff226a19c49b8441788d611c48db91a100d2105a3e4d189280e49947c7916500864ea48ec87bd0f9201cc95f8fdb010a503482993df028e468485085d908e219c48f09134a81b4afc7ed8403280e16f401e940507c6441421f823701494afe95f91a127be502e8299409896e472aa03d2651f1e007c0128023220a414ca02c20b0b7e500e15f81b4a8034afc86b53ff8bb621fa9fec5bb0e4a186a9fdc06724cd4fbe2ed802127dd4fe639691daa7eb17649fa53f78842187a9fac021278118e621b8638a7e70a5c18752bf80724afa459d2651f1e100c20391a123964e4c03484f511654fc62f3841126794fbe13493ed80e64fae97681c0a7cf17649e0c46525bd4ea69d493c123a649947c7916503d607c489a9189220a19c401d9371a6e242829f2c7370856188a9f0c5e70e6e106431053dfa4ca3e3c0a390a109ae472a9eec14721414f369328f8f028e462415f9052a78349947c781f722c94ee620883e2a75f17d40ee53a9a4ca3e3c9d4910503e2459295fd2651f1e100c20392bea75349947c79189275244d40f59164a753078c9328f8f22ca07dc8e985bf0ce2)))) (q (q (ReplayFast.packedGroup 6 0x528c7398d592962382411f94b708c600740c485a11c6a4fdc0f194a1032e398c3fa85e100aa1a040e0825701b624b40698d90a7ef062471a85a10b36241c0f493f71cdd52de704823f02aa055ca5684431cce00740c4859b1c6a0f8c21184211a3208540f38906a96305540ab9276a95705540ab94b0a947528c0aa8157295608e411e94b5a4ee3542a59c35b06a24b1a9f6c15701b6095c9f654b1830e0072a57c395077152b60aa815712560072a55c34906b609440aa8157126e0072a54d4a50852529ea5381e503e23452a53ce0503d63442a52d4a503e607b470254a59c3a079472454a382aa055c6b8801d030e388411b834906b6094449b54a187fa527e2098411042952760fe8e96a93705540ab89210039526611c8d50a92f04ac0b5486f8a820e144375165813e057a224c47f0a5a027c0af91650891525629792150ead524e1c882e307725246413883ca91f1d3c3198528a91b062c0c48274a91714c49b85489893213baa43c1cf04295216113827a889314b422454838d561af42d454818aa24684949856ca3430e748d0547f90b615b2a3ec7e90ae151ee25f8166818303040b354798a3e1464274547782de51d63f4856ca8e7150c3c786b128e30e2c3b254478a92511aa37c5c9036d51b61d793cd8dc609f62b2877c84f309f41a7827890e314b49e68870a8d7071c18854698756519e0e3946589da09daa31c7b90a1551862b1878928bf0ebc3bf545d8f6e1db2a2dc5f303b551662978844a8af1284082545586fe48faa29c06103b151461d1855f0edd513e1b6819105614f7e2e281b2a60f041c9ef525f8e8e1b3414893070ed922c645888828ee31dc48f88170901f031c92f426b901e09aaa26c7ab104a0b8a407c7f1101d512e0e38276855b0a4415641b1836251262e485c50ed146862a891a08eb3190c2998758a88f0e2c91f54458a6621c2a21c33f045e0ab2224c431089151063c7943f8d661d92a1ec1d32631505e2ab9416a8770e5c3b644cf90da133aa1cc19d05320b2aa10c53d0712158c3c283ad247e1df43bf864b284150ce05a9432a86f08841d7827aa86b0674165543381560072a18c297059d50be3589428a85b14642315211a4221d528e5c55f239550ae28f8462a8530e243c7853d0ec9509e41387eca84b17bc0ed5423910a2122a10c5eb253d507e464876ea21b079c886541d83a6036413a48b58f7222d2a0dd1f70ea9505e365876ca81b15740698170a817092ca04c5c50369501e1bb85370c761d5aa02c19d05994fe624c84e6a7bf1a6416753dd820e0b429e8c0610039168e2cc85a2a79b23149dec8370ad14ea61049362a4bb02f41284477a4ba11da7f5c5eb1fd54e868f8816ea72b17c41fc53918cde1dba9b8c11102b94d768fb8844a6a30d5412652bd8c862a9293cc7b3119d49961d3827a894f129c29451e187ce13428eec6d70ed9472e1ce91a18d9a1db28c4d22b26b9459642a87e290db21b446851358be24a52882c43d0a51437e3ef87d6a143092c11286569fb713047c7c03d2061168e2d186569e97048c362830e9e33071c13a47c7863a0c7c31145ab965219bc5c344b38b7e06c2219cb6d1962027c54742df81a62b4216cc06707f5058601881b28267107493c40cd8b7a4e52045c5bb23b9020e04180cd02c212cc8e590212342022c2f092bd2269022e2d591e1220a4dc404180cd239640848d08f4b096605849d480c724ca3e3c78c8fdb2142459491e9189040a44d4039817f079e1efc3de926b0d024b2c964889f07d60fb411a822f05be0b6409987c7253610cc0454fdba2ca020c06691cb2042468486f87bd0d024d4402f85ab23c244149b88f4b275249947c7923d1fb6023406d50dfa3c24dc486f45aba31244148e580830966178c2d585b727f2186a8f0c083019a472c81091a124ca47847c75105896644140b051fb80be47ea9b8c4b3280e46228e5c4b3084a472a9a8cf4b27520334041825704e644d495fc5e10381437e7a590dea47b4ba49cb51d984ae0b5c8e9c4c3257d4416882820b23113d2e25992651e963e3a259d2651f1e12cc88291d3008a011c02490a1226a468491e9188a3a7474c8d08083019a4d4481051d3a4ca3e3c8e980232815474e9328f8f23a610242e990df0f7a1a0496591d907d94dbe0308ffaa57f017c9c88144a573017c09e51d9898612cc882816123b24284a0693a9226a49f645f889ea3b305849d4812d2312227c0fe9134a1d304b444f5053804a4ba4a0c44b3a4ca3e3c25991a10092474c9d493c08967033425980df1fb512ce8e980830bda033403190e924ca3e3c012818f02c24ea48b29419043208543fd8ffb26820bdc0398045214105868b284b324ca3e3c04180cd01f244d402393a902c2441401280730f7e49ac829902123b23f6ca0c841123a548ee2d88604a0a7472c8d090530106033407c913524ca3e3c0b09105008e4ea49e0842523a547762f187250c39476606f80cca36f158c3be505389664ea457a44b3819a020c9328f8f080640848d084090966474a810c06321e112ce04185e323b1058604192651f1e0584259840321e2468420491d30bc616fc30f44b38966414c01d85cb036a0afc8c444b382c212cc8d080830bda10049328f8f239613749ee44b3a312020c06680f9226a17840b092651f1e011c9d481c3279a) (q (ReplayFast.packedGroup 6 0xd241ad82510a4e14541ab84631cce110c25a8e7b05a60aa459954e3a65253863988e82a9b7135c1edc1471bbd033e49680cf07b553560778ed09113105487847c784163a5a1edc01f007e00cc01e94991c4234c46e581f107b6222477481471bee1f1c77e88730fea1a040aa9331027a3a5c16b84dd05ee3ad444f8e4c8f8f007c0a38df702a6135c75a804900e6101c76893311d2e15fc3e3817a911307c43df926b259216dc78984b51dd1033e4968033019e222469454d1810a02926bfc5270a2a35fa067c34906b60944496888929b608f429385150066033c6bfc4631a4a066e2218b62819f24b406788890066536c11e801f29aa05fc01e841f1a16066c20f90f11a420f3ca6880e71a0e02146bf54d1809e36a2a63c1e303e634749f28d2c833716d40c7823d032e066c0f194a703e60aa468e85ef1a5a4cf469c4d7fa9c6342a395c5bb0e56186a444c0cf111235fc6b085ed29625384444806d125a007ca4c8d510b6a07c4a6894c69aff2224067892d003e503c6b685e31ad2218c3988d7ea98f52649648d50a62b01240ab80db04e635540f58ef78bc24fb2444c0cf125a007c4448ef7298e012498a940f1b42528c12b82731c9207ac2f081c10ffe49ac0cb803f1c39503e02485ad03ee10242e9940ea62b01241e7823d003e021498a803f007a38746e3817f03e2065ca71c7f50ff21e8c3e6810901414c562d681f70812174c98a9412a98f538c11e8eb103ee53943ff88130512095c01e8dc12946365c9728e3d028e17bc92894c71bd1539629381550a3a1454291815724d6065c93b9222a9c717b4a70c40d07f9534e97694129def222411e806d125a3bdc2218ecd007e07dc0f0941929a31fe440a828904ae528c0784ef78a4e1454231834906b6094411e8b629db3100c20590211d61232e1ed8b54911308f4067892d003e0d241ad82510a4e054c28a83571112063c0bf85b503e24e5c3fa94d11196118c77b83cf009248f42038ed9007a0b4c6e282a914622ccc04d81090f453bdea6885e300da007c77b840301e24084a694ef783e216d49cb87fb26821fe43e6823d247a504c00280a50886366c75484112041232e06785e311964ca477b87331d1d232e2f188cb0e6e218a465c8cb1d49534ea6988630e623b12a69c5150a46538aa68c1f10b6a4e5c3fc87cd0bc608f400f85bb29a60294002923d0806534430d54df9d5a101c76454d383e216d400f844329a6100c2108411247a012475454d3888612d476485e3265253469fe872d1d492226067892d02aa055c44494d124ee534a6dec1111b79534e11e806d06920d6c12885150a460844a7094df29a61cdca71c03d0981537e2f194df1c621ccc99454df8a4e1454a6f54e1847a0d241ad82510a4e145439694d329ae537e2318b62a9af178c99454d38bc6110c99481e0a9a3222411e806d06920d6c12894b1294e2afa9f8c15704e6036a444c88904025342444c0cf02aa055c93b80f900da383407893e51c31033e496835b06a2033c13b94d3111207c401f8a1c9113534c0f1835b06a2033c13b827b0a2a14742938523111224b4007834904a20d5ca6b94df1a0608f4a6a81f31a5a34742f485bd0ce219a42d48d0d1a7a1a5c99e93f10842109469084e71a4a13242328b6aa9bf0d6c1a880cf29bb038c13d54d781c634d2a69c0cf04ae24b4a6994d729b700cc68154d9a4d6204aa6bc23d0512204c935819729ab00fc0198d10a9a70d6c1a880cf04ee095c496801f2962526450e85b525925336a0887f8a9930bdc99854c785ee3a1a50ec03d1b6a16ae0aa81471c1a375c17b813a819f24b41a4835b04a252c4a4c80cf143a16ac68894c3298e4b7470254c7a96228742d594c31a220d241ad8251125a033ca4c801f298e532492894cd29a3081470654cf8aa651daa66cd1104320bdc6eb8147299700f46da54c98b9a17d42f48e111c3a01242d68409281d531e0ab8aaf04c2036c6c454c39a22078ca5381f703ba17a470e45ab943a52c42d581e3294e07c40f981dd0bd234b26d4c0e71a0d16ae6d4834906b6094449694b1019e18a4a4c85b5032e1fe444b864708862054484864505120a3412f94c3087e52640ab85ab01b6366a2d5c34906b609441d9875102a614741a884330b561e0444d877f0dca160c3d054c39b1a039c7204da9943a0d241ad8251125a52c40679499003e354468185b503e24b243fa86811b52530c6aa804705e1530e6a885b5003e07c4964926b111a530c6b682051ab9530e2e78605081235846b4803d27b252ee6a481471a9936a61a4835b04a2055ca5d8aae943b00cc496490984c20a22067d4991c4a033c0198d34819f531c0bf8d75003e054c0f8819712122abc50e87f90ff61f34067803d1b9d033e6ba94c301ce36a404280cf02121eb2a61cd750a4e1454a6154c79aea007c293851503c6065c3fc87cd006600f469a8dcf298a530e2318ed50886530aa62c15502a6051c74d8eed1bf615fc09d831d02f5530e293851d0a2a148c0ab8b25014a032406d926ea983097c0f58aaea5bb097c2ed804705124b740e054bf81ce09eaa5ec0e71b4952ee13080db1a895266a5d94991ae152ee11b823d1c4152e6a5c826104ba3942a5cc5270a3a14542918d8d296f097c93754a382ae036a9fbc0db1b2124b61a4835b04a2149c0aa851502ae) (ReplayFast.packedGroup 6 0x1cb43b2472b869214543955261804a00846a84ab1819e2ac44db4ffb8bc619e2790d2770495360e36d867895630d241ad94b10495248e1058d1c91131cc46a0410d819e0d6c0aa834902ae04344449277049626da444c10d1112100c4918d25080a543c690492391120434201840b0812543c754410d82aa055c93b810d111202640a989231a06344411b81f328321fe46948815051a0ecc0bd85811a81248e0aa815703ee102c2048ec91aca3b540f08ea9046e50643fc88150512097c720818927b200746f6803d028e3712086c88908060264067835b069252c41258ffb081204346b48d6108ae3e3ca89410d83ee0d241ab8ebd021a3894776823708ae3e3c6e784b51e420b4ca62891f85522ac2086ca1d03ee043470c891f1b3d043650e81f706920d5ca748457007a12d4169810d1b6a360c48fc23728325364484410d86b60d4450e827b03ee17e40a9810d046e3624130891f013e04445c6491fa4aa287a086c02103ee49843e5926b2a0a3624042804304c2028448f8923163e043494d52619026051c48482891b0a4f64a5c4ebd83ee149c28e85150a46488c75c8ead046e16c4a0c94e9007a173c3fc926b1b8212d440a888d1d7a0a240a386030e12095c12f8de91d824c2c71e4ffb86920d6ca58824b0132033c1ab8d031a2208dc69494e9007a342c25a8d3905a60aa459d4a1d86b60d440ab80db24c20b52444c15502ae49dc44449b78b8653f2444c9b70132540c0fb85f91112008450e8ffb25aa4fc470c52d5882a2bd492ad255042928762e98049278201cc70c9341112218142d784b51c51222604c81f71ad235442d880252a1a02640fb88891aea173c30290e72a2126de04c950303ee26dc96a8d68936f055c0aa92770132540ca7d8ffb136e53d49f849b78132540ca7d8ffb03ee17e40aa81571c32103c4db8af5003a287410a550fa04203c2a7dc02103ee055c2e9804925be414c0f093f508ce38946c493ed01b609cc7024ffb83ee17e4293851d0a2a148c9119053268a011c02180451d7238f46cb8de901f23fec17b8218a7e307dc8299345008e010c7768e4527e2367aa7ac1f7046e506482987f90086011440a828904ae53d4a518d84a5ab543ca8a8d510b620094a889341112218142e785d1081e35d4a7d84db25a9544603980452a2154560fb950f02aa055c0c3801d0076544e6a481472a2353d46a6550f82aa055c93b950d9aa235849e0c0492781542e0738d24914301544505509810a11c493455078bd64f6aa82c1f32831540e6818099019e0d6c0aa834902ae49dc1258d11046e07cc9a28d350c5a170c0aa81570cb654065ad893707ae0072a7fc03d0cc153f622b9386a9f707dc6be8e2d20a64d1402380431e4a395c9f88daea9e753cc2f785eb1cad53ce79285f31ca1532602483eca7ef18b49774e7b83d2382270ace6707b7170ca6d4099813239bc9fb8e1507b600cc68c43db83ea07bc7048e5f1c6a00ec6dd94c907b5385604c8e6f27ee53cc73580cf06b60d2473d80331a32102c2048e671cc600fc01e8457049636ec70a94f98b3a196aa7ac15509ba04f273dd3f70066026473793f729f2007c7358d1929ea39ec03954f98b6200fc7044e7b8f7e49ac00f803f1cf63822a7bc1a7049553d60aa8049008e01147318e351bbe13740a282f71cbd53ce2e180cea7ef4fdc73554f183c607d472f94031c114fde06793f729d3170c20f94db88ae0f8a9fbc0991cde35640aa81571cce00740c381891c1238d401485b10baa07a49fb8605111a49ac73dc199096e12d46dd82a91cf54fde0c38e0927320d241ab84030816101468c8e63096e12d430083ff1b760b4c73d8e7f09ea0aa4384897491ab16041e5817a813305540ab93f7003a4fdc9cc80cf0b720d6c1a48515030e16941258e6b013210aca7086590e571caca7440999cd60d241ad818704964fdc06785b91ab2399c0c38e0900524e641a4815306ae12dc6dd84b51cf60b4c2db82a911c2249404c88d50c42397a46ac8d502a623840c48e35030e38240be81e329b6066468c87fb01c63644084804d0f594e660aa8157273153be13493c4a9c709dc06d54e18b7210ac30d53f7819e16e401f8033007a382468c94e31cd610949fb94e10c3553b6316861b0fa2187aa6dc04729b6398c2f0840725be119c9f68d90a9d710941a4851508ae4ca4395865d29d31cc43b253f79b7634641ad835102ae17342f185e90bce39dc71a82771cc6011c0a38ddf29d2130c99882d7113e200c42683ef08e24fdaa74c1550279539e35884c0a9c7078c0f38e5f1c6a17a4496ce6b0c43109439b8620819f24b4067803f0066382468c8e6b29c6078c0fa81e71cde397c71a85bd084a1cdca72c5e90c41538e1a4835b04a224b40678e731ab239ac01f8e09047e00f46dd80331a32007c0cb87f90ff61f349a094e31cde53947338443081602940028072a9cb39bc70481970ff64d0468c841f29ca38547318049081201ca70ace1507b553967378e09032e49ac44687f50d0208fc2da8d190a3a0d442e694e50812398c44485f50be238d410a8e7f0f02011c9bd8ac30d9a180aa72ce09047e34640aa8ab5028e521c09d8ddea9c700fc7048e731ab2065c3fa8681007a36ec0198d1929ca536ca718e630bd238d444f814705ae4cc46ef54e59ab239cc704823f1b76))) (q (ReplayFast.packedGroup 6 0x3622518c62d26e9287604c885d06a20d6c13a858b069252c41258005143a168449082370f4e384250ec005119705540ab8033003921761a8835b04ea162ca588005013235846aa8d451aa2079412e815502ae00cc9cc801d07fa01fc485458ba962162c002809906b605541a881570e5609d442e8d551a8a35440f2846704ba2b2c4a6807b003921761ad872b069252c4125858b000a02641a8835b04ea05540ab8033273200742d2867d297224844a682371fed205e1ad835129d51cae07180048b1700140aa81570b1619a60c380310039162e7208d65000a02641ad834906a2092c0f0823703ca038c13a8d9b04ba2abc03d949a87af05540ab8907003904360718274800b0d6c1a88157143a0f5c3958a1d000a349451880991aca04342c5835b069252c41258669040a3a2a334c1e1046e3aa440b851d0a463a2c338866909de37b476e84c91575205e0f881e11d1643dc33884339b8a051c6f643d7943a0014692809902aa055c1eb81f124ee07821ebc3d7019e18b404c810d143a28c42c585e30cfa00146928ea900924b541ad8351086609d477b8e408867033c3168099021a2874518858b0bc619f413980f087af287451880051a4a0264086858b019e0d6c0aa834902ae100ca6f8f210b5501160f585e125bd001602283d725aa10cc23e8099143a10fc0868a310b16033c293835b02aa0d2428e83510a2a148c0ab927704964f0c42e931524463ae40f88237119611ac40988171b2e1f2c935934101b606540398277000a0624050801d022200f46e053158a4e147428a852302ae012423284671c4a49bc0f8823701b601cc12b933290bb21746b052d582aa055c93b926088670f5c51884331ac2101c04c8a1d021a162c96a85d91aea4c5407852d5a5be07ac0f88d551aa2357487b8671297510ce022843f06b605541a4815302ae49dc125843287af011421f8099021a2874518858b019e0d6c0aa834902ae340c6909277049634449e182371a6a11945b6404582aa055c02283d724ee3442716c7cb01490f5e04c80451a0628c4690810d143a162c067835b06921474291818f046e092c1eb81e3294e34740c485e90ce219a468684ef1a7a13249768b6b08ca34d21ebc04506920d6c0c7824b1a06026411b8a311a42043450e858b06a2055c1eb8d3508ca2ae4a0c872ba9c603c21ebc34906b6063c1258099019e043450e8a310b1616e431685e3278619641eb83d50692145430d861f25aa08422d5c5b90e5501160678099021a2874518858b0b72149c1ad81550692147428a852302ae0114201840729be358425b92771b82092c91181f1046e16ac4658eb90e5718b42f186590e56186a465c15712120a249b28d968b57008440980a78f9649ac05381110329011604c8a1d021a28c42c5815502ae01146b085ab03e252d242ec4651ae916ae0aa8157296a012406785b906b60d240c78025049601cc3de87c1259621445588d750c5a4f0c32c83d71aaa43ac2f093ed1a89011602285ab06920d6c0c7824b10ba232ca56485d86920d6c0c7824b02aa055ca8045ab813228740868a310b16033c293835b02aa0d2428e85150a46055ca58824b24462174a5381890b56532c00e485d809200842dc93f500e638943de862d27864b2c32c83d710b938361058e869563119424240458042026450e810d1462162c0aa8157046e01143de92cb24ee149c28e85150a46488c706804910ba081433886691bae21d4716485d8092529c70290eb0bc24fb46c443d78bc605541a4851506ae148c0ab818925de00741eb8ab10c35011604c8a1d021a28c42c5885d0092011c0228e3d1bd219c4743485d813208dc0108a1d021a28c42c5807303d6217471e8e111d0e19c487b92739bd2051c6e0485d813207ac11b8a1d021a28c42c580cf02aa055c939848510ba4b2c1f585cd0bb249dc7028e25297e3832939c09903d608dc0aa815708ca119c93b8e051c4a530c1398d889b9f389474d90f71b9d162e6b68d2d1d9a3ac40248407004205540ab92771c3a07c411b8073247a1f042c3881525be119c2c58da09463043451892731a5a055c0aa8189003a00f46e381471be64f6477254fb828e37caa60c6a30d2d52fe0c4820525d94ca6100861ca5db16e41ab85230c5a41842d4872d0e421a5a92ac07325da0bc2558c6a30d2e1c6c3b24a31a4e60f9450e810d013205540ab8d6d1a5a3b34724802103d6011c5188f0124ee38740788ed9247a161c9f64a31808e07ac0aa815704be0bc44008815051208dc93b8e1c943b28c408693291a5a02646b68ab11e020d6c0aa834906a2055ca5f8a1d04f6368413094c124ee092c70e823724aa2abaa60c1e303d64ebc72454bf882a3b92518c10d26522ac41ad83511d6252fc08693291a5a53040c480991ada033c1ad81550692055c93b8457003a092c01e8a31096a3b92518cdc71c3a08dc0f8817f00920f3c010834902a60d5c78282d30b6e0aa49cb8b33146204243fa809b0f455306558810d26523c0469680991ada0d6c0aa834902ae392493b824b1c3a085411b94c0a6530d6c0aa834902ae3c8499454f59aaa394471e95091b1953ae13b94a2a9cf389470885d925bd53660f88e0ca653033c2dc85150a46115c2108f8f0cb619742ce94eb29ce4ca2a62d2c1014950661028d1ca7e30c6c16752d58e66) (q (ReplayFast.packedGroup 6 0x1a1429887dd02bd3c3e0aa8157031201a400e4bb988224b0a5dac6691c42009473981f1164e369402180730f7a4b2c23390ef25be435c1f48e4d0bba3c3c2618f171e3a0be464648d582a623523e3d2e9259119a60aa815724ee19a46fb94c31ce519a63e38eb5177219a47268123164e36945da8e72a9871f1c75a8bb90cd2393402f80591b4a34c40f58f98976b0d6c1a880c708ce0974035827500ee2ed23e3c0631b4a01746988041177219a4726835b06a21f1c739827504ba07ac563840f1dd11f1e6d28bb90cd239340678d71006e078c3e38efd1d2e39cc12e88871002200c40a9341051201cc116802321960afc6e54bb9977234c4a5ad4c3293b3ba46fb93b9896e4ee25dcd4b10806033c6b8803700ba3ad42028efd041a4d6405e90ac8cd32ee4698805b0cd12ee65dc815502ae101c75a806924ed2ee6a58806100b601a40328da51bee52747398bb91a623a5c87b93b9828e372a5dccd311dfa07dc75a8efd0ba634c4233847b15e24b7c2178023096e372a593c0cf01be35c2067c097164e36949dc94b5177234c406781eb1ce5033e5dc8d31164e369404b80cf0042011c03987bd25961a04031805f1d6a37dca65c5e121c3438444f54b59c9a018400253b9977234c404b93b897732c9c6d28097296919a60aa81570cd12c9e04b94cb1a622c9c2338eb500ba033a593d4db1c9a031c23d85270a2a025c231835b0692054c1a882511ce609d412e8a451772027c59354dba99634c404b805b019d532e063847b012e531e03680f0a77311ec293851508c6101c2058eb51dfa16f49dc8009019d530e203840b1d6a3bf426b8ee8a43709a42ed846b243516360c08681038206f42c6812f0f4552fe06c8004a977157c0b754b580ae033aa51c06329453b662038ed8a95b526411f8e08a95700eca55549b8b5a07bc30254199cce3b541788e40a7db14dc1bb8756a7c3399c2328e62a7b33a0c0f58e5aa79304d436b8dfea78739dc0f58e50a75f3fbc9c3d1f507714e1673784091cc54e0657880d3158d4d966d084051b2d4cd694f933388d6119c75c531580d24eba95ac5370ead202e405883ea53f149c28e85150a46366c93784651b2d472e2338aca9fef36840f68d8c9aff101495a4d399a7238d40fb8e489a7307ac0f78e6e9a6b157c8e591f1256d3436a868d6c9a070084a0741c5880e4fd2050cd190142341c1a4835b038a09440738d031a6208f46bf4923a7b64a7a0e2cd0d000a0284683806300c2017c6818d190012071469c82371fee248c68841c58b72345468c835b06a2078c68e90351a6a09dc12f81c525db1794390861ca06b00542f192ec9a73343400280a11a0e018468a8d19008236a469a85e31a7136a612f93c905e134f62dc801506ae148c2f194ec9a7318b406c867c9a1b00140508d0700c634840308d150bc2017c6868d031a32010400a8d2d03da40d412f8d351b523494202887d1a7a17ac98a862d269234e42d792fd11161a04965889f07da347416b84c3191a350298acda91a4a3464681852706b60d2428a82511a62118c11e819a9b5302846d450359a0e018468a8d191a5a07b40318d210bc2017c0208015001207044008681102a222c48f8d3101b2071481a950b03da178497e8ff50b5e34d469c862d0bd64d2281acd21080a3494a748d28838b343468a8d210a3a0d441ab85231a7a0c5427784c905c22e82050cd031a32001400480a11a4201a468a825d038a40d469681ed25ca200440a891f1a623fdc1445035814234840e28d1d206a16e49f08d28a06b071468c8005014234840348d1504ba0d44063835b04ea340c004834904a234c49ac823d294e2aba0e2cd19000a028469080691a2a09741a880c706b609d46818349038a02846909035082240d42dc80a11a42179c00280670c36179c28e852307f2350438d873109d140d60f180050142348468c80691a2a0974681804100120d240a985151a5a085410b85d525ca200440a9035123e34c42e2938105120ecc116817b036e123c2c182c10eca197248fc23d0511028e936845704a1028606380f1123e028469483cf1a060214002800906b60d241ab80a303fa172ca7484b504a212dc16781b6814700140328d0d1a0634640208d11014600a40bf80f50f461fd4a8294191a594b5e0698ab8923f031c0788d291a063464002800906b60d241ab94e9096e12d41288d311a1634e411e91011a220b4ca63891e9fef08b47fb5035818e03c20e2c2511a6208f459440a19a520f941e78d03010a031c68c800500820d6c1a88d1504ea01ac0c085e104ba03c481a84711a6a19fc96b813f05ae07143ff80a1014712dc68540a18f96009c94d81090142028c116823d046e10fc6988d110b8a4e1a96bc1530afe05ec28e835109be1df41e58d1ca06b09742f0903501aa0b5c99a813f10964e1296ac5ef26ed3fde11b93df1a213c8616084c09b8305540a9802324c24b5c6a44a1d89d24a9a42ec5830ec91cae2cd801c8847170c019842329b5001604c80ef0009026600280990312232a2c5d4cd2a090266395809887af149c28e85150a46358411b92228133162c1a4835b2962092c0028099019e0d4413a885d143a52e451894a51b8200a411b8ef72a0a1fe43e685c300660f5c03f83e3087e53446cb803327321e9a77bcda104ba39226e0ce0504ba) (ReplayFast.packedGroup 6 0x1efc3de87cb2596029443a843f1e1207464918656826336ec0028041025e033c1ad835124c22b2403987bf0f7a49ac9658449079e074413a81d300ca07244878e6f1c3a35b46d08df302fe48f4042929b0b0e04c41f6490f879e0014020812f24c201cc3de92cb0ba60fb45678d891aa2375c0428131026a243c3d14acf825e4f02224ceb11cc60f5c4398e1083a30014224806d042a0744020812f24c2033c6dd8ac900e61ef49658acf1a1a4f046fb4d0da6ee033a567c00500da08540e88065008204bc93080cf1b762b2403987bd259600547378e1d1ada36846f9923d2a1221d42db8f011e1203ce0798f0495934bc40028009270a2b242048a1f943e101c7664ac99d6235842058ea9136e3af2224d26125e236ec002800900da04bc06780f11b82371c2248a1f07ae365c96b8aae943f1024a748ee4889304bc6dd92611b82371c293851d00da03c497880050082054c28a852300e61ef49658dcb089234346fb92228893287c5578ac7092212341b98acf08922b22686d2611b8e4bc400280411a1a414c11b92d71b4137de6c490d71c49372e9308ab929ce08dc6864dc7a70a398c6c88e6f1cee173c23892de9b8301b407892f1136e033a6ddc00500da018c07880050012033c6d6c40d07b5176e2ed82f1038209a46c84da5881a076a6b8c06301e116366cd8ded1aca390469c8021010a09742c64d418b5e1a2c6d64d3980e6504c6e04d318806076e22b926c825f033c0f181db025e35042e28a41000a002449681b5057e34e40328d3103ee53ec6e34d3183b604bc69c81e31a82290400280651a6135066a08e6f03ea38226a0c1f703e23872097c1db025e078c0508d191a5a29040f98d109a63076c0f18ddf1cde07d470485c51482001400494f1028e36ea496ce9303ee397a0edc1e3125a076c2f285b90c3a1c7c747492d83b6078c2dc92ec83b7076c09781e3125a2904050800500ca019c02f8d31206a01c49e18005008234040f58d591b2209a404293c51cc53406a7a8e3483b7078c4968a41025e02840ed85e91a62340446a93d89a03076c2f4892d03c616e45208005001206d409780a11a620b0487b85230a2a13020edc92d03c6290400280090b7206d409780a11a022f0481a861d06364f641ad835100c209ec0ed4d0183c616e44968a41000a00240da812f0142061c1ad835106ae148c1878d011a6201840ed827b0c5a16a435386969a6338e40f58e5e9a03078c82a4a41806e2902496c12f03c62e6c2f4892d1a3a2f046a0492d825e2e6c0f1892d1c1253642f48e31178316e45da492d8bd216e40f181f1125a397a5dac7330c392e6ea538e351c12079c68c4b2788c20312520c5c5049206ca097c12f00b20262097c12f096e29024a5c077013104be4a585b9025e078c1a4851d06ae148c4218a41085a020402b805b00ba12d416781b5164e13d49c584ee964f03bc0038e5f03ca38e2520c12f1d1d252e4a5812f1d25252e097894b1cbe07b471c494b80b60262465c0dd00090fa61348471173d04be0f183e90132016c02c8ddb1bbe07b40f28df31bae43dc94e812e9167075418a43e987d2210e004802d00091cae0aa81570e5519a60aa81570b4a007204cc0ef01d202621f4c3e901de078c33480811196062442146698b86048c0f1835b0a3a0d44291805700b6017413a88430cd240d49aa84ef000e252c0f294b91c82363471e8e57266622ca4a5c51d0246148c277835106b609d47338d911cc638d473b8e7f266609a4459c4c9178119a6a528668908710a4a5486699cde39ec71a43e981de078c1ad851d06a2171494e81b503660afc124800500ae016c13a812f07d218b433f828b0efa145429188d509810fa6002805700b6210c334805d06a20d6c13a83e9000a01046ac8e6f1cc638d473b8085080a53ba421cff71b2119a63348e6687d33fdca5c83e90cd339040f68ecc87d34ccc5e1428b8bd619f2097c5150a4610a481784c0819f033c768812f083e3ba2097c28b025e369402b805f0cd104be4218e4d025e0a2c00480cf1da20d6c1a4835106ae031c1f48df700b2019c6988eb508123bf477488b3096e12d46e58f131296388412982d3055239cc13a825d29322c7a4a5c4b711660d6c1a4894b04a244024a5c35b06920d5c1058251059e432a1f4c0cf1da203bc1f48d3090870a2c02d80650cd3527469843e9a7723ba2097c28b0012033c768835b069219a44218d311482018403480651b4a3ad46fb80ed1ce609446b88021282602143df87bd259604bc55a9101293104be1e78041039a0724097929b0b1e4efc4a5412f825e04c45cd80d307d129060678ed1297a39344218d310cd20a2c5208df700ce3ad42f080cf1da203b47398d7129a621fa520ce4d108634c4334828b0082033c76880ed1ce635c412e8021282602142c6c58d0f7919a60678ed10cd22c9c5208efc964f07dc7394a41851600240678ed11166078c1ad83491ce609440f893591c41210e06794d48cd303bc698448b90864b22145c0cf1da203b400240cf8516033c0748d70851734c4a5a8e9702ae033c6b8803902a60d6c3348349049a031421f8e211ce607c45938da500860094680835100e61efc3de87c124d61a0440a8851176a3ad42458f0f1c9a09d4972814104ba3bf42c381bd05160a24208819905220d9c1c8822f1482))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc03987bd0d020014052806d019e106421080f100c2017ca0c93e725961a040248e51299637ea22bc3e51a0252e495f4045808a4b7c2ec8e50883300542dc862d0bc616a430d86790a3a0d441ab85230db61df49fe869683a3221c052812f019e106473188d50842399c0e88a1f1cee2b24002892308ad2b260678ac90f51287e06781d10842221c20c8e6311aa04bc2ec8a1e83a300840e88d58959302942128e6a943f4f8496f44579cfe1774024807325be1ef423392cb1b22017c22b49238bc64f6c7414421819e221c05283db88420f6a46ac403080e385220cce6b0832100c46a80631b22221c7878e35008e02942f3812f019e34f473b938d1ab2021490d8e6729c213d41fc441991aa018c6c888871e1e38d402380a5025e033c73584191a7a39dc9f785db1ab2200c0e8937e91ab0294067938d0009221e004803900091fee3df87bd24d64b2c1f585870bb24b2471247c381be001222dc3490a2a19e4224c9230891038602381b900e61ef434092cb05e250648758eb8814b033c05280e108061ea2070c0a508b6038473740f3830e00dc00e40e1825e033c0aa815302ae00e423087a9018a08b41248e1d004a038472481891e1e0074758804100c201940398da11be61efc3de926b25964b2486b88750b6e3c0478494f301e50386012806d008e01cc3df87bd24d61a0496485870b6e21fc0e08f051b42095c25a80e1294610ba22dc0a500720294067846108b63c3c46a80a5025e054c0ab80c5045a1f0c43987fb268201cc023804301be36323e1c0cf02ae054c06282491e1e04bc7048e05008e01cc3de8681110e1f0c87648d588b60294067815302ae007c01284610f52031420782491c311f0e3e582572945116e052806d019e116c00f802500461f0c23d846102a6055c06282491b6a1ea425b842e8f8701b4067815302ae11840628249143e1f0a22dc8d50072033c22d8461025e012403987bf24d6033c0a98157018a08b4124887303c2287ea748e1888b704bc067815302ae3aa422d80e1018a365c11682490086384403987f710e5235601c812f11aa1efc03980490086037c6cb48d5a4d611ec036812f019e149c0a9851d0a2a148c0ab84610f52031421784b5045a092443992231c5201242e985af00e6439c97e41d182a6055c0e847cf90e64b341f547cb82a6055c0988d8883a3007c0128e090263118412480c4814b04bc0678005001236ec0528061026207443e58d551c7a39449fa8d0c8f9704bc00280a500c204c40678dbb03a21f2c3e78021004635646b08d751a9222842d784bf1af11f3e2ea80050082002409780cf00e61ef434090ed0f9e097c73192df27c253a473547cf800a010409785d500e61ef4340937b05ae4b2c1a8805f0a3a3ae46fd8eed10fa0fb479284c31d361c8c37f88d50efd1f2e00280411cde35b47248f01004249520e8c00500122b240e88a1f1d6107462048c8c8263029407380cf0c5a0014052805f00c236ec09781d1297e04c47588e491be621f41458f08826336ec05281d1000a0104097813110064d0403980210046352425b8d68826304bc6dd80a5297e033c316800500be01849bb828b026238f46f493471d8104c600280a500be018402080090261115e6ef88751cfd074676c8ecd08123aa2098c12f019e04c401081d1143e39246f9887d1e1107462e6840900e61ef49a092cb1122182430285af03a2376c6f688ab1bfd074643a8ef3096a3caa098cd6d1a9a35546be840910f9035634092cb21c102966dd8005008204bc067813103a23ac47318d971ac2021464694130f7a1a043e792e51c7a029406a825704c24b5475c44498a3a0d441ab85230d2e1d6c3be40a59b2e398c0978d61019e3234a0987bd0d024b9471e87bf0f96008404285c5000a010400a800906ae148c224862d0bde4bbc33e8679039206d40d9822d014a10fc32b84571d8932362058d311d5111266b08d97025e033c75c93331d5234c49f794f504c2033c2e2812f28261f0440a8289045a06cc0fe8e8683a3033c0988dbb000a0104004812f089210242e98d511a72008403992df0f7e1ef49a087cb259622446468d9f03a253a494f41d1808201946c288751b5e174c06785c5025e198c31681d125de350497e4c8d800a019406785c5002a00241ab8523010a119c23881d11bf618b42f792ef0cfa19e40e481b5036608b4052843f0cae380422bd4830ee61a5a0e8c5d300820fb426181b9019e171400a83490a2a21d4a798c8d1a8a3bb4779862d08ae0742646ced51dba3a2c17c8c8d1dc1351600494e9019d34e62e98409025e033c6a28d390f7a4b2c1f584671b6134e669c8d5c9aa310240028009025e033c6a880211ab235146aa8f991b633594a748d689aa301b4002806b0ba61024020812f00e61ef434092cb07da130c6a8927d1b192b3e6d785eb159e36c26a8c4090ba60014020812f00e61ef496583ed09861a04036806b0012354493e8e349aa3174c097840925be119c06792e51a1b3904a748e44889300140208009025e033c7378d6d1b42008450f80730f7a1a042248df300ca39242f0887e889339bc6d08d6d000a04c46dd806d024611240354acf8c5a1dcc33d4449819e002450f95091e0217bc31680410b8a0054224822d0366243e0e4867c8893033c3168085004204bc1a4851500e6) (q (ReplayFast.packedGroup 6 0x432a680c3a323e623242af894d02da1b1409184e8991b0ebc33b81cb245d2b4e29a9164959f14d498e9164959b14d41dc921322c92b2e298836f0ada216ca454ac9a4da1ea41254ac58236059a50fc297023a4fc24a6c3a30ed9252e1bb85370fbe47dc0ae93071105248e0e39318921f155c8ee48d58aae0e5c365945d0779232e2b183ad0ef922262a8856c910f1ae426048758702054c05c92050a26059a421c12923c5205e2a685310ad91fee6b58d690a511f46951816c8f9f0d3c1a1824c8f971564095816c8f83031c0b747bf8ada4a4c3b6466987563c62303c355068a067412645db84ee09ec04693d08b570e049a882cc8b1f14dc0af458d80c24c3223bc655206511762ae877d0ef20e3c331847702dd115e370928c889300dc12481b68867114422e852885d317049fb42e785d20cec1734421808e43b2079c15502ae03ca20cc4db0dfd10462f6867887b71744384860687af0aa40cc423b80aa3c6a0e8c00907f904c69ea81c081431ac43b2404580be036a001c0a10006011469440a18142015c46540a186a20d6c06780450132016c13a807500ba04bc7568e6b1b3e3914211825d23963b22022c0a1008a017404c40f5817a195a050c1d1081e01160228003014204c2022c09901de210c02280a1025e033c1a4835700b6015c11d80f51c7a365c972825d1002205414485c3096a1ea411683d7096e06cc0db8209059d03d609780a1008a03bc11d835100b60d6c02b82750a3a149c02c80cf0a2a148c07a8d9b1b1a36142028ff510fa2b3c93740f5825e028402280ef04760d4402d835b00ae09d402c804101ea0f3c09780cf080a39046f687a903024b9425b8d650ffe4ac46e2423b86a2016c1ad805704ea398c7338d91080a03d603a9380808b01140018d2d01de011475880031a5a39bc097835b06a23b3404c805b00ae03d49b282751dee119c03a8aca8143252c05040f580b6015c7248f991b4102862018045000604bc0508d191a420f6c69280f5047634521edc00301da028211dcf9901be341a07acd2d1a42174c0c48403025e033c0aa815302ae349401c8461003a03140208061096e08b41248d071a163444233802b0f9d011621280cf0b72000c02285e90c3e186c1038888808b033c2dc80450bc610642d5861f0c360014124873701c303a41084045819e16e4001812f06b614741a883570a4609dc07a804503a2015c02c94b900ea08ec31185e50e6e1e0418684ef01c107460018131819e1ea40504045808a033a07ac35b06a209dc1ab85231a32398c73b8e35124603d40028817005a3644334939908e209a430f861b129a1f4207ace6300aa39dc02b80591b22176c6ef84712686200a070cad3159a4f2456240a582aa055c485801c808b1ea40024003819e221c0018045014a03841ed94de81c3033c0018045080601b421087a9096e0014078805f0866101c939404580da01140028063084203c2022c00308061ea40674003819e029444383db0006074444380a5019e011407080f50f7e384401281311d72062409780cf02aa054c0ab8461003a03140208061045a01cc6cb87c104c25042098c0cf014a011407a85e9031216e431684610b52115c32b40f58006038402280cf014a03d47068a4081eb03840018e3d008e074402280cf014a04bc708802500e61ef434082f11d7218b42f180df2965038602280a5271a033a022c06d000a35c4097888703a2000c00280e1008a010400a80cf014a16e40368d61004201cc3de868101e2018471e82f11d7218b42f1813081c301047548f0f00ce018c2c68e8a808b10fc002806d01c235c4002804100060744052812f019e358420c802100e61ef43e0868110a20112070c43f000a010400181d1110e029409780cf0822358401080730f7a1f043408851008a178c07a806100be38f46f48ec527b64db4760404580823ae417884851c7a018499a4003814a01140108023000649846a490f71ab9000e06780a5110e01141ed8025000607442dc812f01c2078423080df0f963e6423392691c0a38940c485e90c5a04c633c8657089216a2070c0cf110e054c0ab8130808b221c05280cf07b6163c022804907ca074444380a5025e033c07087bf01be01cc3de92cb0ff64a7c99a90d71da91fee024812f00e6033c0a981570ff608b459347bf84022902070c0df12460f9496f929f266a0384720458f808a033c05285b90c5a163c32b80bd0cb1163e05285e3019e18b402285b906b60d4422b867d0b13037c977827488b708b414444578bc618b42d3845a889318b41a485150891011600280cf014a221c02280f500be01842f1862d009204bc03987bd25961a0433e867904ae4afc6ed88751cae1dcc72d40f58bc618b41ad8351258e001400a85b90bc618b42d483570a4603d483084570d2e1a9c351858925e2196222bc0150b72178c3168d830b5103d62f1862d121e0012022c8d5009204bc03987bd0d021efc00283cf03a20294293851d0a2a148c022845700ca287c2c3858f0bb235d49378dfb247a021494d80f51b9d287e293851d0a2a148c96f8a1f24de119c76a842b1dd9287e23284711b3610ac6cf4045809201cc3de8681000a01840228a1f08ca0bc4720842b1c89287e02480730f7a4b2c002806112460fb402f86811ca243a46fd49238bb2178472848d58092) (ReplayFast.packedGroup 6 0x208c8f982e302d206e40638274a85b0d544915255a4aa1f829f3c03128dd4c169f393e090430e7436b9305121d1f6e3ed8820a84f0e541da53f58b8a4fd2a0cc1d304e9504617e8274a80b0a741b05401a3e64d629fac03103694fc68f988c91cee0d5440753ef8442489c46687eb101d4f9e3f388c724314f769ee92168d6b1ad43528d88a7c314dc69c53dda9220ed29edc83b1d79489e1bb85370fbe47dc913480f8746203a9ecc7dd1a7135c61cd8d70a7ab165436152278b1e489c3ab518d8d3a46329e8c7df02b94f263f0881f05554f1609a855905ca509c0b653c3903e1fb29e0c19121a94efe2dd86c2a7730e9c1e653a7a46e0aba9d0c8830a6e4e7646283bf1a714e6635a85a8a7230944126938d806e4daa9c5c1f303e23db29c2c037006a0b2a877d0ef10714e061b382409b1319d46c45165870a45943b4537f859e00ec1665379a3e23b329b8c55f074605b29b2c3850d7e15043b45359874652ea9a8c3b923ea3b329a2c64319814d0e1f8842e815f089c0579256a66b1a649ee53338cc6031c13c53198fb21fb2988c5c10cb14c3608c81ad835a0b42983c5f30e014bf60328278a5e33a1c3b752a38ee64a8a976c18b031209da974c1d3287a017c13c52e58aca1e027dad141217208fc7da52dfa84e0b8a96bd4510746157c9d052d583ea3d7a966c2cb241206ca963ced51d991a9e14b86b70d4e359295fc74f26f14a8e137830ca05f167432c421b919240bc3a3839b23e62324a5d92a3018e1a1410d827aa56314fc87452a3873a157c4a682dd02d937063a68dc0a53f09ec13a85ef03bd49d629f9274a51b1acc3c18d0ca4fb126426084f30f5149ce43684caa4df1284294526986ce0eea71cc6bf1c7149863f692558fb2052a91ec9c70039477635c854323b9486e45d87569cef157c1d191f3119239da904c2cb0b920b3a8eec11d21d1472e11987aaa2cb0b342e28e089baf375c1b0510d91a21fc43e550ef91922532876c397077543ae08b82cea1d313d48fc50e38dca0c3a870c8671105432e1cc83a118b53c5e2f18f16a183484c1dc47d18ab21f427b1d0df02a13d1e7a390c1221a3d8a7a3cf4703de07d485450ad912e223a830c05700b609d27a9c7490702365c126851505821da278dcf672222079c86342b387020acc78d4f479e8e07a47a9402d8702069c01650558bde19ea829c3810d7a19443b14e7f8d8a048c73f503583ee07ac88b502f8cc651427fbcddb0fd93d461bb91fe9e97127c36e86a71c1939ee1d1855f1cf65142795cf8903e63d4268ec62d1b2d24b64968d1c9ddb0e8c7764f259eba3d9c0f68f889e3b0a5c1854e6f86ee14dc7374f1b848a0d8278cc05902753c5e2f287809e270d541254d6d8a8635b2784c5e50df93c163f888d112993c062ac83a3121e04d473d4efd8cde335a77bc2b706c13bce41187dc805b00b41254eed844209d491780c70cc63b54a5d45ab835216aa774c27b04ea17bc76ec05b03bd3b6602d930c9dab47c4a284dfb875e37ea768c12905c936362a18d8c9d9b157c95b4ec58a66110c3ab4ec1a8b620140ec806509d53af61c883b89bd3041c6f44eb9844a093275ac29901fa0b2a758c35505a53ab61b587549d531bdc3c04e9b833a093a74bc677252137ee33b86751bf5050e3c186e502861d92749c75b05a13a2e2ad93909d0f35f44694e7f929a39ee8f8816c9cef25347a5816c9ce706346ff480fa8a2203ca5d4e6f8eae48a42c74e6b8a1a50b2733c74f044a0d82731c5f9042d37de0618df69cbf0a3c3424e5b82aa0a649004e578a6e0ddc0ae92291105394603281dc9c9b044c08c801c9c93157495b4e45a3ea05a2720c6990e1938f61ca93870f9538e61c193109c6b18b41264e2987020d5415b824a9c4b47cc7f78cd69c4316549d34e1d825a052a70cc355068e0d6c6e54e1586aa0d1c1664e118256314a706c29b0d2d382616682cf007606ca4fdc9fb0b513816371939c9bff0a6400e4dfb87024804910829b0b5109ae7f7839f04d537de2a381669bdb29041694de98d320b4a6edc7d9029d361637a8d849b8f09dc6e3827a9baf10dc21c822a9b9f0ebc3a586f50dde372e91090e306c137161c98dc49b8f01840ef4dc587222e8a6e0c29b06c136ee2cc85950e0136d644b87f89b630d8491082250b51365e1c08d969137019444d4dafa70e4ada6d0d1f50769367e1108381000648241254d9b834e093a6cbc24d1b230acc1b04d8d823a059a6c4c6770b51094e15982529b0b1bbc2d44d83844a18e26bec7b9077135e61ca816e9aeb19d431c4d71826a15640b64d6d8702047406181669ad7069410c4d69844247aa6b2c5a90dd2075418646e98dbe1ba42d44d61833a08626aec221049935662a3947a89b31d1c26c423b880a08ea6aac04d243535462ea949a9a9b0daca4a4d4986da510a6a2c4051e3535062e992fc943f1ae450f43db8b5e0f6a1ebc5b707ad2ee62de8bb89a7b1564a4b46218b7a188269cc36f26e134c61c094049a5b07cc9a24d2583ea4f02690c047280105060268140905b0f4c416449787a6125a14ac185052910d61e8843495a70dcc569494d8abe2532487c39d121d163e1bb858e9a33015495f40cd8bce03323acc3750eb134560f692e4889317142244d11807e4402686c54928e1342e21490ac916f01a445b4d07807e))) (q (ReplayFast.packedGroup 6 0xe6c6c855a18f261d928fcc53909e247e2129c38106aa094a9becf5126fa05b2acfcd3926fa1f2a410c29110415006a0083bc9afb35f4440559d8d6655f29ccc3b927322102a89c7912a251dee1d7877aab37179c1fc52ada55a52ca949d2930ae118e63248638ab33193c35d8768ab2f0e8ca0b559586ca0ee2ac9c787108d56462a6856cab130dbc0ae551d8d961342a45c3a10f7d35fe0278d7e96a30da45a8541f87125472989c715262535d61148d749d170e847454a1f8706287a1ebc02b07ad128e1b7948a85430a8425152ed86b6000c31d834904a1229602a88a48bb74bb42ed525f873a497a455c055115545761799478a2470da4ac4503583e607948914f4d9e9a40d2573d2b715cd16ae2dd85aaa25b1bac27250038aa2507c2b64fffa25a3ffc80d825f200544b6896915d2215563e1ba8754ab1b0dcc0af4b5186e62d42ac5c01100120312ac4d0c102bd561e25a82ceab0b48a4a225583872a1f2a8f7c94b0b1e0d548f7469785361ab434b48c1872a2302ac0c8790add1fa63f4856eaacf17d42d4489391261392ab2d56722793d5eab28f7f03da3d5a288c51f0a221302abfc37302b955f61c28768a77b4ef4468541fa83e21daabdc34d06860b32abcc5712aef4ab41de556b830e55aaabac5490ed155ce27f842eaae33d1c15c8e711a3607bc71b5543aa863982ab7c355052e371a5a8c37716a10a660068299022e4b326c6c3831b193e7624e8f9c828b12740a244b1853612c2566c3731599550e68f81f71d293db67b69542aadb0da40af556b83160932876c36b21d9218643086d8aad318ec00142b5870a1d240a9854906c20ad43b44fcf847208dc7e755679ed607dc8bc556583d607dc894479b86461e6aab1d1f524d148461cb9210a1331b3c84c4acf86e60a1c5675561870a520c3b447bf8aa21efa81ad0bf2216079c7b04f6da06a3db40f68f549edb40d47b64f4daac23d5c0f28f4caac307c40f590b0aabf1b041f1555d873e3642aa5c1872a95556e93682d0aab30f8c00785a8aaaf4e1406255559ae2267aaa9c0b700393e7614c8f9caaa304fc082554f8d820b32543c52f0a6214b454344b18d5a42ba253c4b1094d43ae35690ea9b630e046d84b4f86861e0253bcc71169e2b4c53b554d869a0412aa5c189042155261cf8bacaa8f46448d484091eed536e1d686ef29b551d61b583b894770da41b3836b14751fa63f4816c9b23154ca3a816c85730ae46c84ff38e960a5c7f9554586aa0d1c1695543a20e3d7c0f7913eaa83017c0308f1caa7f0d9c1b5893a98e714bc2968c72aa7b47cc95b553b8706054c6ffd2211bfe0d82a9cc5530add44b6130825d22594576134915ca4230dac9084fbb9f7608fc85f55378aa60e54a9ac56f0fd205baa99d38702dd445689e911504be45f2a3bc553072a51da81bd0731ec2051c81b5399906e15c275ac19d1d69203e46491f304420eac4074263873e098a352c6a5273154c6569921324d151c62a09470904704ac1cf8822aa5f0e7c3e5549d8be2139a097c515293a04baa73c54125661d9295ac3770fbe47dc2c792b5012e539aa96c12b104749843e54263a3e6208c342816904c60b8aa95c4991a0154a614894faaa4f0d841758274aa4b1b3c60d549186fa5242708c1291c21540e1cd95028b93172436155238642071c2768668aa370c04a8d53dd87224f72a90c5650efd547e0c6801b002a04f418a551d8ca21abc3b1551b82020a8e34982a2a78b0e6c9e25279a4f21c426fbc3871bed50f6094943c958b07bc88840bf8a860e1c05f8ac4aa33019492753f187564fc2a8bcb1303222deaa8ac6eb027952ee1d294baa97b0dfc1d294bcaa270dfc050551184d24442a87c365055d54361b5875684b3096417146918be21a42a85cecd0d9a540e3f69501904e3b42a7ec39b0746316aa7dc21d06da1eaa768c2911da153d6036814ea21b048c7f649238642248a73fc3a3221a505a153c3ab038e0e8c2af89231cfe0c32120c8090f560a9c120473d8dd613d439e534599ea4d145bd4477871211daa79c3890d461d92a78c38906c153be190830ca9db092c31685c50cad53ae048843ca96b1b8ca5a54e78c76093aa71c5f900da08523f2c2910fc94f261b78111279234e2a4cc3a90f165262a70d22710751a5634a84a10545537e9c88762a7df0e9c1bd93eea6a30e8c9a854db853e0c32a6cc1c7075648ba978c39725e1128e2518696a9270a44a4954d59efa412c0a39090a9a716842d28678a99747cc464880ea8870d94a5951ffa3fe220c0839442a987430469c50ada15a191aa5fc1870312084aa5ec79129770c7c1e640a18a82028277ecefd19ed52e63c894989dfb3bf45e94821825a2082a5ac4f526955006a008838a9670e5c1dc52178dae485aa54c8391192505a234c3cf08d1529e095814aa94b1f7c0ad54978a8a525a9f3c21327ce085aa51c2171ff609e2a4ec63b28a9526e2a08764a46f48dc0ad549986520f32a4bc64f0d5e1d82754c3ad1d513fc62a290330eca19243278ff0a92b0e94a48c31d079951ee2f385a8a8e31ac43b05465838e3fb2a2ec1c70cd209e4951c355254511a602a84691a3150b61d581c7063a50b43f888d1129a5144362866328c950b618e83a30abe4d640b680c7024650b433454438d3243a28f6c3a50f161b948f6543d8736) (q (ReplayFast.packedGroup 6 0x57543848f269d0317540c0874f0a4a0d7c28d85131cca39f473a86912bde3a0473c86870e1257343148a0b23d157ceaf995f11cd157ce68a82f12bda57c6af58d06abdb3b5c75590211b3957ae01f835d069657c29e9c5ad0b5e3c5476d8da51d7d4c8e3a6874905821cbc2e44d219cda0bc4ae944118282398c0f1874f0a4a1d341af851b0a261d240c385cb082234846e886911d020f6c73e82c10b921ca47424dd19a42571c0238e6521ce374473e50e78e921d2c2d783db26463a0473687070bd63a1473c87971a8a15f47344dd1896a39b2690d5c70baa011c9bd82d71116348473c85ed0bd6399474093472bda3782690cd211b2622449a0804700e6008406f8d5a9b933a043438e7c8823011c0a085d51cc6082c0f182f10822372416082bf1e4637442d780231beb181487395b09b93011c1788d151b56172c2ea937b05ae1d3c292835f0a36144c3a581871bea3c9c3488ebb261e56bc6bb84491e22354444592cb25ea04b46fe805f1b914c3e3de93412596224497a860909861c1c37f4df5808e0bc468a8dab2b8e1d343a486c5268e17dc6fe80631b9235dcad7934111220f6c3048f230e0e17226e4c0470892023478892771aa203f44488dd126824f4a32fc5cb0e9e1d24160819d1e2a35ec230865e882310440a0487f85821722208c421037b095c3a5867e8283398c1058a1d03c6061c7388d2f1c9657ac0a084112be600fcae385cd0bda17ac7598f0b10fa37d46e4880310fe368c98781bc9b93011c6e441bd808e1d3c3a581bd1e16177c0e0937b04ae1a0c2f68eb32bea57e642787c52b6157d6afa92f4837b1d3c3a6874b0bd6489434182d704ae06f2af9c4110282398c1058a1d1a5e078c72580471ce23c0c17888031b934d04ad78d6f04ce3b9a208c1411cc6082c50e8d2f1c96011c73881e308223c0c17888031b524d041168073004637248ecc2bf1a0d1046731820b1d9e050472581e30e9e1d2caf9841123b157de1e58702a3b3571c1058eb30bc239c450e8d2f008e078c0c385eb1e1621f46fa803f261e56c48ec87bcabeb130c45f530f80be00840118d6f261e3722af9ce4b1ce21d3c1ae83530e9609d46d186831f3217b475955ef8e9e0d741a9874b0bda408413a86828283100c731820b143a34bc7258e7103c6172cae3926d0b9a10fcaf795f31d66101c7738ecf096e11640ed8d6f1a963bfc11e814101ce368aaf9ce630416392c50e8d2f03c6144c29095e91a0e0b0415f95d9098157be731820b1bea082c50e8d2f1dce12dc0a38dc8abd7398c1058e4b143a34bc0f1835d06960c9caf58df52bde00fc68395e91d66101c7738ecf2be3099ca748250abdf0c9c1058a1d1a5e078c68395e91d6621f4af78f0aabd7398c19083270416287469781e31a0e57acaf7c71d1e1957ae72595e91d66571c01f80471ce20d741a585f72bd635bc1288ee729d23b3c20395af0f7a57b696592f5098604faaf5d5e91d66571c2e6803f030e03b40238e710e963b3c2038f991b46017c046801d01fa372401180730f7a1a0499c81c0abd3571c2f68f03045a011c6d48e70a54b1d343a586fb0dfa130c16b92a4abcf1b2c79852a5a54a4bd2a3dc74f0e9a51eaaf2c0e71a4d352e01080231a95476634092cb113e07048ec83ecabc7179c10b55e180ce137420783faabbf1c2474884b51d3d398eae38e631d2a183c7488df71d4d577612f8bb69cc7287473155db9c8638fc6d28e4eaba73abc77795d18bda571aae6c5ad0c05571677384091a55570e1708de69bef1d243a585810f2d287610495c52b9a2874748803106960d6430085cb096a12dc16781b71d12100c1ae834b080a570c746863b2ba12876ae995c5080608240ff8a1d1d22146c29084ef00620d2c1ac85cb07c612d425b82cf036e37dc751834b06b20b3c1a9830b1c76379c7448dbf05c213245f2811114cd2876ae995c50806146c2908a1d2ba60174018835d0a4a0d64290818701d2038c04a801d096e0412aebc0851aa9574eae284032ba6575caecc4dd05b1575e1048e90abab2e0c5eb82831901574eae695c504125754ae98eaeabab12dc201803106ba0d2c1ac85cb07c612d416781b7017a094431d8e89080a570aae9c40501de3b2aae8c45904a1573e1448811102a1a044478d190c0616bc72a55cd8412083474a55cb8e9e1d2cae455c58412083474a80e303fe0824ae28e610d0238ec68a8d94ab9317b4341538388364e0aae2c2091cc2222c10481ff041a078cae28e94ab8f1d3c3a681870b9616a2ae2c74f0a4a0d7c28d8513030e57142e586912b8d5716ae2874f0e9a061c2e585a90bd6571e7488ea3096a0f6c74f55c59d123a742e986050b5a38ec7fa95c39d32108c74655a186fe5682ae0c1ed00aa04c2adfc239259156f602681ed04ba04c27d5c2391f5556ee2e391f88c8f18a411f86468263175409855b9872a0d9414883b504c620e2a08c355282137ee3a58dfaa8830e1429e9440ab6f04a493092b6a71b0b049c647cd87024804733867c82830504a6887cd100156d616b8681113d56ce38f871b0e424602ad7c0212b5d56c602395af83d601ca97ac5e125e945d60f09175055240f2ad6c7df1ea13a1e743943aaa2f545c61055ab832242e2ad4c56127f1569e28b8584a2333dbc86881e72231569605e824e8ec70dfc3b155a38252) (ReplayFast.packedGroup 6 0xd741a58d1124da028e05e80a287d34b6c69384091d55013607785c909ba050468895c7045a0d4c1ae805700b609d402c874b0cfe01347558d991c7e399475d846b0bf901361a9835d04ea1d2c33f804d07d237746f08def1b0e119c2fec25d17850fa628d835306ba09d43a5867f06b214842fe8e711b2638dc73c85e5062a13bc1f445fd8e9619fc2fe8e431b1e394c2338261178517f63a5867f0bfa36746d586a184be11945e145fd8e9619fc28d835306b2148412e85fd1e063b5c2f28467062a13bc5cf45fd84ba11c45e1404d880a39a46ce8e43009a3b5a2fdc1412bd634422e4c4030b91137620185fd09ba17ea348c25f15a113760a084dc8bfb17f432fc201030e172c22d8e4b0282344473881eb2bd117f6201840b0bfa197c35081f703de061c2e5845b1c6d197e0a087071a221a4438495df0cbe3b6caf58ef08d23146c0c385130e9e14941af85cb0d2205046888ef52bd63b7a37fc74f0a4a0d7c28d8513030e172c34884b51e4e1c2479146a187ca05043a7852506be146c28981871a22172c0e195c724da08b422d8691054a17342f6843f0dfe1c1476b8eef1e4e12d479186870d42228c34093471c2e37f2382d5c70b9a180c023926d087e0504688822d111a222c44a868127360f94af6851b030e144c3a7852506be172c3488da501063bac9a38e171bf11bfeaed8e530c5242b4ae645fd87ca05040e193d3058212d474845fb8402050469781c30dfe17f42d785fb1a761ae458b46ff830e172c22d8d170a36144c3a7852506be1a4469f82011a5e571c2e6814103860a9469584b51a761c2434386a125f6223430181ed1a3517260a09362809b07b40268da88afb098459444dd80ba4d8a100c1870b7e51ea0a0c201028207f40c385cb1d12116e3a7874d2acd08060a081fd143a080468f441189be104220fc5ef0e9e1d2c233868304e63422133c4b72b0d08060a0820104ce07f474a42678282571c2f9874f0e9a172c977803f0812174c02481fd03c6398474e8ea32bbe182444592cb07d611947488e8d04ce53a46af8d031d3110463a6874b0be60c24382440d8e9a1d2c2f986fa837f1d343a587230821050650e81bf1a2e398c71b814103c61d3c1ae852506be0d2c28d83530a26061c2e595c7081a38fc34885ed1cb209dc20c8e431b4a4ffc1288d0705820c9c1918e550e12575220cc51b030e172c289874f0a4a0d7c3488e590816391c991840f096e39546dc83db004622449a0814700e6377402084dc881b28740df8d171cc638dc0a081e31c8e076e2e5840d1c86107c22c81db1aae340c727440da64639542d7840900923504448934100e6008c25b8db8837f05047318a1d081a1064193845b037e4b6c69395f11a5506fe2068a1d0282078c2be888b0d02346c22d8d2300aa0bc469b8d1904ae17242f58d3f268e343c2ea8d151a1206fc16b92cb23a64bd22e4c74f0e961a0a22dd5d1081a287469b8a1d1cc6103468d81e30afa097c20c8327111e205422d8d0689bb13741fd4419943a10346958141143a103473181e30baa346c2be888b0d02345468481bf0b924b2c20c8d3f268e343c37f8d2300aa22fc26183ed25b6579237fc05f09ba3f8c68d835d06a61d2c13b8d3704be2f7436b8bcc837f06fc44f825704be348cae58d368b9315f44458681143a398c2068d1b0282078c383865f1a761c2469f8d2b0833106416b82fb265a343a20cc74d0e9610649128d2325ee34da2beca1d1cc610340a085d503c61d3c292835f0a36144c3a4874b030e172c2e487070cbe34ec2d787090c0a34fc6958d430d224b6c693857d0f3657c232fc74d0e9221fa2e4c40d143a398c0a085d503c6180c2d78d3b264634aa208c5f109b61bea206c141081a102420886811116011c73181e32b8e172432f90e71cf9197e73181410822200c9a086811116103420485c9109a4bd426180472b5e35440a081e30a4a146c28985211a42197c8ec8eeb08921fea32fc7072b8e0f940a08e630416078c3a58319033a197c37f85af0e1217dc6a08083136e3b7a8ecd5f123b235042d78d7b08923c528ecced30892359a690c14103c618222e4c74d0e920b042e493230e523bea206c4110d02222c0a085d51cc6078c3a687491a42103474082c10b921c1c76595d308164a2a740c5cb030e10842d78ef0881b11ec3a68749081a16b49e982c10b921c1c304840303b63baa206c5d50e9a1d2420682c10b921c1c301440d881a3694757440d9d02100c2068d511d6d3a062e5835d0696144c2908459098209448ec4d2188221a04445880326821ffc0a085d51cc6078c1a58513030e4c8c01f85cb2b8e348421095f1083e57aca74826706320c9c15f832302ce3a04af9860323d257bc2f58ebf0e123b0a8f4c5d503020d741a987490e9609dc8f4825f0c52255c5ed8a4b17b22e9444286cd0d3622c2af9c74f06ba14941af851b06a6144c78a8eb72bde1a4413b8f110106097c3848bd69a43011c2d685af27a639f475f8f15081656bc20787a91af51086210840b0c0910863a7852506be146c2898eab1db61a4495d8ede8823011c0a08e6303c61044201840b0812348499195f303460694193819d0646011caf693d3084157b67348d1505e257b2210c0470842095c3a5818729d23a04178867f23d31d3c292835f0a36144c7918ebb0d22)))) (q (q (ReplayFast.packedGroup 6 0x8f46d444218b6e08dca6693968833120c2408cb084cf27740698952830316c40f98d40828333cc58985ff193d028e29e95a0809b0504051804d03860b0474840a38282013405185cb0bfa144c29084c081473a44026c14103860d2c1ac8267037a01342fd8ee2809b05040e1803f009a0d2c1ac80a30302109c25a84b7059e020402b805d143a06f44f08c8e86bf0ddc90a93ec83b7076c73041819d22028c2e581410a2614840c0420188264a9a0edc1ed1c75060694e8d508147172c0a080a303b617f410081810cbe571c2e6804d1d66370c2f185e90046399475d8d0f1c7d060610081410b96076c2fe81c30582028c23d95c70b9a3444116804d0e9e1d340c381811d7e370c2d780231cca07dc69084211c7e223c97788151d760a24484814704ae36646f582f728a506060c385cb08b617e410081db0282070c1af84192b8e17b40a081c30402061c2e5845b0bf20d7c0ed82c10146060423d85cd1a2208b40268047109201cc9a088911d02181430485af0dfe36a473e42018282070c0ed82c10146344411695c70b9601340c38d231a76080422d85ed1a3634bc68b8d37179a07b45cf92e683b7347c05195c703b617d4744442582b205ea0edc0a30302050474c8a411d12571c2e6804d0bda1e947308e9d1a1e38ea051c3e508f6571c0a081c30b96144c29080a30bd2076c21784252a860b046a844258282013457a41db83b6571c051874f0e9a172c97785e908de550c74e8485096a1092242c18102823bfc7818a41038a35ba237c1db0e9e1d342e580a325de571c2f4814103860b040de8e851e1a07dc7948425809206040e28d450b5e22fa0edc3e508f61d3c3a685cb01464bbcae385e90282013469b8465160e323caa1842f1a8606f62c087fa8147571c02681bd014639c471b85e31cf2119482e884b10a21214736843f0849028e02695c7037a076c0c085cd02821d2c05185e31dfe392c52087a526722c72051c0492b8e173402680a31c96394c23283eb10962144558843f1c8e1096212926c81470604ae385cb028201343a7874d030e07ac7fa8f111e0629042f2846f1e4e008445580a315e9076e1ae83531a36345c69785e304ee1a8469b41bd809a06f40ed8d1b1a2e34dc0f68ff483b717e41f295c70bee06040a081c3009a1d2c024835f03b61a44039802108de290443f8e748d231ef4ada930e88df356c7fa8d7683b706040a08e4f1ca629040e28d56837b17e40a081c30d220d7c0de8e371c8e076c71d41bd8282070c2fc835f00920f940c0804d109206f42378dd0837b01340de95b09093172c0a080230f4a29046e685fd1d3106f63de8681037a34623d2c5cb028200843d28d4a8d23571c2f5814103860a940268d1b1a2e34fc0f68d1f058234ec343870907b616bc8154181ab8e172c0a081871092364c45186910302348a348cd1b1a5e0d741a9845b0bda345c69b827703da1a420c0c1411a2218ec1ae834b04a20134ae388491b26228c69785ad1a3617343a4874b07ca369468b8d7b03da17ac3028d3f111602f40c04da587ca364c42488a31a5e0504688863b06ba0d2c128847b2b8e172c026874f0e9a4bbc2f98d371a7e11946478b07085e550c9c68d431a761cd43848cda91470504688863b06ba0d2c45148d391a634426c9c1411a2218ec1ae834b04a22124ae385cd009a08042f185e91af602f46854d7b9a46346c69b8d170c52119412f938f20b9234e05e926c90932124036863b08f60504688822d2b8e234c32f8d93085e35ea6c9c5e30bd23bbc7238e6d1b0f011c0f58da891a72124036863b08f60504688822d2b8e070c2e5804d030e17e42d68d7b085e116c2f685f90b9a0d741a987490e960d7c13b8b1b163218145838ad1111e19bc1d08e8b102a39e4469828d0f7251d26bdc5cb009a050429285130a4249b457a84632a864e346afc5fd26cd35462fe84c0909305044248d110c760d741a5825101be28721afc06d06ba0d7c1a9954303ee55c24f0cf2908ca3b1a424cd51081e1094036863b2b8e17340a08d11009a0d741a582511092357c0fb81eb1c9617ccaa1938d13c1357e0a08d11160e02f457f84fb08fe2c4a4f0ceb31e0e3c0c78583cf009216cc23286290d0e0fac4f0942290933544212863b028234441ae834b04a2103c03695c70b9a070c026835f06a6399473c8e71079e012423286290b5a35141f589e12a8655c4424938d0be637244424d518c7611ec0a08d110a4a144c93680bd08c534860f785d51be9343e12f8b1c9a1303a46b14bcd8e1234fc69581bf1a3d2e7e12b825f262a345a58ec1eb008e4facad84b018e123b7c74681bf1d9528763a7835d06a61d2c33c867f0bde09d23d2c5fd1abd1b4e027846725d506069658681079e060444f92f50da61b5c3d28b1d0c7a2c02051c0a3162d22fe0a08f15148235ea451c0e904a121fe7fa8f1090071d243a587968ff71cd4afb479b8e9a1d2c2f982f90df91c163a4874b0796160c3ce45fd8076500a2e4cf0d0e123cba26ecc8f0cde32aa051c60d0b510136201926d0bfa17240a0803b0b7e06cc02684dd08060d741a584b701461c1475745fd8b92100c0a085fd0c451c1669584071d9517f62e4814103860d2c28983590a421ae42608737059d17262e4804d09ba34bc75984072b8a17ec76745c989ba01341f484030282) (q (ReplayFast.packedGroup 6 0x6560268e330e9a1d241eb81951e5e0a9437f40eb81d603940158f0d0c4600ac78682f51d8e3a9c0268e3306ba0d2c1ac820f1a863a1420385bd1df63b8c25a84b708b23cbc6ea82d31b02092c1548237166d03ae0158f0d05ea3b1c753804d1c66130c0758e5d03323cc436b8efb113e1ffc93584b5096e3cbc1eb8dd483331d343a585e50df503ae2618671081a500a072c02b1e1a3a9c3a580e509860f6c0758e5d040a103457c95e715ed03ae753802b1e1a03941ed874f0e9a1d2c0758f290bc616f42d48199137d0f6e39b8efa8333130c3a6874b0df6579c4dd40eb8cc606e41ae83531d0a09dcaee40e580563c3417a8ec71d4e03ac0728f290bb2066442793e90476397402a82f11d0908ee28d85210ce213bc27387230f35066697a83ed1cba014c3388e0281cb00ac78682f51d8e3a9c3a7874d0bc6039448994cc81cb01340728e3281d700ac78682f51d8e3a9c0268e3315e60396102820f1cba350c74292f5004a57e2015cefb05ea3b1c0268e330b623a9c3a6874b09ae00ac391879b1cba03946a180eb080a3b8c211823b244a0b5c44f87ff24d6066211dc04d1c663a1478f823906ba0d2c1268e5d06a63ca413b825f165103ae753802b0e461e6c72e84d7009a38cc2d882f51d8e4a942f58f2911423a12072cea700561c8c3cd8e5d09ae0bd476385d3009a38cc2d88409254a17ac794823b1dc603949d194c881cb0134719884d112248ea015c02b1a86135c17a8ec70812174c0268e33247610240268e33009200949d6402b9e62135c753887d0056080c17b9331267d00ae17a8ec71cba3a9c26b8e8501ca01640268e330b6217e425a8f2f0b920f6c452888d01fa49ac0158dd481cb397426b82f51d8e174c2fc804d1c66101477184b5084603ac2e48f1f1b02039411f8db304ba573a43ecf3105ea3b1c0268e3306ba0d2c28d835306b2148470184ef0992534472e831510fa0b842028ee308463a141268f1f04722d12a68cea7040617f602d93b089af013471981f31d090bd60268e3305ea135c78681e929a1135e17a85fd03c63a9c2f3933d0a26148431084c085eb3a9c77d82f51e1a179c26b84b70c42380c6ea820f028e350a17acefb29d23cc4753804d1c6617e42d885d129f23754015926b111a12d42e48602833300ac25b8dd480570134719802b0e9a1d240cc83d7054a3cbc39782f4a9f312dc77d54e99d4e06fc77d54d1a69a3972784c74d0e963c22a66c5bd0b5117f674281e3009a38cc0f881e51a8617f472e54b98756088414b92051cb6055c9769385003a5504a0c54a987524b92a4cc355068e0b2a2c5c1f3046e162aa3ac0ad2aa502a605980a8a8bb17149fb532f801a4cba20cc4191915514ea6d8d888907120c23f8c8ea3e33a2c8f88feea87f0da475e5435907252ba6d5d1f31192478c6d5943aa84714bc85a4d7d9afa15b2a01ce0309923cc29ffc39728e94faea3b92af04c2400a9e9c5630ef14ef61b494b2a72f0eb43bf538f874651f43e55339874a4ce29c6c317250148a62a88acaa3bf0ea49145005a00a54448b35169874e48ba89cd1df2272097c8b453638172092a9aed3bd23414d3e083815ca6831e1c7d45339862e4fca996c3a30f954c06297958ea27f0f2c89f52f78796086288bd30125ee07cc0f29116a6470dfca5c5153847e08dc8a9530f8f621d5a97dc04d03c208e473452ad86ba4ab2855d0ab217207ac7a452f7a20e07a489f4da19b42560a74cc3791d313ec611c8fb0a5b7431c85bd10303da42da6e6cdcd09454b6605c8166a5831e1c23b52ad809a0932950c385287d4a2e1b9823d02bd48a61bf8787079948561b28ebca05714c48155213871602828f4d1f5295d4766190946aa3a714bcad1515f8f160ea47f1c3791fc5452e3c594ba9e470e1c79150e7876605ea871c3e708e542ee0958d90a16b15b41b58d7ca15b11fc2b7505da6ba21e2815c56b10b6128a7fac39f2b3d3f8e19283cc9f6f04440a54f4f90ee15c2791c0b9243d3c560c8828721713c2e0a887d9107a0ee2783d5830256498277ac28304d70874069826a9de302ec6c6486790ce52ba3acd4af10ce1d62777c5470176059a75fc3651c7939661cb8e589d630e2c0b34eaf875e48ba74cc31725413a261b58e3c9d0302e46c64df586f237d273ec385059d398e14b83ad21c539661b294a92965395614886cf2789385e36681bb223537f686190b503d63d3a6fcd21302b937d614b8317059d37be1b58ebc9bd70a5c18b8ddd874a0c2a6e8c47f10e1373642d85709b934ab44444dc38406077a6dcc3970f7d36ae09186c509d5369609191e29b27158c9a74d7b841a06d26abc53d0ac61e142c24d518ac213926a5c1f303ca44a2350c6a1229134fe2b084e69a43452c85d823f1f6d34661d392d89a1f16d4adf4b9f875a517258ec2371fa92ac644a88129483159429449e18aa60e6c3f4490987020674758920e8f8f1f1c7a848bf852e0e04a1a48abab0a2b4a451c37b293121fe0c181850f55212e1bc8297062e252a424c6991cad20ae0838f508ff70ddc3ef91f71d8a163a3e3d22927d91e9634c81071cad1bfe39686c28d43457c26490728d2303bc074865f9f9a078411b914e8c6318b4318827a8c0b1654a7c45fd80b620aa2fdc049004a1f1a2fbc2370052110c0cb92c129a112161278b5a88df) (ReplayFast.packedGroup 6 0x6f42fc804d2a8608640e2804d06b20d2c39382cd15ae12dc1ed41c5805637dc0de40f9a44610140f040d58b9e035407c8a1c81ab173c026834b0002066c9a685f906ba0d4c13d80e32a86039c06f83e904962ad473080d50389173e000819b0bf201341ae8353043253743a6874f0312072c2d4874b245517262e885cf1e4d076687f830f03b115f607e935689af076c57a44858e2a4c6a22dcc2b1676190c60444239a3e01340f88e0e883f05e43cb440d8e4a4efa1edc04d1c1e3a7c1548dbe847701341ed8e0b1ab608fc73a419b8476066a146c01b027508ee01581bd0e6237da103c5e9040e3b720dfc1e51c7506f60008e908337000474a4131809a07cc0f68e0680030004382802a800300ac00081bd1cd903967388e69080a3992000c74f0e9213742e4800081bb35bc6b384051ac5023692683190cc1015e101935e800300040198057011a080c040408d81ba0394000808d09ba0d741a9874b0262095c13b82750cc6031c810819b04723bfc75b8e4f0b6257020cdd2d716bd04c60728001011a070402b80dd006613740718131037e066c11d825d1f322c8c11c8eb68477392c71f804f08ce3ff20cdc74b07fa17b40cd823b1ca504c66c7813121e2066a098c1c10e96368c6c78da71b3216c411c805502622d7c8f88b5680af03740728001011a0d741a9874b00b6015c13a81c100ea0f5a0e0c1f303ca392a0dfcecf1c8616c4ade40dd8056039400080dd038106662068da281bb023402e805b051a07941ae835300ae09d428d805909ba148403a80dd037e139c557819904ba366206ec075011a0d7402d835300ae09d402c84dd009a1d3c1a5874b06b21cd425a80dd0d0617ac18a84b705a60cba0e0c02b01ca00040de81c0881b36742028d9881bb0d741a9827701ba066a146ce4b1c7e101472141c1a762080c046803309ba1d3c1ae852506a6144c3a580e901c6118c13a83e30b2a1a0c0cd8e46837f08e4775419b833606fc5948bc3038208e42358da6837f149428d85130a420974a5b419b851a3b5c2be8d9c81bb0374292851308c60f6c5b18b2904be3c4476b84431aed023601984dd009a149428d85130a42387c71185ad011a488c02e8e1b037e12d40408e2f1c56078c10185d10e12381c301888b0d024d1c9c18dd8811b013404681e303da4d7c703408d809a07842028e230b5a350444592cb0da6362c04680dd07b502360268e2303c2149428980dd08c6354c2218b5480031374072804d033602342ee800103c2387c2118d12800301343a5840d07d207cc2d88b5f156a085422d888d111649ac9658873000200946938d231a8a4bac20f8d3688b707cc22d8eab0ba648ea22dc1f30302182491d87070d921e6c761440d9d9e3bfc6978eb30b6a07c420385fa838b01340e2408d89ba1d3c3a485c9011907160f08e1f1a26384c6a98e2703ee071206ac2371ade34146928d62811b0134146845b011a388c77f8d251d6d023622d83db0072013411c8e1f1c26102c0fb85ad1a82174c024940f111635147fe80230382119c6db8d8b011a103410a8e07122603548fd8dd8881b1d3c3a585ef04e61a0a0cdc0e5005601342ee819b08b6103470f82391dfd116e0268d13047234ca206c02b01ca17740cd828d081607dc026934d042a2bd2146d2fb1da5066e1f2804d03360a340f08d2703e616c401288730fea49ac340888d0c42390c0c4845b0b8e3b6c58086030ba2135a146c19b009a13742068d1303e60a3455f440d809a102c0fb8ab5051b4d3410a419b83361774026874f0e96387c77f8d2f0b6a07c401292c90ff2225c40a828d05120ecc12b840d087e4e6cae48f02881b00e41f18595081a037c6d1440d84ae09747258069116e4c549288ee709e20c84381419b8bba1374292851308c60f6c2068ecf1dfe066c6b7440d8bba0f6c289852508c61374026840d0df607cc2428d331a0a110c3918ab71256171c22d8214890b102c242472387b6144c2928463009a12142058d331a7634ac2218bcd0e6a2d9237dc04d1c46344c6a9844308162d521edc04d0df60f6c71146fb847208dc6b9440d87ca01340f08ed31a4e359c2da81f32a0a162c3fa926b04ae1a0444686211c86062403485f5262a494422d83210b8e103476d85d12575188602395ec8bbb13743a787490b93170c32c44dd809a0d741a5824b0f524ab226bcedf0e3a103222cc17514f5108e2058b5a881b3b7c3cd8e4287b708f46a943d795f22b1c8f88af085f707940f88d1685eb013471b8e0b03ce346a072c0e500550bc66688bcb0cde33b211dc4dd176d07060268e2704723c420cccab9156a0f9c55d40e58e921d2c39983cb0f3100ae07281e300563c34753804d1c663bec31085e91cba03ae0f28e8481cb00ac7868ea707b603ac0728efa832b083c31140e59d4e0bd4763802b1e1a03941028e5d0bc20652072c02b1e1a3a9c17a8ec701ca16f428d874b0a424d5479881c11c0613bc2648b1081d700ac78682f51d8e3a9c28d852101d617943cd8f090332397417d85e109ce065431040eb81ca00ac78682f51d8e3a9c28d85211e621774075823b09ca13bc72e819503834f3c6a1840727ca3b8a0cac2f51d8e0154072802b1e1a3a9c0268e330e96083c6a18e85004a101c2de84b71dc611646ea8d81046e06543fa868103820bc412b867f1e51))) (q (ReplayFast.packedGroup 6 0x1b4e0ba81790da6238447584fd06ca212457d8abb9c7a23ca424c36509fa1e242bc94af1c7a240c41c952b11e51b4e0ba81790036003c0908ae110921b4c4d685371ea214e43ee91f315761e2472b89b10d320e8c874959f133d2aee27e8afb15e2267c0ec87cb074626c2369c36f072a1b4c3c485790b0252bc5638e3d107214dc55d952b13e51b4e00a801b0da613f457d89f3027a04ac8144afb8a7216942d0859b0b4e15842c2848f09225562369c3950da52be629c84fd0b092126570896312ee14e47a887dd23e6560c4b4884921d12bde41d94ae95e74ef44bd4ae189fa2b82578d55512fd2b863c7853d001e006c57085850a2e1ac4a3992fe95c31ac43c7853d0b4a166c3b09429091e196a56ec6b121d12b6e185801b002a04ec094817b09fa41fa185c01b0616062c00a818d15b60d8409d8129078a421a56dc015003604ec0948de6958f0dbca614abb8a6214dc501878f14312ae63c4817a956f1594a5a430b802a006c185813b156e04a46f14ab780360c2c0078153156a04844738dbd12c10c2e1a88189002a006c0c6830a956b06340c386b905992abe0a9874907164882511c939124a1a7449d4a1d924a044446e49cd938627344cc88d513a90c2e18589bbaa2a0c3245ecd85250d228637b8565215e36249484589838e4a0215bc15502ae00743e1948c81e7000c31d94ac806b22841d38379079a095c11682211cb600d42c4852306ae14740a992ed270a0b2c16785db030e067407994b90116418415b9313125a3a840bc80bd01be03b413a806509de22f449589bb15fa2b847088b0508fa1b3c6ef92e71be526ee4dd852d08fe568c56e49bb95b6288c489c129073614c46c848bd95f62c0c585847f1255162645e80bd11420e9c110891323d606a445e8e5b006e176c6fd86630b1248144dd8a1d08fe332c9638c40943b337c9638c4a9377088445088bd074e0de49108e5b006a03a406f80ed286609d4032892ba0fa40f40a38f68922722f41d3822106f2370401a824905a2170406f860784f64fdc13a4589917a00d41d38379079a162430382491d25181e9b28589917a0e9c4509201240a0de49108e5b04420f3448991eb0c0e06a401b85db0cc637ec49585890f2a1c6c39880df286609d415b806509d633dc7088e7a9257088448991eb035222f445083a71cb600dc2ed8dfb06f248841e6892b02f21e5c07480ed28660adcab9492b8442244c8f588bd11420e9c900860711a5244e45e80bd006a22f412482d10b820e9c32b80df0c6122f64509205074e48041108379241e092c0d388bd1ce6035c94f48bd86f208841d38dc1117a036439148bda61201848b44589a6064b4c8b44035844222841bc83a7006a38a49768360856f018c0348274806b0e9c110803523d60de445082b706c212dc7474035806a22841d38e5b0442176c1bc863b0c5a000c6e085c30b112296452913f25aa42e2452d38b219e07dc7a448a186f20d6402682cd074e0f343a4874b02f21ae43cb4897a4aa3d42448d38702d9222e1c9887d850654c2439c5ed09220ff231cc2290c711e6e0b98c310f3636345f4836502ea316462594af108220dc2b8847f090231041ea8c368f371e6c0ba8c590a5a02ec620479b82ea31642a980b9168e02ec620879b0ade11fc625479b82e630c41b3879a909b52cc68088388ff347d47f747e9850622f20edc1db0ef91ede37986ed0b511e9e1cb94170f6e4ef2060c38b0a92046c060479b91021cde3dc94ae8e47088439147278442491c391c275243e5174125472186d237e49de47058fbe47dc8ff4703820e56b237dc3970da70d94310c5372985182629e85610b0a51c435891f927f200f46d645dd872a173e930816c8b931f7c8fb8f51240e1d52289c785070a1d92245d1f31fdd091e2b1853d0efa076c3bf4047804a079c023848b26f50916122824706c1137629c85850a2e135ea7f84c08823179430f861b0e4208421f4c6bf24fa4d921ebc59d06360a5c2cf85951ac909561c494f3283e48fc32585a883b717ac955923e83b31b9446541c580c60fea0dec62d0bda16a20cdcd0703c106662b082548303154c3f4408f8c5e023c21e40f987fa167421e40e581ca406c233919a81cb1194235900c81bb01743d340d5806235ea015d5c31c75000601580d50002066c06e80e31a3e102c74640dd81ce00ae000819b00560d741a98275009a17e410981db1c763654730825d15a10356015819b0bf2000402682130002066c01584d680a714bc2a8930e8057066c2fc8001009a014c10c9543005603543a583d680a7016c01580d50002066c0de934d06a60d6406e81d903c603e407480ef009a014c7058e791cca39a40cc8de080a701340298ebb1c4e35dc76b80e50301014e026805303c234b46b34053809a149428d85130a42014c9118d532a12038c6c540538b6234b46b180531a9d06662d8805380a6351207cc0d5038903760e28411269a4f3c0f180e30b92398406e8e9c81cb2234935950481bb0134072888d01ba49ac70995051a110396026923b1c1d0376026888d111649ac96590d71b1654140748d4680570354000819b037a00ac077934d0bf20134292834b0a36144c1ac852101ca12d426e82cd01d212dc06e83db01c606641f4823701f10fa658f80d3166907163a7874b20a900ae01580010336) (q (ReplayFast.packedGroup 6 0x1d142d285a10b36169c10e8835118e4c044fd41bf837e00ac1d48a10837f029401583a7037e24841d283a7128e250c3a38015003604ec09481e70fd64dc20f3c3a5074e251c148836d071e20743d58d49078241c20dfc55f00560e940df81e7045e25840bc8173130e2b2c473422f80360e9400a813b0b4e0ea42d086fd071e08bc4ba86cd02520f04842422f8e8e0a44a7d950b1271079e0df874700560e941c781e72a2624eca94897683cf544c4c841bf831200ac2af88cd071e1fac0b780c7071e1dbc1e28422814b00ac1d383a507520e3c0f380a5127628644bb8991037e256a052c22f00560e9c1d283a9071e1d142a980a512f624fc4ca895d06e2087414887ab0fd64ada052c2fb005602941d283a7128e005400d813b02520f0484340a5845e154c17d852f014a1c1c01583a5071e05f400a801b083e1db4a2886870bae199c4b8869f027615f446b8833217621822bec1890afa444417090788afb062412f812920dd108e331900504c2097c800441f845e00ac1d288d10fe2107c7668960883f23343ef802b074a4de40b984a311cd0bee1e2802a845f0294369802b074e0e941d4838f1266280c4c38953037e25b20f3d513014906fe148874729f61fac76640a58d3200ac1d283a9071e2c2c05180a5127e249449c892712661b348d09501119d029658585a700560ea41d285a10dfa282434c834329360ea41d283a70d32028c05283c31422262c2a8818712e21b341b6925f228a08bc86940a59406261c4a980a512d903ae1a983510932158421940a586da157c10e925e805705e401581e7014a1d243a5817305f603ac50c897724522402075c0a503ce00ac0bc8173126e03ac0df42fb8036003c090859b0b4e1d24361896d13fe23dc0888dd2837f003c0c380191c663a1411b82391b022c9c78f40eb8036003c0b981210b36169c3a486c30e960f2c1ed897512da25ec29783a31a6a36444b0812311c100ae052802b065206fc17d80eb120d0bee05281bf03ce1b4c0158329063e0bec075c189030e39740758e3285f71d0c3a4874b030e243448d891d122a24441b8852f05220e747198e85045e08e4342921a837f0f2c015c1e7014a0d2c1e6802b026252fc48b402b8b4a166c3a486590002062400785a7031a103438d8619061a06fc11d8e6105f6243448883db1d4615f401542fb81d2108a0dfc189030e241c73081bf1c1d079e052834b031a061c0f382fb064a0f3439282cc85f702941a587490b4a166c0c6818705f60c8caa582cd0596196434c8107023a03a411d893b1cae237217dc1e70b42166c30e42f5823a395c46d41c1864652fa098c189030e04c47388e0b03d238da098c189030e04c40e08e1e83cf02941a587490b4a166c0c681870cb2079c1668323062e05e40b9841f012e1d240c4818702f205cc0748d2505ea04c417d8e1e83cf029435c81e71d3205cc0bc80010b4a166c3a48659001e00641ea80c5083f08ec46e89332496568c49341e78e921d2c20f40a583ce2abc0078019002a062c0c6837f06c200140628515000618ec3b490330b4202941ea93fc814b062c0c681e706fe0d8428a80030c761da4557800f0032005400280c520661e1c2d285a10312061c1e580e9056e4bdc452867b014a12d488a41e7926e079c37f87e49377283432189c88fcb062c00a818d01320d8237fc3c903ce2c8c07481870dfe3ec47df86ff830e08fc11e90c686fb0df411f823d21850df67d782391f79079e5918d270dfe0f1caa58b5f06f20f1caa589bb160206240c587e503ce037c1be827512860a048a34b018b36169c3618189030e241c5118b0093770f1caa583791376241c1be892493770de4aa581890316005400d8b5f0fca079c06f837d04ea26ec4b08943027604a40dd90688fcb06240c3823f2155079e0c4818703ce08e485541e78312061c7d98f3503ce3e8a37fcd271646166c0c4800f031600542d3818d030e0d841e68153000a2e6c15b8179012e1f94692821506461bfc0c38e831c623cb411c8a228fcb054c007801506520c7c19288db1236241c0528911121a0dcc3a2858f043a0e7c3f24d27831606341e48361079600540028097030e06245cd81532a9605e4692c8db1236163c48a85530a6e51fa591c00316464882580cdfd1602443c0f38f649a4742c40f690f29a3f06240c392da979b43448a082371f852c8e0c4800f002a061c59181e3078e445c5e68d1b885202025e6c379164625c41bec3c706fa0de40c48187179a42ac684cf5f03ce441a5e6c189030e42ac00d800f024206240c881e503e2287479f4b2396460df41bc806d11f22f340bc8d09140214c468bc1111a273d8c69c4d09979a341629b939d27d92f364bb81790a6e25b42a987b127d92c8e0c4818716462d7e48d837d11b614dc1bc890d078e05e448a8d390aa61f743f391f3118e4adc90c891113762462591c3c704212c7e0c5818d06f655acab48360961725c4504869d141927fe4ff896d0d3a2802582c655071255aa580c1f103ca3d6a579c6572ad526ee0c48015003606341d289bb11c12b8695a93da91c306240c68ddc9093395c47346d38da605d40bc884911c204444b184fd15f60da44b4958323e620e4579896303b23af44b048e191c223ac27e8afb06ca2aea424c6d302f205d457088e1109223aa570c11112e1) (ReplayFast.packedGroup 6 0x1b0a3a1c9ab125223ac4d6832706420dcc29b896312fe34e40888291274d0bbe0758699029a00ac2cd85a70e0e0bbc36183190e8623ac4d6888312fe22ec8f992b70aba26723a1c69914760e541dc8839107647cc8fb874311ba239c48092b70a06563a3a1c6991106264495b870f8aba279a34fd0e11d790bbe424814d0d3e0c6430c82ef01d61a643a183950036005409e870f075a0eac3ae8283076a20e48f995831fde27623aec95d1cfe253a387c189031a061c18a86c513de560c09587ed0fb21ecc0a794e30e1d1a7e075814d0e0e00ac34f42ef805605ec1be80eb0d7e0bba385d35926665142177c84900560534075870702f60e542c0875d0ac214f43a486990312062c00a81870c320cb41dc8499107a1ecc385821501d2001491082ef0a511c2e38385f926e61c2c3628198909300ac4d347719f0a426c0a3904c8e2f24cc14189528d3f1afc196421f8ac213c42c240eb843e03ac504437d89e22bea075c21f029a00ac0758717065a05d43b8869f0c320e5410f818b295e20e441d884123e647dc41b837d1402154c0b780c70cd2256c7f789e686fb061c41a896d126627fc962944506fa02ec4e348358aa61f96297856c85df0bbc8ae47719a1a2abc1d6879e8e2f03ac234c38308d103ae34f814d005616942cd800f031600540c68187003205ec38b83190a721dc43a483852afa21bc169863b0f0a041c001865b1e0e37fc07589831a6a27da3b8c69f147638f4a578839107620f48f987df0fb21dc43f288e713063d4440cc10723f11f9609492b70aba27648fc810702951dc64c8890113e64adc8fc8503269d1c5e34f86190036003c090802b02f6087c8fc87430e2e2aea3a1ca1d1e0e24ba38bd1f90e86044438b47439c7a25a238bc189030e3c1c37f815100da085438b87df15ed1c5e8fc85a10b362b4c4e1870187aa186a37fc7d9107a52ba34fc21f029a00ac00780150036061c494869f134605d447583730dfe0c644b18121022247e44cf813d0256409c812814b046e52943eb46ff802a006c196813b12fe04a42d08189002a061c37f81070e02158427894a127f11c064bf899f15e24c6470e46ff92fe26ac2d085a7031a061c16991f9070a1c044cf8af1135a1b3c3f5853720ee418c3ef82372b191a7e2a98567135605ec34f89ad0a5e568c2b6897f10f20c648fb884512c51a7e1c58aaf08d20cb41d683ab061511a60c68187023a0b4a1a0c26904c2442210fc14d00560c9c19086d30d3e24a44b1897f0522268c00a801b0736154c094813b256e1fac3f687f10fb2209c4358ed105c61b142a9836d03c605f437f899f2176141c282814f02960d04a7d84cd0046042c10f84688dff16840c48015030e13d4a5084ea8d3f0534193861906421b4c2be801b002a04ec2d08189030e199c71e8553295e260c41c84f5156e2654a508daa8ccf0534193861906421b4c2be86599d7a20e48f988428c330d941b389248afb25b44c3839506ca04a4448855d13b910b625188de883f23bc2518964883b40a484b82a920bd0c2e4d8894923e2267217dd02d1f3608fc81c416382c60d820a6c14d037f552ca5f85a10b3606fa16dc83924d10a367fb9370846b1524758422f877222d438841e7a1de4ef20a6d54b005606240c5814d014a038c13a8279075e534a0a6d4bf029a1cc489e414da97e552c0f1802b0b4a166c0c4818b030e03a407780e3029a451c05282752af61b4c0bd8d0d0cb245dc8c590d5201617dc7e2414d8e2e053435c802b03831b4c0bd414d81c603a401585a50b3606240c58015003606340c3814d06860e2c13a830d0cb2029409d828d1f6a249a0a6c6b1126e16942cd81870cb235644dd8bcc814b255449b8283134d00ae01583a5014a05341a183250616079a0a6c1e7014a00ac1d383a507520e3c1a185a1002a006c2d386fd038224fc4ae814d027606241468323083e24720a6c21d031206340c38281123a0c8caa582cb00da08bc083812920d241648428de5029a0b6c11a87d9103107062d3802b07520e942d086fd03ce02941d3838f0312005400d81c1064604ec17d855f083a242c48c86cd025241b412e825f0ee110760c48187083a1b34094906303ca41b220ec9390502256217dc189083a0bec3668959083f06ec0949066883b246436682fb825241da0e0c5a700560ea41d285a10dfa079c0c481c1045e0a368a2907105c2441a117c015051907060c3802b068602940c682cb059a169c1d483a50b421bf40f383a70312070417a822f1272385c48342f58312061c4ac890b0d9a446c0f290d2845f0a0435f81070d320bd448d41c1814a166caa581c10b4206fa0f3c0a500560e941a1818d030e249c0f3891106460b3416586bf020e1a644c8811d1091079e1d283a7128e0d0c0c4818d030e0a040f38325059a445c392914683cf0e941d3894705020d0c0c68187045e079c1e082cc845f061c86383c32171079e1d2898f0b4e0ea42d086fd074e251c14081e3132a062400a801b030e079c0f483c51e36451c8b591630d964cf409d8983083a10b427541e7831244441e19106814b00ac1d280a5131506fe03f861a814b06fc3a880a500560e9c1d283a90b4a16842cd85a70cf6079c37e86c3142225540c491390d9a28220f3c1bf014a00ac1c786d303ce00ac1d3895483cf24dc4b8829106e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc2d3c7a1108d0bd62978b1885270624a8f42478f0a091a0fdc3890caa49720c9c9370b4a16840c4818b031a061c149819306f655ac125863b00060efc0fd842d0cf60f041d283c505ea037c211c4232046097489b42f586f655ac31d8003077e062c0c3824b0b42169c4ae8947114e03a456d954b0dfa0bd21dfc18b031a1d2c1d4836083f70dec07a4193926e0efcab58389070e07ec0c3824f012e55ac1c388eb071226b42c787e7118e062c8f580bd032614dc42289ab0fc621544cc86d3134621944ce43bf852624dc0c581870c76269c3108343071e092c04b83bf160a229c40c46218c76000c0c5818d077e10b63a494f0877f061c0c588a701ea23e41b1838103260efc1c9862114190efe0c3818b114e029447c895b12a64fb446283bf08590a4e14989370312062c0c389a706f622d468c4293926e062c0c388a711f2061c0c588a703120da41ca817d295e20ec42092b5106e235414985310aa615b246ac18b031a061c3a48389160a55ac125863b012e000c3d28361075e2752467c3af06c122d606f824a914f0e1c9b1417d82fa52ba433d35904c25142415c55d112103d62d2859b0316061c12580f52ad500a601494c52591206647c89c90f4b14d489147438312108c4aa47378312347c38b911103d2458a38bc1e503e644ca381c5a10b362ed236cc189030e42ac0f281f11ea91b0e58f802a8ccf0a44a87441f8312061c0748f1a85870b0c196435f8ac61dfa185c8eb11fa240c46a88f285df510436942bb86d214d40ae4293814a28020c9c19312c508be29790ba83f7029487341c18fbe21e440b4193814a23e44b68977032607ec0e0887710f247cc3ef91f723ca1d0c08386990576560c4b441c1845e070434c82930e8508be007801b024107060fd853106d20704117815e838307ec0e0822f8fba47cc11782bb893213d487486eb0a1a369427441c186d20a4c0e093ec85271b6446341c18a62205c4b491ff0a7e070420f41fb92c20da475e883b108220dc0fd89650a7e1c14117c81712d107ee1b4818711562b8449241c1888654e20c9c0a512da23e44bb83950a620da41af92ae814b199c278866711f207ec052822f05760c2c0c4818d030e070414982ef06860c3437b8a17032624fa177c18713160da41c88ebd05de1d72185c0a50f490aee05286670b36003c00d85a70d8608bc0fd870311f108be05281fb0cce06340c38737045e0b3425f82ca845f23e433381fb014a1cdc1ca8369031206341a18381127608bc1dc899110720c3446486c50dee253450c422f814a2854333839503f6158447c83690b42005475e8acd107a27443ec849907aa0ff44de93f909ca048c362822f029e10248b640a5941a23e433381fb0da62ad41a1838105760ecc3698789014a1c5a15dc3b30da615840c393cd0576029418542bb85761c8629d848f0b091c3e3ae837d1ea107ee0fd866711f20e542b08369077220ec3ef849909d2048c44885030e4205741bec699103107ee33388f906fa1b4c371871903f6283215dc9d5115624fa0fdca1103f60aec8fc437d8cce23e441583b30e1e1e641be470f86d21bdc4c8839502521c3c448482b8cce23e42cd800f0036169c3618369031a061c433839507721d7441d86990fbe20ac16948678576218615e91f88f4b199c39bc59b001e006c2d386c38d8604848fc472186d21d74506435f8a6e0da40c383b90eba0d7c891883b047a4ad45114717830e0c2c508470387020a4a333c66711f11b661b487368ccf0da471e89ee8c331e246c945898f12158c57c457d86321622052c18903160294a698276861714dc90890ed05df1a6441d870305a10a4e0c6818704cf0b343d282ca83830e5c1b48537038107ee1cb8369031a061c29b875d1bd21c820e0c75d266a1c820c9c36915ee14dc0c387df23ee3d442c78ad327da220c4228107047a08fc4ea869912f60b441de83d5063220fc4df891d100e17fc03881fa82fb20e48f988c90e1505361b594ae81d70dac4338844819306240c3814d01d61a640e0817501920c9c190872d0e5e085407486b102fa064c1ca8619077220ec8fb87430cce26420c9c01b002a04ec0158187125225fc0948f9f20be08dc839417d805615f44d140c9838205d4075814d0056166c2d382ef0d860cb455783ad07560c2c0648a030e2e099ca0040c98056070417780eb0b36169c361814d065a2abc1c783ad07560c2c30c83b9107223248f9883b05ae06240be81870aa6478c0b7804b10c224e446c8975142e256471e81250e8e50ec3b7828329f603242eb826905261b6485488a703264a6a430c02b03820bbc075859b0b4e1b0c0a6838b065a2abc1c783ad07560c2c30c83b90aa6210441b86990eb227247778107077220f43d98189030e3c2ca7187128eb314b42b642ef838205d4075814d00560c6416182bd1dde0bbc4bf89a3133204a41cd852d030211fc4ce42ef829a03ac15e81c105863bbc18c81750d32003c00a801b00320bbca9f8861126628043ac923c90c30e541dc8839107647cc8fb8743132221262a992b68e8714bc75642ef8d7e03aa0e0c2ef0382282234fd52b107107060e086b101d50706075814d0382166c2d3831906421b0a0e0c02b029a03ac34c82ef0e8628ec0e0832711fa285434f898e8ebb43841dc41c1805603ac2cd85a70382) (ReplayFast.packedGroup 6 0x19bc462c3d513ad22f63f58fee91430de497948678be20372023c2e1008d21966a58d2290331ab402847b7a6ca1afc6f647a5a3e623244334767852e39f23a1cd391de647f239bc3d107a620ba265c5050a061b2c265472786ca0444860815a8e3b14f43b447039f9e2452374c5410b351b661d5831d28cd076e1d4837f0a8a076a369c22701291b0e3c493d28d6b179438d861a85d707fc17546a78b8218bc02846a58b6207cc301400f801e2562341c00f12a516a600787268b4b003c49941db801e076a2d0c00f1031166e007886488d3003c4624457801e231a20fc00f11410f5e00788bc837b003c0de43c3801e1eda12ac00f04a9091e00782468783003c1eb40a9801e02a21dfc00f28e90ec600794528653003ca3d430b801e5582182c00f29cd0bbe0078e4c8583003c3524293801e3fc2135c00f0d4d06fe0078d888367003c35a4193801e36120c5c00f08ad062600788ea830f003c3744131801e520a086c00f249103d6007943281c3003ca1040c9801e4d22061c00f25650296007876680a3003c2d4401d801e0072015c2450365006e028936c80330c143b24015807e0b02007c1930192030c0f187030186064c0f1802b01c204341998019031602940df8015001e061c0c48f470102032407480051fe61e649b281930056043406181e3066603d42d2859b003502960c980c303c600ac086833307060e1405289a6821b00640c9831b0da503860c9802b02f600540618187037e06247a3819301d200140708019005603240c588a7021a1e843cf838b12c9043600a80c303c6003c0c381bf03123d1c0408193005603242d2859b0e5204343ce801b0c8d043606481930e3a00642d285a1075a0a4c2b2867d0f0103d60c58187241903860618187037e06247a3801903160eac086401b87aa196a00cc0c90326030c0f1802b06621ca419580190e6603d407083b10f1211a40bd4019837e030c064819303c600ac198873302620cac007818b002a0064a9d826b003503860c48279032600ac0618189030e038c4d380e11e8d03d64b480f529a509ae4b6817a81eb03240c980c303c600ac198832b01ea2ae200dc193005625fc06480c303c60cc43998189002a006c0c3813b0252415c83381e920e906fe0c9802b01c2269a0c9c1890186061c88b81e3001e005468d86d88057032406181e30b4200ac1bd81932ad62f04098419381920f0c361418d8cde09aa064c0c9005608b44bb80c30326107a064c9a70192038607080c281eb003c0c5801500321d2c1d7953a81c30a1c0c940c98186078c0c4800f002a061c39b8d1b1e35030e06189170192062c0c681bf01ea0decab5863b00060efc07083c5085a1e5a070c0f5122e25dc4b18189030e3a1436183c101c103d607a80c302f506fe07a80c302f6245c0c4818712ee0ca407040f5922e03240c58187114d030e0ba81870316245c06480c30712092cab582ef0312003c00a81bf01d2085407a85810af21d6c18591f909324dcc04684e68617030c07a8785030e245c0c4818b01920e241258b0501d208542fc82ef02f20634ab5863b000610b41c7809712c6252418587a5139903d606182ef122e03240c3818b0712092c06f81bf02f20634ab5863b000610b44b1886f01e910062b0840081eb16942d0832d12ca0eac341874322cd030e48b80c912c2030c07a817911f103d648b80c9070203d2061c5a50b360e1c0618af292c3245c064818b030e25dc907824b070e23e6052896111f1258e48b80c9045a064a4a4c9b1135625244cf4961935a1b4c4b0896292ef062c0c393b5005525d61b3935092e31fe493f496d85de0292014c085005125a62d285a10cf925963a583ad2441258698289aa92bb0e047f9435f875e0d7a4adc49909e213a236cc189030e42ac36c8d08834306846ae49598d4a254a1f0c4bd07c21caa4aac36b26a1254e2a1924921d1224e9dd8892929f5094a2d877892931b2c93c9416928f069c7394943842e00c4109430386060bf41b0493f80960214859493b853a515a49cc59507c524de29984310a15191e1c5957485830b049b542eb80624d7a082c2f705d604122dac4430b6a065c6da864684134a741048d5e92670554a1992ec925f154497841c18382128a494c54f0a9a2c0a493c839277924961d5874d0e96491c3a7822104ea248691592ee8e4f0eac110827503a61d241c4872728660554a02472787121d241d5822125da4a14393491d8aca1b8c3c183af0ef9246e81f81471ed524661d58355053e181a48ad1531f7124462ab951c921b0eb495146a786361a9a122c04d04890fa62a083e88833120c20c490b8b5a4e6a483c34d28211f2602687c8843f14e410f40f3812e03ca481c54115b90666278819892030dec9dc48fd874a4e3247bc31b1cc523ce2a2959891ab0d3c46a44558f3629aa0ecc78903b1023e22a808e81ab16fc06a434b86964ab21b6c64d1b0509061b6824091df0eaca9348eb87563592353c3ab0d4d239e1a6956e91c30d949ee48df86ca524a46ec39b2a150ace02682b291b70a6c87545ab8b7216aa15cc04d057123661d2949091af0c7c8f648d586ba3862463c565252218e43db48c58aca1edc3be48b5890215c2432c56510330dfc1d481db8f0e076c9a047e78f0602823f1d3f110711bf61d4878b279919ee19b8ebc8c43)) (q (ReplayFast.packedGroup 6 0x12044dc45698ae222043dc944312a511161cb855107a21cdc478852d0ad221e442984450c7612fc32348f18ae222041f487b92b2a259a39bc3970aa223c41f4896706ca5654978883923e61cdc4e048f18a5a23c247cc8fb0716113c3f2874711f223ec1c58eef0fca245429689ca922b113c47887e491f320ac777899a905714b4482444f889e1f960bb89fc87d304741f48234889f245429689cb11f2126447d89150a5620ac39a87e5122e05cc1c587490a06054c47989330aca14a421b83c3135210e41c58eef021a041c05d84990bba048c27484ef097201740318647089e03c2499c8fb10561cd43f288f9122a245c0b989b30716140c1ca80bb1dde3634083897d06ca56547858839108201b48f9883702de15c4063847b01e1245e29685031436274c0b989af02ee245c2d38992922f0e4448b9595077225e41b38d6d1279245ea9e8838922b23ec0b989a90aa621a247cc73513e11f9647c81770fca27b247fc54f1ba123e63f28177140a05dc0b988f90a0626941b58751072a224409485a7131123e60bb8173134a0e541b5874507a60f441dc8839122a20c2415c8fb0e6a05dc47c88ff1056245c3f289ed0dfa2692498c52f1209245e4fa86fd135d20ae50781770fca20ac4f649158aba277a415c82b02462ada415c39506d605dc41589de91ff23ec47c88ff143524161e983d10aa64a2247fc1770fca281247cd2130f06284a478c55110d11f962a983d107a61d14297882f10f21f92434c3d307a215b44348877067220c2476c4bf0ff921a61e983d11afa0cf494445a18a82168239ac86911f605cc4d4472f8e5e1cd43b248e386361d9a0bbc17702f226a2470d4510e6f11ac9ac470f886e0142265cf170c350df68fb87df1ea20df4441417791c205dc1ca87370e0e05d424788f106d221a44ed856109e2132c1dc89eb1076355c3ef870f13d1238647f88e102ee123c10f85810ac20da42ae83950772224441c81230252263424c88c71a021bdc50948c78ac2256a0bbc17713951cde39b8a0a909b1afc3fe473782ee213427e87370a7223ac4eb848f0a7605d44268395120a0da443489f9043e1e3c50d8705282921663c7821e909b1cdc0ba88e1043e1e3c47d8a0f0abe14dc476473782ee123c4e543cf8d62135a0bbc17502ee23ec1b483cf0f0a283c1ca8e3d0eba27c4a578699107647e43ef850b820e0aea23cc3f907f6165400483e2879f14e447d853502ee158c47183cf07a2161423d89e3072a1574285895728be198c23988590fbe1cdc69c874512e621bc50741779426231c471843f02ee0e5c47c878f141611e44f88499122a4d944b9856106ca213248ac75b1f1e47e247cc8c710de25cc47c88ff82ea23ea47cc39711eb14d456348ed86d60f441e987471265231e5098a0f0e8e157c46348e98be20b52471c4f111c321a44f848c787a60f442998964918b18ec34c86468f270da498e8d388a17034c285478d86a20d24123451b875e091a269c12d11c111e61e983cf0aae1b2c939941682ef134c23c817709f612446ab891489a705dc27d84d30922355a285c3cf07a2157423a816e89a711e44f5839508f205dc2ae8175120a0da4269816f1fde4adc063895f132e0ee441d87df0b52250456988c489a711e40ba890506d247a2265c9e511e21e9c9de869f13b511e623c83d5139511e627d81770996124429e85850ac205e40ba84792542134c47a88ed1d7e238a269c55f07461d1c1e983d10a6a20c428587dd025634e44b544cb82ee1e4c0ba88fb0abe1d1c1e983d10a6a20c441c93bd135111e623c855f0e8e0f4c1e889a102ea23d49de853528c511e62af83a30e8e132c095850b02ea14d447f41778922283c3c684fb02ee14e42c2856308f214cc462447991d205dc3c684fb141e14e42c2856313f204ac2a587450a160e5448a417791d205dc094812b130a157c3c684fb141e14e42c289db08f22544463851d0a361d141e983d10a6e20c43ee8d3907aa25ac4e2920515a624c20bbc55f0746283c3a2850b0a6e23ec2af93710fda21ac4748a0f0e8a0e8c2858533122e134c3f888d1282e05dc1ea88f91335245e1ea89c489a70f4c1e786d709a523e675f89cf11f2259a474c78d043d142e1e983d10a161fcc0b6478d8f1a283a45ec69f277921a62ac95830fda21ac45e478d8f1a245c0bc88e889970f3c265886891d31e34474894902ea258c4824965906225624b1c36b09f615e471e88f5093225866808959907205324a9c11d12e52526474817511d923e650f83d5130123a63a284fb07a60f4429b8377106220bc3ee883911761fac7a88d390eaa4adc083869911d223e409594af23f2268247cd37102da0e544d948e9820e23a49b8897d1bea265a474c14707960f3c8b684131ed51e363a283d307a223a429b83770f1a24cc1ca855906ee1d741dc869910761f7c7a8810723f227c2434c3d307a21564417886911791e363c689a891d323a42ae817511e123a63b588e902ea23e2474c56309f605d41ca836b1c7a224447a812302524d2c37b88e8926720c4a1a49178aba157c4f5491582f226ca47cc8ed0f1a2412475c5630f121612436c6cf073604d43e844cb899621b4acb48c782ea23d245ec3d3079e04ac266447989220f4445e855d07a61d1441785330a56034c1e785850ac63fbc3f787b508f2) (q (ReplayFast.packedGroup 6 0x312c0898c149607088c112843c95f70e0495a8afb130d2c0608c8bb28f9b1dcc82983c2823331bc2968b008227054c1d686f70aca3aa43a582971fe6046408987cd25f217bc09c86529603154c2b7887723e63fbc63c4a6b8632067494081cf14d52bee0ce833095ef4054893825d22ad2bce1b3939895e30a0cabc4add8702261a548cb6f19c222ac5484adb86ce52ca56cc3931afa0da45474ac986d229723f4c3670fd12b1e2a8935c95773d2c35b805085df0bbc11a41b7836e00ec01b82349573008ca0745218a42286255ac4f32695261e8fb8986805f179c272402d806200bca4c802c83cb458489881e521f52abe98a938905ee13aa0fac1f5218d07a60f481e0930f501c4c349f786f615944d08ea90dee17bc72881dd14d619f499c800913ed28b6516905494d728b433e49c780a226344e345dfa4da2b2412640478bbe011a533c1f703d644ca526c1f703e2440a00cc749288e152400c4423884640121f8c3f10c39006600c898c83d340d40f44a418b820b4a1f7c5e107dd28f656c84a314550d2e1a5837b1b2e0f3213ec37b0cfe1d2c1d483cd04fa0cbc1128d1c94770ea423441e9a21207a48a84a2d844a38d2511d48902460602145d48115c509f633f828b04f913be2b2877309dd287e67191d318a11d7e3af864b2209287615c824a94371bdc47e4a198e9629021f8c3f10bca13aa506d3771419285e2b28ea8942b51646e68a2c9423048449549f993f22844a444a13833a52649074a118b1a085c2f2861a940b28145264a0f84460252506c9c70cf9282e02c805d27f128262b2889b042e3c5c30d4a05949e211451e46f186aa089418786f100a1280e98584e693f320144fc4a01a69a27e24ffc25113ba195a4fec3f3039a01aa49dc137127527ee928861a93f3578c30dc2170c360842432c865217e442c0f4915893ef165c0da49f5a222458c0f490c693e717044f349f1a7f613924f7c37114b927b6110837b281648e24f5c5952189148e291852093d30e9c110837b24722774318865681ff055407f49e7a142093a4f2c19d1c2a483a4f1d0491eee051c84649df82460f4a4eec2510b8a092a326c9830c991a560e98139276d1486290869506c1276e297852d177d117621880d308b927662b2864b0ca237ec1e1929093af04e409b80b093ab126427280672695274e1cb8393179127462a2830a939f06fc22b49cd87121ac448192a90ffa3e3a30dc5bf0c35272e8f98958939300cc81849ad82aa49ba058c9ad016200724e3c22504a1233e3a58221119d27167b4911303d644ea4e1c0d328ed27062a99534937f37ec2ed49bd8c6653aa4ddc28b0efd26ae09c813700391b9e14283bc84ab152437389ab04a926e618c93f28ca70a5c18a464d8ca6193402849ad935a00724d9c04d1ded245604a947908762452309cbf7190e5164644460d8c1a184c02849ab8dba1c544d549b1893e13a24d7c0f90a510db6a47836c935b4be492b49ab931a191a4d4c017094244124d3d595182d269614e842c93471e7c68649a1a84a516ca544449a8de1124323499f8cc644324ced2370561266e1c480a09333074c7f64997a83e062a4cac18b0ef5264e0e3821493230a7400e46e18f06507c12a94f3037e1b843bd46db8db606fa4c7c5310a5a2a024c6c6510c960142349d0ef287d0bfe17f8693260d24fe49f8bca931747cc7f78c76931310d42c947ad8f5a164a4c3c7df23dd26162ad92f093071d3494249818aba36ba49fcced1d1633420bbc177127d1ebe0bb87ae8f4705dc3d1459382ee164a442c177110920ce0bb88328f5b05dc3d6497f838e19a4071821692fb3fbc6684447812e111a4bdcb75115632f24bccc1d09462a624bbc84318ad25ce14b894a92db299c69c8be492d715746674969862e4fc443b49678a5e417441a42598fd61fb43d5882704b125961c48246837706ec142910692c7540c95b42678702067414b826692bf0ccc188495b872e0d9c745828323cd1ec63d8884492af0c9401a4953872a0a0cab18fee92a30a5c18c82a6928314dc3ee88bb25164fb249ec3431ced24163f588cd129a4dc43f2c6c502464ce2222c7dd10ee22ec2c78ec50add0ce639a805082ef11143f285310aa605dc19c89050ada1d1419e887710f236448f987df024625044d7812b1a724adc4fa8979132621a637b933887a3219c273433982ee1f941e884450a62286c3a2890482ef1f942a983d1088a14c4482856d067221dc43c91f30fbe057408381771a724adc4be899710d21afc6fa89b282ef24f422285410b3605da4a4c56506860d243bf948f08d125061d9844502ef05640bb817a927b0f4422287e50a6205640bb8905067a36440bd893d025627e249ec5410f0e23c425a8ef887a71bac99c43d18fca111429883d307a21d1c2a8928892670dfc18247618a82030c3b049318d7237d248bc29f2981245637386dd00a123ee18b803491f315043b28761068a193c324819307ae42bc0df48f186fe1e1c3b2482b8a6a027c39bc39522451cd624f8e0c8ad30e1c96c444f844a088c8824445889e1f9422287471261111622787e50aa223ec39a844513ea0e2c1d18569138a05cc77789a1023a25ac1b2959525e220e442091f3106e4d642b8846b13b515a63a3882a888b23ec0b98a0f089e1f9447d88f9135211142b483d513c6) (ReplayFast.packedGroup 6 0x4bb431b8355160636c425492088c6f4bb412582c5125516ae078806b01e9129e55f9445163106b6360811f035908ae2968aae8027044c24c8043002608ac1e585670f2e15c443d87d907522c14277812329ea2822115c1130ace010c3cb80130ee608ac2b2852d063a2c14427401382260f2c253856700861e5c08983a90aca1e04115849304be137c3798a1700263b641a0c0e315b20d0480341818ae221dc8f98fef073e568c0c08a6517c64c14627401393f6004c0048a10894f159c021879702260ea42b287810456124c12f84df0de6285c1bc83231f3a16ac03a89f3140508ae08984990ae221e48fb856700861e5c1d48565000216341bc8323160a27e43b984ef09ca29ac504807501d23c64926924f000a005c47b82cf06c2129c31b822a94d70c8c1bc83a914d604e450d8297039e19f431a8ff315e7055caab800493f3159c0218af30f2d16ae4fc85aa95e714b457945ab93f603c4ac58d610b561ad2582ca0100ea44d487894a893e7067407a8e9b13e62792579ca17155d288e8fb87df288a2b4c5524a05947e2b4c590458d8a5a28146e68b9484bf453c2b28a170f0246b4580825f0b1a4482021c1132a26010a501c57110f21f7c29695a313fb11545698b46848b0b3431d8003048906ae07a898d04a2093c11292f903560142427c39f14451f166e68bee89e7047c00e448394061392021c04313fa044c296848309e62c7c0b98ac7082a174e2b88877119247cc5258aaf1b9a4dc44a687e5172910562b8887711923a2c6258415074a0c5c58444f3808627f4241857110ee47cc57940438226544c4fe8043074311fc296811319b6337c5e18d350aa20e846c88c4b291615b409186c510f24ce43ef8c151a720f160b98a8e8087044ca8989fd02260f14021442b952a568c6e68c511d323062021cb1f0a5a130c279857110ee23248f9867f02e603b407780e700862bcc8d083ed1d3210543378b04882b30546e68a8e87db2abc7458c4a8087100c8e7916720463f747c984150856010c8d291d70ba60fb40fb884f0f8a504a279c4f323652c165ca8dcd14952bce5828bda878b27f4089817307960f145794b1f8a5a2c8a579c57110ee2c7c5848bdb149639dc6e68af2961315c443b88c923e62c2258fc57110ee23248f9852d163e2abc5828e8b29161b346254b25951e292c3378aa69647154c2b7887723e62c7e66d8fef17ad2c2e2a7899696132c147458a8f1b9a39dc14b8c14960b3fbc66f4b01a35a453c130901095e70a5c5ca4af1ab462eaa56cd155224a09748094aafab462e924fec6e902251d8e3c3898d1c821d8a4d9cccd0aa6508a49bc36706d62d9a03cc07913f91ede1c287b68b8b1d1449b402b8b8a00aa4cbc52d215922961e588a488932abc76042c5858a26ca01bc0370891245e3c1899691ef0e04a1c48a1874a2282304c78f0c110bf617e95188dbf1b7c48b457d875615f21e0c3ab07811c161bb87048ebb0da43ae4891872a224215bc351056d182627e8608891702e411a4113822632c447b811309162ef466489cb1fdd293e2a789db9992274e1ca942291ef044c47b8cb09373048c55a48f78226122c1ca854f177a23dc7f791f310720fa4aca8c0882330e542a98d7c82270464245847f0a5a044c66e8553072a42d2089c11908fe2f0c245811908fe044c4e9852d08fe337c80194cf11120984abb4113823211fc5e1811909160e4c864838b0a5a11fc2a995a31afa312c1b3836516da305405c8113046923de5de8a83072614c41b48d7c8c7f568c3cd456b82224df2098c38502621d92245c119056b31bc23f8c788303154c0c0856b025221dc2458c4c82330ad408c8b010c7e276c47b89b9072a154c2b788810f72565452793ff172d293e2a9856f11021ee41ca8e8127fe2bcc59549b993b6154c2b788810f7205345ef48f793b6154c2b788810f7223040a68a4e8c7f2c0408c90c90c7e14b45de463f872a154c2b788810f7256541f48b948c7b220c343809d8b1e4fb404e809b0c7a18fc3d64119856a04641c988f7137255e43d28f4e937314b4298852f199a2a249cc83e906ca303a47bc11911ee15442b789a791021ee443b87a5077923de08c82b52a6e1b9e0698cde8b4f24ec05442b59602154c1ca82b50dce276c2b78877110247cc3dc816d0246210caca85a7029a2ea447b8b968b4f05342b385a717511b9e58082b5134e0e54373852f150e55e4141939916ce0d9405c8d8d1819269e29686e796020e542a9856f10ee47cc0b6812311021ee4a9b80d3056a1b9c56c86f7075a269c1b5856f11021ee496749a7934e26e45844ad98aa615bc43b91f3108622043dc953701a6053462742b5856a2b645808395273215c41b1836706ca0da443b8b25171a290c8f980b9108608d40898b9c95b30ad45808ad915e22d8a56ccb01056a2b641ca856507123104abc8ea90dee0eb4142939915fe0d945358c0895b3154ca3e92b6856b2b6458085530a5a15bc43b91f3108615945d28ea90dee0eb41ca85530a5a15bc44087b92b2a21dc8f9816d02462e5432993f3273217bc1b4867d26ee292c31a82b495b32c042a9852d0ade22043dc86e70fd20e54aca887723e6210c0b6812315b22d1c37b83ad167626e455f4ad9960214b4a9b80d3072a154c2b788810f72565443b91f310860e2456c80b9046a)))) (q (q (ReplayFast.packedGroup 6 0x1ecc26f83a1006a396c7a9863b0ca2000c6cf8dc101ea036430344df874e15943c393410efa19dc36286ed0ec50d0629684df1a720d04094857313c10d066318beb0f0e0d0226fc5530fba47cc95b8c5c89b7004c257852d2b46317a26ac553159512be110837b074e14b447d84af2b2616a406c85a5085a0a3c14e80f50496063c9e48c2c895f154c296856d10f21f7c69c8c2a8857154c1d3852d069621dc43c91f31192532c3ef92b726e225341108d3915a6048c3628b3b26722d1a1a5c5530eb1086e1a5801304361bf42a984af085647cc95b8455063e4fc4553442b917610aa257c6fd074e088455383c58aa6532c43b8997151d086e1bb88ab0dfa0e9c2a983c5170e1114a65821b06aa2d1c254c31f1ced11161bb852d08890f162a986fd06f6489c9f78879132e337a1d0c87710f247cc3ef92b71a722fba1a5c01307420f141f6834a8857511451c43eda60a22ac29688352b4621e459d884b168d0f1641a837b10f2489c29695a3078a00d418b8454878b20d443c91f728b229721d0c3a10a5a0dec2a985730ade21e49138aa287432a8c4558b8286972a3c47f8a38868315941d4877d0de61bb42cd85151f521f344c68225069509f6088812326f9044e1409320813b544c54340438a6214ac543859b1511004e0098bbd013a004c08980430a5614bc664859b1995010e04e80130226010c130c6fd1995010e0898013013a0e7c02180fb196a1ba465b4043873e010c07dc0d3299d010e6598cb7106a568c6c888791876048c8fb86f7008502760098bbd002647c4658404b971a34e45214043a67251646014013802611fc5e1801308fe044c02586fd19be004c23f80430226337423f852d013a1fec1e2409d8aa24b42025c0130086044c025847f0a5a15cc66e8cdf2aba20d4ad1812310f2312c8fb86f728b203ea025c76b0742004e02580130a5a154c2b7887910ee47cc04e92b71749027608986fd0fbe0e9418f8173013a06065ca84a31495027614b8e7717b501e642b91f3086211cc1f284e509d612540918831067a05b2025c0130456044c0218013009614b42a9856f10f247dc03c81730dee285c089858d14d612a203cc6f7267205cc2c6404b8aa610ac04e40138026044c37e8043095e012a009c52d0aa615bc43b91f31fde004c021811304c201e41a0817303020de429685530ade21e48fb887723e61354a2283ed09b60f2c770827c8303044c021801300f214b40c0434180f2098429685530ade21dc8f98fef10f247dc26a944507da0d040b9837b10ee47cc7f7887901da4bb413e84db930e4adc532427d8aca0f2c191827d1f511356ad18c4e87db568c5a1407984c2154c296856f10ee47cc1cf816d024627047f783ed16da211c37b8a17018e0ea41bd83cb06220c3c2f789f7053a283403c80f487db21e48fb944519b909861f685530a5a15bc43b91f31fde159c3cb8a1f05ae05cc13043ed8aa614b42b7887723e60e7c0b681231fde21e48fb88c9129a1b1458f8cdd1a6a21141f680fba672305204ec52d0ade21e48fb8bdf17ba21c45788845165a2e641bd831702e60272009c113002603ec37e8bdb022603ec215c1730a5a174a16ec3a5063e52ec1a28e7681f7135408980130dfa010c025c04b064a0de42b888790a5a568c5018c5f130e1152025c1730a5a012c12f95a30f89012e296839f13825574025857110f247dc3ef948b200610ac336818505ba03ec62f863d08a9135600984af82260e9418f86fd02e62c22215c57110ee1d1c80182650d0a10546158dcd154910561bb89ee868305cc0c0425fab4629ba0f4d4451522516459a409da3ee2f7c5ee8a51288a516459689871731004e04e80130aca07a41a0894f0a5a08ac2b3839f1382031c12f409d8ae221dc8f983410ace044c009804302e602747f7849309bd02762b8887923ee1f7c43b88c923e614b457895a326b22534a289371174e25145d48a3f0096175c363812501390d060898013108e15c443c91f710ee47cc16b80431d3205cc2c68fef04c314b420a842a84bf124c57b41e98226097c2b280131f520ea40b9877d03d215c443c91f70002010c13083cd064616341a091b31dc2135426d8a23232a17ec57b89bd095e14a22fdc1e303fa081410181e1236a3df42d884090bf509861bd8a0284bf004c0f4857110f247dc08980430a5a05cc12f8323078e16341cf89c1018e0d048ab8af704c207f48dd8a2d1405097e0898043002605cc0f4857110ee47cc12f8fef0682137e8ab87a5143d097e2b8887923ee1f7c296858d2b460de45028a3f130e2ea20f4c57110f221dc0898043074a211ca4a88d9063a0d141bd8e7714462e1a009c11302e6097c009804302260d041e585670f2e126426f89a10c4615c4115863703d22714018933f01020174277463790ee47cc7f78b0689bf159c3cb87730ae221e48fb84a90b1a18dc1e584de8c6f15942969315109d137e296831102465572254c3a9062e286c9f984a78bde39421a0c5670925097e4fc856700861e5c0898013142e2684311857110f247dc3ef852d04be0cbc1a08f6d0926038c2549172868328f450a95a315a9097e4fc856700861e5c08983a90aca1e0437986ed0026285c4d0857110f247dc1bc849304be4cac26f83cb0682129a254d13b04c2401a253cf9d0002271425385ab01be) (q (ReplayFast.packedGroup 6 0x28ca130c3a32175046ea89817a815314b4054881710f21f7c569834114ee212c5c440a992f633ba03cc39f2175010e41c894124d1004e0218261002601e4702867501521b8c2b2874b02a6150c27a861281531b8c70285650932150c27a8ab70366130427289d5023643c420b83d90e7e0bb420f4079878a004c130804310ea01e4054827f16d20d9c1e0427f80f2098443a8043078a09fc8ee82c284ff01e4130887500260f14021841901530fa41c587490756054c24c84f50d62240c95486df022a18142e1865b11aa18b42cd827f03a60c0c34180a912290fa6665813707d223fca2143c1872a311c135c5531b5d04de37583ab02a60e0c18d83c1052e3d2c2158695257e014409b826b24124c3400e82cd044e0b121f4cc0d095e25621e2c01304c2010c1e2891d1c0a19d433643c58026098443a807907d2136c1e2836500f2098402191dd18110f161ca83b9107247cc1e28419a6a21e6a1f4c22101720e1c128863b072a353466442c386ce0d94599404390ea098402180790026159c20c890d0586148c1b3836507d22cca291c395077220e48f985218aa616421e2c843188d0b0e1c585490e92054c11080b90c7a094411a864b058615941d781a1078a14841e180ff0a4610f49488011027613bc55a90f0858702e411a879f13460b0c25c91808cb32d941b38658921b01e443a83950aa6243232cc659188512a61ca8dae883321d41308079002612a426d892b16c60d9c66585650dee24cc20c855313722242499c367072a4e62495c01304c212a426d887500f22d8c1b388ff296512a643a804300f2159c3d08847095215441cb890d949e508c65a48ff895e20e247bcc732b4630ba46cc3690a62046245dc0ff024121d603c804318dd15ce69c8bf0895331d41ca89b284c3010c864409d8f224a82021c079008609840b98043013a154400980791f5a0e9c8f994cb256e0d542548c40808705cc2b980790086568c62080790aa6004c021856d10f22a0c5658c0911f63a643ef804310ea1e1c45d8b6890eb23ec74c831706f21f7c2b3879710ea285c434958d121a04e404b80051fe522ee1b988f68ae7004c03c88d90ae605cc69a88bb11fe30ea45dc8bb0a622a0a47fc55114fe14c4565856d12d2300a46cc07902e6236247bc15d020e1afc6fa48d9998e15c443b91f311924dc44a6812311b234d43629339188123665418dcd181122ee1d1900308d6533a43ad1f716ce28d45b2945912e62cca3fdcb470ff6153c4388c5e909f125441841a383460862422cac714411fee62788ab14c91f3643c8b0a85df15241c58153075e15943a586f7142e3fcc33a822704de26a4329813901520bba24fc49f29811f1619193b88f7b0f2c9f8476387564bca336c3870172487c32b863d870e088405c89dc8c6f08844534613956e27544d4813a8bf71e8c3de459b82360454234c0d701b2007203cc52d0aa615b403c855308d221dc8f98591a56e1e6a1f2c0d9039209e203cc5530a5a01e42b6421b89b618da03cc079072a154c234801310ee22048f987b923c605bcaca8123018e137c10d86eb23b210ac59d9269050e2b5a10dc01308d2154c03c839510ee47cc0b780c709be478c09183ab02a6086c2b383e50e920e2c2c88297257e0d84098879f0dee285c13786528b23004c234887700f2154c1ca91f302de031c26f88810f7256542968b3b06ce35f22c6c1c70b2219a21f2c553072a21dc8f9816f018e137c29685670f42211c257858c80f311a403c821b0aa60f943ac41318a92511c302813087cb0ad40098877095e215c1c585490e920eac2a98153093231e42188c850aca1bdc50b8a190cc619d44de843d08e6024c1f28361120e522226dc3ab02a608842d4842d017e035c06c899080f3154c234821b0026136c2fd861310ee1bac2a9852d09ea477415a8c790c6e166c64485651c0a198c03c4637870e088405c80bf114e487c4ee94090cae18b4a6c45fb8aa6086c00985fb0c27265c63c45fb8bf621da26dc4690436004c2b387a1108e0d2c43b887923ee136c00985fb901e174e2a985a7856a320c2cdc871169916366be942306ce2e2a26fc3ab02a60e1c11080b91e46260c4ee860689b70eac0a98c890c2651145a9822110ea0b1445344af8756150c8f988c929961c2c1a3822703a604342d3816688d3086c864442b86364da20d0c3af0aca517c33a84690efa1bb433b874904420e241e2898d0342537a1e2c389075e088472d83c50a2a000c976863b016a47ac3b485db03521aac0df43c5875e08844ec936123d602d40d489be843705cc10d43a190ee21e48f987df256e34e45698b2e84bf34e45698b3e8437097c10d80130dfa0e84a898cfe87430e84a898aa48743544c2a983a7074247cca6592b706aa12a462f43a18a5a1f7469c8ad31856255c5c243419a722b4c59e425f843614b41a083a1078a10ac374825e8857568c53643c5954a564c55343a18682154c10d8013074e0f141a5887723e64adc5528455119247cc38593f103aa08a41e589328683154c10d80130a5a10ac1a083a12b4615b443c87df13f90e862a9852d0742564c2b688790fbe2b4c5c343a18aa614b426a856d10f21f7c5698b8b167e1d2c50b886914360de414b831700ca09bc57983028683154c00983a70a5a0dec11084af09b61d241a0856d10f6) (ReplayFast.packedGroup 6 0x544c65e410b82e60f14011810b15060fa629882608217008c2a88013131e2a0408594bd19790f1601183c50a5e33221e2c2610743008c0098cba86970e6c36787d086833c0473f8c42867b243c0968444860b0c14ac88db911021b2c3dc944318150c16602830386ca372216ec17318d906062b98a7082330c6c4b9410b8746520456587bf1b2230f43f28c048153044492a402380260b7401180a90216046429686df069621e48fb83c5045633aa08cc0a90216008c16e8013082e14b436f80b9070e14b42a9861310ee21e48f991f702322f2c336921f0cea18eca8689770e960eb437284df01b2060208cc5530c2621dc8f9897c821702a4085802305ba14b400986df02310bfe18c8f1c823314b42a981190ada22043dc8b7306ce52ba08cc5530716054c05c8613046a21dc44091f30f72046426d88cf072a38a4aca884317c904662a9861310ee47cc4be8bca8217008c08583670a5a0462085c10b0046004c29686df16ee09fe2a989d28217042c407802283034a442868221070e02e431b80d702ce00ec07f801c821702a401182dd002614b42a9838702a60ecc3a585670f42042c0c082210cda233c33a8eaf05fe1dea0c0c9d3179d042e1c985532846270c66940a980460ecc86440238a5a02a431f8023021602a408ec297023a363471c83190f6d02a605490c8821702a40c085d281530b74011818101521d640b982dd0752042c0f4c78b1fc5042e296854d0ada21e48fb87df02162b4c0f4944508fe2a4a0f4c8711549042e51c8b8507da2e0a054c02303020b743ac82dd002605cc1bc83030aa6184c43c87df23ee452c0548ad3288a2a6a054ca3716ee0fb45ba4023804605cc054810b056a07a2115c38b0fcd086e11a8107294d07a6296854d0ada0e2c43d87d910f2214c63c8431294e041c223410b8152060401181730a9a169a054c013004605cc63d40238ace05ec0c082dd002602a4a8989030a5a07a43c391df043604fc197822b03c615342b6887b0fb221dc8f985670256568c69e94a7029e426c4728a5301a2032c01185010216100c1a0421b92061534296856d06fe1e1c0f4821b1496477c43b91f31a7a031c18288a884bf07c487d421b8a5a01e20f4c52d0a9a15b443c87df15a634e459d40a980260b74481854d0a5a42ec2b688790fbe47dc0f48877067a568c42b80a9151e10c423f88310ff61e2c372831f264a198c23984c5231d07a612f8d3908b64fb2054c013120614b42a6856d10f21f7c0f4821b0a5a02a41f6825e8457568c53241e98a5a15b41d0887923ee1f7c0f4847f2b4609fa0f4c52d03d2097c549421ba3ee1f7c1f48a5d28b22a8a0c0c21b1d02060410d90c902e61f3411584190bf508ae11587cd85ba004c18187598f0e21ba10dc181043614b4ad18c30882f1e0c4cd421b8302086c20b852d0a9a15b443b91f306f60b742fd87871a7a031ca1b83058cea19dc18245fb8a5a15342b688790fbe21dc8f990bb2b4634f419a80c713d2025c0af8454882f004c2a981730a5a1d6443b887923e61f7c95b896c84370604009822b04350fa661584a3154908ae29680790455086e0b9834b0a5a154c10d43038aa60fa210dc87710f247cc3ef88e3082d060616e874b0ace060410d88fb240a054c0bd421b8436004c43a421b82e6060410d831705ba477c296854d0ada21e403c8a4b062e0e044c38bd88437060418b82dd02e6477c1a5801310f20e0454c898719d506060c0821b0302004c48687cd0a5a15342b6887910ee47cc48a87df045a17ec1818a548f9b14b442587df0f9a31da486c1810026240c16e852d0a9a15b443b91f3121a16a448ac0c71a792436296854d0ada21dc8f9822106f60eb469e80c704ea27a40e980f50b4a0a7446749038aa61d6443c87df12f10606009818102e621d643a852d11ff01e45d948759762154c3ac898b10ed060600981808bf7128c53a43418bf601ca0c0c3410a5a15342b6807910f21f7c0c04341869621dc43c91f30fbe14b41a0847f10e90d062a9852d0682238e7f78875951634e4608484b94e634e45f944478a86111c0b348338aa60d9c1ca8d7c901f14b436f465b872a565216ec65b05ba004c2968ced0dbf15342b6887723e6560a32dc6df0cb51a561aa8347059d0a5614a88328cb71a5416e85510026196c56d8b728cb7196c42046958d2a0b74296801304c23a0440793bd1531203e2968841106e222234ac2dd00261a5436fc52d04c11a5660e83970aa214b41b28d7c8cb720dc309c99719a10cfe1b2828703224e0419f82aa8b231acc47145238256053a267c4431e6d111636b84ce88574ce447e932f00ca4c5c966441f83aa45a216ec2dd083e05cc642441f883e004c296826118f5107e0b982dc882f4adc5d043c5a88a2dca16ec2dd190a004c553852d0aa633b42b6887723e60f1420b4419806a0f2c43744179ae231821e2c52d0aa615b443c87df1a722b4c1e28c2d11f62e1a1e2c52d19da01e45ed42dd8026159c16e817a86072fd45a683810b52489c64142dd8a5a098454c83c5082e1544296856d10ee21e43de93f1101e1f7c16e8302882f14b45e585510ada5574a45887902461b143ef933912f10fa662a92b723e633ac2228a98878b14b41e0d5a318a90d065c8902b148d0c0e2968d3915a62dd459b9481062e2d1213fca6d10e2))) (q (ReplayFast.packedGroup 6 0x19641c982db1c4a2f4a283c3df1bfd115e114923084630e541da883923e620ec1d583b302221e4c1188503051e05bc0b680c702460c3c2c68332884b188c86743859aea23e43b086bb0cee0f5a177c46307be10e400e42418482192432789cf07861aac39a42418a8a55f46ba89d10d7a19dc22b4231903a1f7c0ae815b05560abc283823f04620902158c55912d50a4e1d78783292e0ac4149834505de06fc31c805085df1e0c35192968563167433b899483f319243278192816702cc0fc8b7b153a2b4c3ef883b0fba47cc1d983950f9633941588cf70a2a3b349b88c5902461bac8ec8acf16250ac648e87e917a507e65bd8367016608ac67b81f926a231620fcc0b3045607e20c6c18d19ad07e667b838b0a922dec0fc86b32b3a0a5c18d82ef0c760b345e9818f0cb208743f4880b270107e667b855f072a2dec1b38c211d7e5654978889119ca20e441d883f0cc6048c37591f3101220744039359018e0e14a328fed1626545c0dc828703f2051c19f88c505610e161b3869c85df0a5c359831b12a245920b3c8390a1254f2059c0b3072a2dec62c83671302335a098cba30c263122059c0b3072a0ecc21f81670f3e2dec66b8cf71842256c1c28297159a2f4c54e83ab02a64afc098416781660e5421f8b7b19ae30841b383b91c7a2b3441c8ce5153a47cc1778fef17a502ce1d9842501660d941ca83b9107247cc22a8e4919ad02ce1ca88f50dae0eac1b283b3087e0e543a486df0f3e0ee441d881d21ce054c2a4838b288e343435486050d3217040618dcb11aa18b4147829d055e041c0b380b30bb51b7e36b86df0dee06de1ca8365077220e48f982a507662dec54e8cd7036e1574448816f0246031c2c683331e2a2c4a2c6c3ab0b191b869d28314836f0e2c2a49449036d1b7e75f8ce48daf0d9434ecbd30d27184c66b465985062dea31fc3650c271fe4a574607954247c4546434d869a17ee1aa829b0c0d174e3f183b88b232f4c8f88cd68a2b2dec2c88a9c8a1b1e0c286430b87120884126921f075e1d2c72d81a90bb619dc33a8dfb0a2a0c2a2e4c0d70039129e1d6928127e6129c3c0450d875e1b84286945f0efa19d448b45c584420ebc1c485a901be03643e1921f13ba260c4c681bf03aa3aba2d3c50902d9061672a886f1841060e0c181850d0916465e9888b18fd15ce1c282468a5b1554218847d21c514ae2af8747109e3402262c5390981127ea70814c876f0e4c14283b689170ddc2e4447f8f721712239c7f30b89116e0c988ca873b0e741fc44478f4a20e2222d20b056110661a6849e882f064c3c043ed852e0b4a1e2c5352ad90e863668692873b071419e434b84420eac4d2433d8bda4d3413c43058012036a180c9e706aa290216ec69d0eb90b0e09186f7118d09ae3c4946c84371b8c36141438246231a08dc3011b9d02a60958037815234e2011c10b0236050c10d8181006e008c009826b251a04ac16182dd1b1a02e415a865885bb0ad463842c3985e38f47838367020e122c5a0426b987a31b41c885531b5e0d9c6c680b916c108be28287ba843743240c0c11b02861d640854143823600dc01180130302050c1c1821b0a9a23dc1ca822f2b4636bc783852b126e041c96c422f845e311210dccbf187a31b41ca836b04d506060b98143950e008c01b95a31881046e0a180370216008c009813f02360e2c2a4817304361e0c0c0812b21361cbc843421b804600dc00981810256086c5f08c0b056b0d2c28295a284373afc6178e5518e1060661e8c0518da04a42a983651121046e01b80130046159c08d81810a9a0ad410d95b71596298a15acbe11226295a10dc11114c639545424181950213546024143830200dc00980230286086c0b98ebf11ed086e5f091d31819050e65f8c3d180a0dc4094855311220b72025c52f2a1900de01b804b023a154c182802313b631ba01bc10b00960cf41c580370d62050a01bc0130046012c19e8305197604ac2a6821b006e136c15a85708437004c011804b067a0c1465d812b0a9a0e743f691f30fb221dc2b8821b056b0ad41618890843702e410d439dab0655243e540378026008c025833d060a32ec43b91f32b062fc4095887b0f661f641ce94a7029e041c0368235017203b401b8b49056a078415481910e262ba42fc8992867b012c011801302e632ec19e80130046012c65d81732b2221dc8f983a0867b14bc6398ebf18190c160b9804b860a159c025817b02161e1c74c404b80462a0c01180130a62012c1e2959110ee21e48f987df1a720cf21e2c8d918d9012e298830502160eb43a5802300261e1c1bf8cbb2b2221dc43c91f30fbe01e469e804b018e16842a0851d11e2515435486bb0b5224643028dca860b0c1486443a1ab0631ba1ced58318e10cf6ac18bf0860b004c0118cbb03020c5c14b8379150e564443c8cc912962a0a0c0ca870026008c65d959110f21f7c5438a831a723022085c0231996042c0118013197631042a8839d0dae0cf428287be82170f1408581810742008c637811d00463afc60441818742060408583c5004615441828591020e04ac1d185ce860b09842988a711d7e295a0c0c10b078a008c00985670f3e21bc0c0853114e22a1472c8a5683035644182885b03010d062a086bf22c9042e1e280230026042c1f680232a260d021f6cc3d1a6a) (q (ReplayFast.packedGroup 6 0xe7c0b787f111a2533c29882db154d136e0b984db073e1424069852f1b22048c434850dab46312a284c52f073e533a26dc0130aca076c26d85311549136e009856503b60e7c6c894cf2b46048c0698869189d124e4028482888b3fbc54744258232241220ccb9508320d2c0c0809d22be05cc5ec852f0aa615b4212887910ee0c941bc83a5052e046473b8a50884b14bc557441986962f5c2b38419088a1e5c74c8173084911160c0884d0aa605cc35f8425074a0a5c18b8df5020e292c298856d10ee21e473b87df2afe2cb2212c4250a622aba212ca3f1a6a294220cc173084a20d443c852f2b460de45d28297062e1062212c75917b110664a58a4a856b04ac15a434b80463bc4864409d8a8a0272197c59f27a90c160d2954e85fb19bc63c42db9d162a3a158c3d518cd0abe2928dd68547041c1174263893210ca12dc283147109661418b8484ab11544878a98848b0f5453d42418a5e14c4530422f8d724ac20ffc12904b205a412e825b289906c668390be83430e546d04101838e0eac19086e529b6548ca35946929de06fc06b80d9020218544a1801c831b397c73b417d873e50320a5c54321d2166c057868282831994335888482634a0c1ee870e81730d1483240b3807a0f8a03ec00b060901de03e80770039006605980190caa4d940598019026211dc1e580b3003204c41c480bd0caa487c9608efd0cfe05cc0a0814b048202e20a5c0b311da00620a0cc13172647c461341318166006405e87fd02f603fe25f8234807702d46cd4019803221bc01d80ff0f221e1c62c814119ed03fe0598019052e00ec18b83a507121afc12293648173181c524403b82f6006474080b280330064a898019016600ec1c480b901fe2f9c6118d35184e1e1c0d08c1b0d9e4f1414785a10a3a233a07fc1310172006401d83a7016608840b9814b01fe05f414888dd198614d4a1e93d881ff006401d83a7016608840b98cf9198a316c66c81b10a6a0a4407f8ce682fb30fc29a94cb27b1052e534822f154104c605c803b016600640b987870342384409882b1022256dc16d8c3e82632a7c5348e55152d02e600c803b074e02cc11083890b52171406c85a50696260c0d581d501723bb461340b9816600640b9803b0b8a0e9c11085a901b21694216828f07120d2c07a824b031e02e44c181ab03aa3bb205ccaa1198a14d49e4403b8032544c610803b0172145467940b9807602e400c817317aa2a846628c5b219614d41488aa106de34e409487dd23e6169c13140b9807600640b986e91c222a74610811105b602e201dc591007633da07fcd390fc2207c088836f01660e243a493c9055e063c34c824b049a150405a88bb24f900ee00c81732b262a746108111007602e65dd8823197100ee29a80a919c9006663f817b0262006405980b9046a0884453803b0c7a06d426d8389243e03fc61080b301720884453818f046a041c1b28291055620749ed40ff8a1a0e541108be718b60d940be83b91d7e072c41c8c53131a532c12a8418803302cc0988221114e063c26d8395017208d4083832d029600644d18699088a063200cc0b3017208d411088a7007618f40da84db02a60e243a48c8d075e233c00c80ff0546166c92382750eea06e40ff82fd01e2124c55a812911be4214a928c228297054c1c48be706ca0ee4222883b0d3220744d182ab051e233a098cc7f18420cbc0988dc5084904c6059832f017208d408383651b8a565441e87d9026204a40a54447872a111caca444586ca11141dc432f8b220cba212ccc1184223d454e432f98fe0cbc1ca84250a12292447a8b928a1330841ca83650c2623d4546432f816602e411a81071e0e33942a48153072a0cbc2b28847142e1264a47867d0bda13bc09185cf0aba335a212ccaf180e18fc5dd432f984e2f541b2869285b714d401b428181ae5212117c8dd153d06c6096822e831b308c69a8c26830b3b349e18666825f0efc17740b3830a33dc0598c7f031a06c409780b318fe0a5c18b83408363061467b80b318fe14240c6cc592a26050669a8cf2825f02cc63f832f025e3164610818511ba33da097c0b318fe0e942c69517162630845bd818519ee0dfc3a48173153a04441d1855f2a5a33942a081b1031a2f4c0a083cd025e1d94a2a86990b821aa4a27881b23e605b40b78123018e23bc48c82db11a9050638383cb0f7a1f745698cc107aa0504212418d850206322c6cc21030a33dc284851591ba3162284c0b318fe061467b942d0b2106160598c7f030a0cbea898cf2830b02cc63f878710de1c1c0c28b7b016631fc0b98a9d06e63084a8b91df065e564c0888ce5025654b419d814b0fb60aaa0c2c0b318fe0ea43c3837f292a4c8c62c8cf3030a1ba4672422f822238743678555006e08bc3ea42db8df222ca120c1112089047674c8317052e0dfc35f93651bea4dfca8380fd25d2172413c40b3823a31640598b7b12ea33da08ed0e7023a02cc67b8397184256540598cf705b620e48f9932d095e3392059cb7b06ce02cc1208c58870b1f647db424199ae08c62ae84a881672dec059828716260b6c66b855d06ce38f41ca8ce50dee52bc4488839024647cc3e0858c836f0e1447c86490c9e1aa40df83d681670e540598cc105b60a4c5bd8367076a20e48f987cb19ca090437b8c21046206da16dcb7b17a6) (ReplayFast.packedGroup 6 0x95687a8b1d22b5089e2a985c10ad908763218c82840f18ac3398435113907a61d187470a6213642b789c110ee21e4236884f091507963ee87df2b0247cc46488e083af096c5254119927a04620d1c527055d05be31d800308650586306873e823b18546b5411b894a10ca08bc05f25f9035e25a85c4813b1d2c1d78e5b070202f404e92ed119d02761c08221017a02b41e9825113ba075c00e40358ace0a94009809d00460e941c08221074e00d405e92ed143902de2eb91f711061a1c8fb874506ee4fb4441887f0d0a16cc3148294813b008c778856702f60a9400980b701ae0de404e8117023614bc08e8aa719da205cad188790232318208ec52f04c22a6408e83c0823733ac55283e919fd045e1528013016e035c04e8553023633fc553852f022d046e05b809d0746046c29781612b4636444ef845482c314bc2a98116823b0de4212411b8aa62a945c2816f0fd61f7c1518542822f14fc38292d081af0e9c0f4409d80463bc405b809d219102de01182a50026035c2b38ef102f614341ea86230236095c05b813f0a02426c8b091c7022e3e1407180e901de3444003858b1fad045e8b081f71ff210241ce919c816f0a9400980d70ace3bc40bd850d07aa188c08d83a710de02dc0718d111dd208a42fe85db022e047205bc2a50026035c2b38ef102f60e9c05b95210cea045e1ee8a3a816f0a9400983d501ae159c778817b0a1a188c08d83a706f20f3443780b701b21f0c15c811c816f0a9400983d501ae159c778817b0a1a188c08d83a710de02dc0b081a3277645847c291c707ba34448ce811708122bd205bc62310de11ec07880b7040e04720d1c6230ae221dc43c87df03ca00240d18207a20207d20d1c2a50026154c0d1863083cb188c1528013253e068c68881f4834721bc17a8509020e12d4688954482c3164408ec2f50515046e1d58379062e0f3208bc1e5022e4c0c8e3411783e607dc87d81611f09035e778856710060a94009817b0346035c08b829707960e9c1bc811d038e15f417f8b9f060a046c0d6c0d90f85047614b83a706f202b414c842b0ee61bbc37a92e9077e001400e81ad1b95045e2b382a500263bc40bd81a3052e0f2c1d387970682071c2be811d05fd035e14b83cb074e0de40568117142e21a431e86750a4a26aa056c22701ae10e4056809483af03642fd41a39de20a94009856702f60de41d383cb034604fc7ce821d03ae0a6c28a81ad040e0724139825485370a041f283df0039075e1ee85671de205ec152801306f20e9c1e581a3027e08743ac851505020f542808623053638241ef851d11ce075c739429b827e3e7415280130ace3bc40bd83a70a7e1a64356829b2aca038c07480ef0c2611cc177429b925228a417a856d10ee21e48f991f711062c3c6b88ae4843b3e74401879726ca1afc283863b06824dfc16782cd00060b14113801d01b2136c2e441a38ace3bc40bd83cb054a004c1d383790a7e200c24c81170c7a167c0d1821d0b3206b418282070a920d5c0e48dff0872286210ec63d0e01068e31e83a706f2068c14d80e300ea03a415b821d1bfe007446d85488b3f0a9400985671de205ec1bc83a70796045c1ee859e8b77568c22a459f8c7a167c2588638822f200c3cb93650d7e18ec32480030a0e0d049bf82cf06c2045c113801d01b201d40e494a28a0f4d9431d800311e60d542fd80d701b2141a103c1a5042608442dd80e3040d10ae14b8379085518fe99792cc85172c6c1458b1685370de41d781a31ad6085c0e482b70c7e0a6c73981bf050118fe31e83af1b960d84376826f2951167e1d787730dda167a31ec6770de652a231cc1bf295118c68f994cb15cd176e4fa85db216d184e932827903ae2352303c2970ec6013416645db8e2e27d22e4c075039201aa2e2cd11096e0b422e0d3d110f1095612a801c8b4f101c8cb45a18a1e50aa2cfc8d51b8d0ae60fa859104da0ae212fc25f22c107d60fa8a4d1e5507d68b181f51ecd16467928a67158a458a12ac3bf0439068e03d81a2840f081c106825484bf097c7c2458d845209ea2a6d08d099246422a4c355060a23522a1c3730a6205722a0c6110c2e014226dd24509b609e2292d37f035a206228ac1bf0936145228ec355053606fc13b4515a1b61a5c0df450d86f21f12284c50902ba0dcc5608ab329022b0a284ca2f108a28aa26dc275245a48ac2f688d488e718c498843d384420e04a7b434ba03a467423391b284ab385413a421d844e495a0bec47302f904d609a90988027004c1a5841907a6095410e893084ab0e7c03c87cb0fe22344298852f00460f4c04e915f098605cc12a8aac87a7008c1bc80790a5e14c41e98317043a50c435f8ef115490f4e03c85310a5e008c26d886f0f0e0f4c1cf87cb0fe2234403c85310986095453782b51555136e0b98a6d056a2aa21e9cd8d08c24d921d2ce8102f50b6e1c18eee843b041c1cf854d0256173a009c4190696004c10e8531073e533c0698cd0843b05cc54c418d954e47c4547401380260d2a0b7c16d256e048c1e98c5e802710640b984db002614bc1cf8553299e15b4069887710f214341bc83a5052e0c5c73b894b1529004e0b9818d02de034c66e884d002506360b780d3031a14c4547418dab46154c2b68877073e2a3c66f8b6d18961d1c10e8373074a0c5c0c6416f8aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x4342cd8107071623cc0b9856701f6074c3cf92a90c92061c497899f0bb90346007810b069a2cea066c00f015e00d4616404b816e02bc01a888910f247dc02595a317d9030641980b7806a05cc5fa80af81820d942a984a90f36003c08580c106ca52bc41c88c90aa602dca1d86c525e2198c1ca80132a66031c057889102460eac4cc810d04b63bba05bc0c106ca154c1ca9533018e224409184a91d7e003c0858013019a02dc63084f507aa0eac37593b3269a1b82066c00f021602ec2a980c106ca0e54a578841106e0ecc2b3879f07aa508c2b880ff068103060b98101018203441b88c810a5e1d442a8800f0216004c2b6887710f247cc8fb87550d3205642908567001e1e7463d84f50e7a052c3758739064204e406684ea82c30e1c90f40c18182320c007810b017608d408381010aa256dc3cd40c182b2003c085801302c2320c05d80ad0716030447982350d624aa40868649030e43e40288c7b09ea26ac1fb93b282c3003c08585670f3e03ec64140ff81fe34320acc101001e042c0ed938e81f734341c584bf1ddd03ce27f8160816f003c6764013802610642a98acb016e004c52540b78026106401183d5016e196c42088370ae20c2c5e140b782e62eca009c553073e03ec29780f300260ddc0ac8227200615b4ad1948b299e042443b887904ca02da0acc01307a603ea009c0f323e2004c60a80fb01e6003c1b8818d0a5e47c40b982a318f103ce07d852f002603cc1bb81150222089a079c00f01e62a9a08ac00f185903ee08a80fb002647c426a8c1481f70454298839f0aa6004c07d800f1596306208ac115001e063208ac0f323e2004c08a8c1519ba008c05d8235020e0e7c2a98365134e54cc0638f0b038215c208ac17300460f5417e82ff25265142079c1730026003c0798c2d073e154c00783650dce54ca080c17301e7003c64240d18a5e15443d84079935613a2007c035001e30542a7807901a2274c61540d180f2003c06888d914b9034601180d1001e30542a78079069a2cec1b38159072a38f444884a92732307409184550902159437b8ab517fd01e6007807917e90346007841901a2004c07985530726508c61540f381e60344009800f08322cec4a98c1481e7034446c80230a8a004c0078a5d11da15a2068c00f00f2004c5fa400f81e6040413f802301a208ac007819a820303440118101001f1b8c2b281530e96126493a84f509ca10dc21c89d5001e04342f68b4f1ddd040608a807918f601e4297802301a2564443d87d90302568c618810115de148c03882b0830314bc47f411581a208ac0c040d18ace01e40bd80d10366008c1c585531dde041cadb8241022a0e2c47980c102a601e43a58c7b0aca126493a843708720f0c00e89d50972191c686879b142e26ac87c81bd09dd09060118079294e1f6443d857103b70f5417f40d186ca008c0d980bb07163bbc083839501a24e6478580c7038311eca6341b3838206cc13f8079190107064b381b383020d94011839527320f541a0419b833606020d8c5690b36137a0cdcebf19d5060603c8c8281e7432403cc079004605cc07980bd013a4b040c081b103360904ad18be8836302f4110837b0496027445181c2833703cc01192c1074906261f28aa483030ea40898677083d03ce011807902e600d4079878703b60a4c2b281810312297c52c82b5036e294a0c4c079004603cc3c381db0aca060401a85310312568c0db8be4831314c403c802301e60dfc3c38293206606042a288f10c9200d440b887b0f660624ad181b717d506060c080f283131a643c3870d0d8a1dec33b80c28303008c0ed85650a9601e4149878702e62b2c54c8aa3056a0602079c03502e603cc0cd824100f21bf43c58c1d21760e6c5f4914b264a1b9418f83450cea06cc87c873b0b7a06220cdc0f30dfa154c0b9819b0a5e15b40b980f30dfa1e2c01a807910ee21e48f987df09462a6451c8d7108aa040418f8a291a0e4f020cdcaa5038233aa079c03500460e940798c1509020f545ff40f3874a00d40b98241060a00d401181730ace297459d8415106a21e43ef91f70a7e56343ab928b047e066c0d88d0707aa129422680f314321402182c3a5006a30aa0c0c1b708a9044e110837b24724bb43264079860a044c20c802302e6004c0ed8565183a297429880788227060418281db0aca0f040b98a992a260c140c0878706fe40cc327864908ee0f0418281730f0e0dfc5258aa314722a3c1cf82b51fde034c22a87ef292a0f5c4068a290cc6044a1e0c3050302076c2a58aca860b004c1e0841902e609041cf8305299d0f060b983c107be0e9437e8a98874b0f7c1d2817307cb259c55143df874a0f4e08883710a5e089a1d2c4d507490f060b981c1078214bc03c8a4a878307041d2c17315490e8602c813c86af038c00342458ae22a3c2408244869b02f432a8389243d0bfe17f8c78868333742408ca8861712045db430581a6305217fc48118cd05de6168bf507422fa2068c553072a54ca065c17708da034406588310f5e131c344849685eb1d2c1d782af1cb60c2c234863b0ca20d340019200825f14fc09742ef8aaa4782156c36505590ae606c85c8855f02d41e94013854a004a151c39327d50a6e3a4875e85330d3c378429582aa26a2145c70303c1096e1a394ca84ab09547dd823d1f55) (q (ReplayFast.packedGroup 6 0x1bcc14a813b118d086e29c856304361b8c47589d510e60662096c12d08310fde0ba8a82825b32ec0e081d9188204b429c88eb092204fc64583f719620f9c84444199976091c0db44158ac60d3c1108225137646da1fbc3f9272a17b436142878e0e06da123c3691c7906de0db800f1d120dd20dbc1b708aa091c367958323e64f1441c867a848f05d455141b782ea2a8c1ca958323e61fc441c88d1282e2a9c0db814d154906de29c83ad0ac61d2c09583950f1a1e1412389650efa4e5c1b1834714721b140d087d103ae0a1c24a81b7145214a44de866887d3003c1ba43d78f1e02821dec3971d0d0e161b5814d11220f5c41d42c18a7a144a153c6b923f1046618d82971072046441d42a582220062043c38516e609842ac82c114720ef45a68369072a04acac182a50fd61fc400c87df23ee2344a208b850e8a14dc9be858f0a721ae408384c1092a20bc04384a9168d021e043826128822e141ca8559126a076414b831b170e0b4468882a70eda1dbc44193ed16521b4436a862b0b6611048f88988877b09843ca82c1054a00641bc8325077a0e3c1e643bd84c20b04152801928822e141928b73025628e41c2855926fa041c498813f20fd0e1627e8260858305d413042a589fa28e408882a50a720e145b9849905822e1c1d1855f077a4df45c283cf879e18221dec1230252231c3758b46858312642b085390f121b8c10d93cd156e06642f6835109ae523c1604385947204442ac8385170e0764adb8b46870b04ac51c932d070a1fb20b3c129077a059cadc43e58b2a40ba1efd0832086051c7b7435994724af454142cb86b2013416543d78a06506a155c29102220aaa19cc1a506710d7e12a906b212a36a4839417787020d846ff8947016a05da177c37503660a8e00c9305033505de1a28f12822b076c7f781e4821b0eb40df944a8033008c00c81148047043452e801917ea0e5415180230afe05dc60e855902561f2c3f687d910d613f427d8c2917fe1e9c616814f05de2fa409f832d0d9e41f420384d085df0a8c46586c505de30520bbc2a3004615fc10f4023854600645fa810d14ba14e40118c1d043e1264248848f01da302460a855d02ee30b44238be9256e1fac3ef8ad305762cec08392ed098228642e38b031292177a0bbc2a30046307410f8c15091e302421880e7092200640868a5d0ed60d7c59d8139185605dc8f88b9482ef043452e89cd0b5205dc614435f821a2974604853505461584569852b0fb9008e1518539021a297400c8bf5072a1f2c8f9883900464ef4616402380322fd41ca82a30f961fbc3da85630b0a12442478bff1812305429680230cc60d7c5ca401982f20a8a007c00f00310f4e00795168783003ca7e43a5801e4d121c5c00f1afd0e1e007924086eb003c67a4373801e12221a0c00f18690c2e0078b70860b003c64a4303801e339217fc00f18c90bf60078c7e856b003c59c42b1801e301a151c00f18410a4e0078c2484ff003c6134265801e2dfa130c00f16f5096e0078b7c848b003c55e4241801e2c5211ac00f14b508ae0078a26844f003c57e4207801e2c4a0f4c00f090d07960078cd683b7003c5e941c1801e33020d9c00f153906c60078c588337003c6794189801e328a0c1c00f19ed06060078cfa82c3003c5c0415f801e327a0acc00f1949052e0078ca08287003c5fe41398746157c1be88cd0fd625340b686c5028504560078c2102ea003c5fa8c2114ba0da471e94af183a20e441d856109e21264680837d185a1e14615410d801e05d4610410b8abe0e540949351256e0cdc96f4101844253b490f40798dee01e207fc6f31d2d03ee29e878f0b0903463a6874f00a103361b584a881831e2406080cb875e46da060c6db28c102fe2df93288177186c31140b78686490a057cbcd047208f47d240898aae0e5c3a38537008622ac8f988c926e24d644a694510daa131c418808908da081a029cf0526e1012e3588fdb28e100d629b809f288a190c21888c310aa112a011c5591fde10c41f3847d01a611d2009c2fd1765003e01a80b70aa202bc02585310046003c009826101764fbc4b78c1d167614fc1ea8c1517fe014c2408c2909ea07a205dc0b70aa2012c2988023001e004c12b8c2b069a2cec1b98c1503ca150c0af810f021202ec7d640b7801e0452057c04b001e23645fa405386ea0e8c2a88747106a400c3df8d91299e014c43b866b0cca1b1c092846d0c82164c41688308097012c52e800f816e008c025800f245202bc05f852f14da21248f983d510ee2a4c45a8a7c817f48a42dd40af801e02dc05795130096115469a8aa2816f003c2a88acb016d02ee46491f30e8e0e8c9ac937128a225340c180ca816f004c05b80bb001e154402580c1063e4fc443b80bf0ad9030605d804b031102de05d800f009602dc18180bf8a5e2a9205dc023015e0dfc4798013001e154402580bb10ee091205dc3a30e920eac8f988c929961db4385835506b608a436281d51b96030c87c40b7809629d2057c04b2191003e26a800f154e012e05b80af006a012c060852f1855012e02580af006a2cea025c0cd016e003c08580bb002602b40578547006a15a431b81b1017e05842cd810d281218ec0e4804b04f214bc33192c717d902de0668013006a02bc05b80d106ce4d445f48551001e042c05680bb046a) (ReplayFast.packedGroup 6 0x22a086c33d252903ce20d80f281fb551c20b84191ee503ce93183fc817705e400640a984ea115c13c400d82e602a400683e903664fbc0c1400d8176081c07e80bb021a0c7c00695b301e6451c8c281f703e63dc487e90d481e703f400680bb021a56cc3758d1101e5043607e800f05dd02a61f4800d01fa1bdc0b981b30a6e0064054830281e7229407781ac81770c7408680bb01e5043618e81c701fa0e9c1e68901068e19a407181ae81e70c740e3800f001a03f407987970e36341c10940bb838e00341d394db11ae1bd405d9495173e1dcc0718277042e08442df88d48177071ca6d83470cd204344bf80e30c2e02ea079c00d074e0dec1108d19245e037c2f5923913ba044c99d400d82f2003c0068374815f14f4007400d815e003418f80fd0545003607e801902f2003c00680fd015e03cc36c83ab06ea0f4c29b93e127921f74147833b23e60c3c3e5812306064dc4a54818281e705e4007930906f6037c90f863b02221f1c1ba40af82f2022e0b981b2801b0eac0068179079a0d1418681c70116081a04ac0af1f69022e1d5800d120203f41e68345061e0dfc0bc81731a0e048c045884700324f041328a39061614dc054408b8cc6022c9e08186811739ec0b0400d823e00c41e4800c809b01e455f8643163100c61d5941c801b05e4007811f02e603f4026800d012a03cc32e8181038e04bc04583a52282460c0f981f721a200c47b7408b825e19740ea808b09660e94868918703220aa413287c7147106060bc800f01fa0eac0b9811f04ea038c0c081af9a0e08420c0c65d025e3db425983a5223104be1208245045622ac113411f84de13b2079c04d001a0efc04a80fd01e6341c334803302f203c42468207114a188c3c5918881e70134006809502f2003c0739233025d02560bc800f0cc60eac0b980fd0442169407a8983243e092c4ee87230c7651741d880c725ae06cc21a8180809b0eac0b980fd009a0d5414f829d0242007423480ad04ea241c334811f012a03d44f6409582f2003c0d781d50cba08d4074808103a6025421d80f2846b19741d283de83a703a40e940f384ca28e498280f304b5074e225822b022202bc17d411f82f2003c206936b05d2093408f80e90102025428c81d283ab0a4c15a823511560ac20e9c179001e4dac08f80ef156a06b61e98356823f22941ef8241048a190c113404d856e05e40078663075605cc07e830d061e071c139826f024619841b089830e960134492818707b61a64206811f01d22294115811108e9061e73d827e823f1a64174823b04ca28e49d082b481fb0eac1bc8297062e05cc74c8179001e06b408380fd11fa15f40e9811f04de061c34c82c9011611d445280e9000a4afc4c186c125dd047e07e88fd03aa047c99c40fd81fa0c2423980fd035a05e40078e99062e0de43b9826f030e1c543cb418783a60a5c16694ab0c0d03f60d68179001e3a6418b829706f20eac78e80fd05021dcc165831325720b3413a86350f2e172c0c342cb8ee6003c375879685030a5c18b81ad023e17ac37c92e9262d06b618b837911f60eac14081ad0bd617cc13c80e30bca113a0d6c379052e0a0418b82cf0d16482416583ab1b96235423681ad2831113e14b86f90be63c7410b863e85030de418b9253059623f499c81d303aa52c4450826f023f0a5c18b92e906f20eac2278297062e4ba41d58281262e047c4d544758482395c1154473852e0c5c974837907560a046f581d508da3e74279446d852e0eac227c2cb24a60b3c90494b10d5a372a225c0e9015e56aa220c3ab0dc10c061f1803d23f1052e0a581590d9a0d020d3c3810602093a01dc3810076069c180c301049510e618c88be886b341413f442ba13e3e240a3905085bf0b7c58344259c5a217a20fc63308c510662028f7e882f102c2d3423186d608c21fbc12b1fee1f2a1f6cad1160e19bc58d4013802632120c9c3ad0326194c4af43d787020fb21e7c2d3052e0cc21c3d11d225e1324835435f875a105a0b8d32f267d034e63c8c85073e157406981710cde3b52143c5c70e3907061ad844e825b088c0558095087627fa07dca7515460a1c54c4079838201040bc8c6e8097510427c853d09320f3a020c1c10082012c1b484f11c7a32ea025ca8302ea0702020c1c10082332c6588079092203ec65d85610096331c09683f68097070403c85830082332c65881c100f2124407d8cbb093214e40258175199204e454140fb9916156c0e0812b2b060f9c3f689cb10d6332448884cd0a7a331c24a878f009501e665880411996070403c8175150604b466380fb199204e44e5932d197504b63d393bd0d3e32ea03cc1c10a720e5c28b8561197604acac187eb0fda1fc4404881d104e2344a0b8cc7139633243c7947307ae266c358947128820d145b184dd098218ec00c895b020e485c19f8bbd1882248c57f4041838201e4248804080f3070409685390ac616141c38175029a2a0c1be883a808307040968c8b1962126429c85630e96106400880090082275450580790d8a1bcc3768c410722107c9fc80690aba04a42e78df11e82041c076852924da01c48fc86a725320d7a20fc39100120704091855d0b9e258c08380192abe47e220cc1c1025a14e42b1874b08324fe40cc86f702764cc414a859707c5106629c85630e9643c41fe8a170b3a))) (q (ReplayFast.packedGroup 6 0x2074a38942f022218ec19f8b58824f157c1b5814d095238f461b830502ea29ec37d811917f5044e64d8189022638f2092c11f004e32b208fc00f02ea29ec1b481159c7a325a032cc9d00ca29ec08a824718d104560bc815880cb05d40ac4027822a326c18289b500ca0dac1cb83b910722324a28855f23e635e4448883b23ee1f7c7a893ed1106163c2d9869b004e079c0938125010a1b2431487ac822b155c365811503120dac1de41158d96155c1de811382ea480a085c50f2b4d0346095812915bd031609f932f00b20c8404040a59fca41ec840838b20f9008e0ec8c370f120e4c0459203014a0a0c1428ca915ea2d6c3a281ff051e0a4401183270d7234c2052c789011602949018a7b03b20e4c2b183bb10761f7c57c821b01de04fc03c850b206d029629d848f11d5022e53d8d57011650bc24780a503b230dc1cc9441018a2cc443e8bf8818b14f40ec8c370d621d941a191b7279a1b1464b80870506134a052c0a518cd022e0528c6714f651046ab80a503b230dc1c880e7176e0ebc28d826b0182032c1a38c330b7a1abc36282750e8206e419582e703c620a43f8808b0f962fea032c17514f1014e029810b00ca0f64068406585ee19c408f8053085e04549eb84e109c6019408581df03fa49440069331249e493409d801702ea05e4089832d018a03c4138826d10c237fa062c45f018a04dc6b4411382f2005c0fe8327025e03c422f80c5026e1f3c0898539135904de04784bb23f104be42c827101be09b41b0838d049e10cc2e186570a7218bc4d64115a6623c3a089c43d0c661632029c11f0ce204540294103ab760f8a029d34d05ee019408993d70372048c08186c5025e014c61c412f85ce20a43f8839b26e205b42ae8c928217047c08993d70ce20bdc03281b9268617d42f980fd0207048c09d810309ca152c2b0815906820f0495b87ed104e0b9c171814b0522050c192810b05fd047e9eb82f70406047c449812d8ac2003208fc49927ad044e9eb82f700ca159408f80ff1b86044a08fc56500ca124c081813a82030f640804115a69a03f2089c11305ee01949eb83af022a1d2c998924d0276005c0aa8103023e09b46ff953b057a47e40bd411f8e960ebc72d8155002e159408f817b05b654ec078822902ca0a5208fc5650e9603c40ba845f018904562b282f707520c8c44d80ff23b5044e9eb81130aca0bdc1d4889b0e9601941e583c728be1df413786752a360f0c1b093310e55044e9eb82f7065a15943a58065249e04ec0aa810309260ebc1358e0502f64dbc137816301e104063b984b1037d02763a582af075e027417a8e5b08d2491c33a866d02022a9404e82f5075e0abc3a58e5b08d2491c33a866d04420e040968113006200340bc8101151e29d411884548203040417a8cdd020200340bc8381093e31e2080c00d02f20abc3a583af1cb611a4110827505ea02741c0812d022600c483081c9248e040404b86770aba04542c787dd23e639bc31d824d0352030430e8dfb06624adc4968ae2822b0bd404e8cc905ea00340bc8c830aba0ebc11082af0e96396c234809d070204b40898031248e040404b83c50fba47cc95b8c5e822716940bb40bb855a482c90a408b86d20e44088829105c6209441387df103a20f40ad8667055610841da400d801a06c4094839b022602ec0f283e90aba15ac04540bb8032044c08a837907d200340d880bb064a0e6c0b981b306ee04dc3f58ecd0f96060c37e8302822b003409481b081770454181819b06f200340d88d35030615941d4812f023e1b143be817303660f2c09b80ba825f0fa41bb808a81771fac05d411f87d205cc0d98537001a06c469a818307360de445888970d32041c08f87df23ee163c3ab8097025e04dc0a982d31a220ea41bc92ed1cce06a41e58a3a82a718ec04b800d03620e6c1f48745051e094c3d5823304c104de1f4853723ee1d5c3ef858f001a06c41cd874512960a3c3d5823315ba0982097c3e90a6e47dc3ab863b0fbe163c04b800d03620e6c1bc874506463a6c4a58261051e472a08fc379001a06c43eb8825115e053c17282e70e220a3c0f782cf0646081a08ac19b07d200340d884c30d9e04fc1cd87cb0ab24f14a96886d24b21fac3f683370a0a47dc3ec886b0f661d5c0a784d115721c42089c2fd022a044c41c411587d200346f781b0822700340d891f3017706b495b400d822a006400682fd06ca06bc05d400d8226060c2af800d03b60e7c08a817303660fa400c827d0175044e1f4811502e606cc29b800d03b60064089819b0dfa3fd41814115822a05ec08a82fd025e066c1f4836b023e38f4181411f822a003c0b0811f030604dc0ed91f103c904be0078180823f0e0c0a98297075a3fcc42386f7142e13b43d0830f0bde047c31a806503ba2aec19c82cc822b003c09740bb87d200640c38173017606cc9f087dd23e604520c3c3e900320dc400782fd030e0bf41ca816103061e742e99147088e076a0b0c1d307d20644007879d02c106460c882fd03a70c7c0cd8113801e044a0c8c3e906d606440d7c123112206b62ae81e483230fa4007818786d60ecc71e86210605060608983750e0e1e840b0c2fd06d638f4a57817b060620e4423818323e612bc08a4113825e044c00c412f82e606cc05d8317052e0de41ba894b0fd60452089c375260a) (q (ReplayFast.packedGroup 6 0x6d412582210cfe03ec03c80190a6a0444ac487e10fb2052400b814301c2450c16f812b050a2f2a020c00f071204bc020851f093a283c03b4041815e0e243a484c103821d6c128403d923641fa00bc12b05e1005600a84b50209005600a815b0296003c0578389045a1d243a88d57002e03c404b80ab017a02d4097803d0af2010438e936509561aa425f81c1049a4e4403e859d011e02fc048827504f20d44a47409182b6003c0ba867f22fa004c1ca80190e4e2c92047c62703c644f404582171e1e01a4922948f24ee45f449d849304ae0a244098811112a22648bd86450b0e16b4339917108d6402203ec43d0a8214a40458f0f042d010600a815b002e003c01e857901e20e2405a80bd025e0f6404b80af1aae05d43a4863b0c96023c00185290932127424d80f500a20fd4020808a807b00540ad801701e20e2400780b5017a04bc1ec8097015e355c0ba923f0eca087c32582490d52030c01e8041011649140de8f6d04f20fb48be40418bd2178c13c917d002601e417895830fd61f7c1e28b24807b150410c4017802e4d9431d8003001e005442686bf10de031c0a5857900821d9c8fc813f007901063a484ad097a024414d4017802e037c1c481c300820054063814b049e092c32a86512062088411180db008a018c045907f07e20382020c0b500f9005e1c48017016a034a00bc0df002a052c00b83d5004628040204017802a003c1c4812f07b2005c35489c70c22022c10b93432489005e1c4800f018e02bc00a814b0ed21d942bc8017098247e424e92b9007b038483f4015829602bc0078389002a028c3b2813d01e215e40638153066600f4069c19f00fb49c403e403d802a04143fe80af07121da43b2800f027a15e40a580f1018e054c00b84c1093a47e495c80a30f0a05d4234867f007a034c1788e3d1d7e2b22069c14b01c2425201ecbb30286034a00bc63b0006003c0ba803d024212b400b829a82a702bc1c487690c76000c3fe874902a60afc1258b030979054e00780a312120cc48fc80af07121da431d8003001e1d943c280a30e9248141eb82b3071e054c007817501f6038472288c082a7004c96b8c84827b005408280af07121da431d80030ca2192c3b2800f01461ff40a587490156023c3d480df0af20a6c25e849d093603d402883f5011617a42a085ab06660cc417687b6820b02bc1c487650b02003a00ac4b50b8e1a6400a80bd016a12fc1f184ab0d7e1aa40ad814b06660cb40a9808b020a07f40ac80f500ce0fcc09e4159a63e0a741798158820b0e2410a948700d204140d5415b82f2003a0acc153011608540338243296210b20a9c389041615043258eb8827b025c007814b02ea05e406f8333065a4c7c07a81cd0b56527c0c7801901f60dbc088899c802b003c0a5838901e205e40a9824b04a200540ce84bf0c961d6c105832d0186087c04585ed00c6536406d8017027a1dc20a9c00f02f203c4057814b0442088c112807d01b6018c04581530eb6093c105801482a70e2491f847720621afc35485410665052ea17800e823f047c81e40e1801e05d407d8143025204ac62a80e1029633b48f98926829704ac9ac8cec828704ac63d413b80f203ec29a82bb02ba31ec19a952c826f0834311412fa0620a1c1f1412785d60b42092c3e70045047e81d8fe107164102089cd2102263e9c11c8fc8822708dc11e90dc81fb49b40fa40a180e2008a045c42f01fa008a032c433206101068b6916f080e3daa011c02318ce009e0bc800c8047009c011804102be044c2b1878510de019423d848f176e006403c8c8f06ca06840b3845d0116325a032c15f004e044c3c283950046087c0ba8a7b06d20ed441c91f30f96325a013c023008232a45db8971191d008e020815f0142008c6538bb719520e4c141828506d62d6c57a817500ca29ea011c023004e057c2c48caa81430104013815f176e32ac141878516b605d4070847714f630dc03c81290a6a00dc4378bfe80470104013815f08f6123c5db8cab00f2323c14182850ac62d6c57a80230f0a14f41c480e1247e30dc328864b08ba0f0c0c58c97194e21bc72a80188047057c0ba8a7b06d201045db83931952008c6538065814201940ce8ae1186d008e0af8027195605d40208bb702be15fc011408b8dee30da020c15f02ea29ec089808b06ce323c2ae811f0f0a010208fc113075e057c0458367023e2ffc2b9804199523a2402094ae823f044c1d7815f0ac61df4362811112c63c1c61b8847192d04563ef883b1181044e0138caa814332a416e8bfe8117009c655815f02ea0ebc0af856314f60da4045878512ca15cc3bf877d16ae2cc42f58675072a15743b084a911ea30dc0fc8b548117022c41d88c114f5022e53d836902be022c5ae809d180232442ae84a91d7e30dc44882c31935022e3ef8b5b013a4f845ff40658632099a020c0411075009e0af845902be009c653804b192e15849de883909e254aa025c7a7036d009e0258ca9004e057a025c36b022a057c0ba813914f5010664b837d1951009e1d994410032319c27e878f28e6022c025806514f602841b18345285e1ac4a208397192e021cacf80270342208429a8af5050630dc0208bb7091e137449140278226047c092802706d638f464c4113824e044c00781750f1e510453d8369118238f441d8bfb1012) (ReplayFast.packedGroup 6 0x499a097c47900021264096823f02b214a40d583e30166002409741ff824a4642060c23b018207fa097c23f025e056400589ae82af08740ab921c805f04b499381d3005d06f613e886704b500360de800c82fb05f4006417f82fe0032140c721001906260c4800c8197032c006427f9fd20032084c109001906460c8800c826f04dc006427dab52003213dc619001909de69f800c825f04bc006417382e600320aec15d0019059e0b3800c828b0514006406980d20032139c2a7001909c622d800c8217042c006410382060032137c301001909b657c800c84d7216400640c18182003209cc1390019099e9e9800c84cb0df4006426191d6003212dc8c70019087e10f800c83b30764006419983320032129cd57001909468fc800c849b13c4006424989fa0032122c4fb0019090e27c800c848313dc006423f8a72003211dc563001908d6248800c8467123c00642318f120032115c585001908a62c1800c844f15ec00642258af20032110c5770019087629d800c8437157c2ae8cd482bf057c30242198aea003210bc00d0bde14ec9fb841f00a10836000811a81bb17b406e4207801a158410f871b00e107fe1d781cc83fb354400641fb84ea248413d41f9864e0c8c3cc417582ea00320fbc581001907d6006858103df0034045847b02e5079e3988733007905060a0885103d1079607a915883bf3d8407f914883bb002445c41db9f2246e407f91a2826303a409841d5a2f203d48b641d38b7a18920acc1591a51010e9f88042839b16f426541c1847a3cca0dec53b27c506de2f187d280e700940f88072836b2e148c68018836715fc006405580aa0fba0d8c23f1e69032e9e980cb1c41003e35f800e835f02cc0d6c4bd03571654008c18300220ff20d2c3cf066505fe24c8561060216540c1801107fa139c27286f72499056676480f31dc904268fb944502b1026e0bf823f1472026c08487a283433e0c8d680f301fe47049b9919a8337066c7c0419fa112423407f8f40833703fc8cc41918f1e51c20c6d39521ca0b647f6418ba37e46640828f80831315849dd88931a7d061e32e804d23a9060e2cb83dd087906065a6821d00f105f620784b702060ffa0bdc36906ce28e20bccfd3237e110c8d441779eee133c7c041738116160c7c28173020a471a0b9d1950afe46720b4c343273d04762ec84650239059e2b084f9225905962a691b082c74b8c68a4161a022403407a9016828b47e40a284c482bf00544f5415b82b642fa08ec11d00dd05762b09274823b4b8408e415ba51e00320acc37d147101060208bd682a72d345c38b730f4e2e0a0a8d07f22da13248bf402b852e0e049768221055e4d841d5802b0495052e25a808a829316f4961413d9546320400c8ce902223c1a09dcce901c22c3209bc033020504be29c860a82430e04128411f88d21b4a039c40300e50476201837280df100c1f5402380de008a082c409004503fe203802281eb101401140f38816008a070c5ff0045023e047919681ab15740be40d381de0d5a007c2c1001d03362b280fe8187510400740bf8746174a05ac537091502962de80b2806f027c54c8c55006e31ea04fc0bf001901c69a5849913e100de00685630f1204a41cd82d7014a01c4a3680cb027e1b1401b8019288202740438af901da123c03c865d159e027c0268fa0806f04a401b4071814a0da400685630f1203340388ad1016a2be400a80c316324f8400c4071801a158c3c4812901a62f0c57c855d09224adc01187ed00e2376a069c00d0ac61e2405a828502ce2be40618018819b04a41cd87dd0fbe47cc41d92b702d2157416f83b71785030e0068789082a0e04247849101da49b412540a5801a158c3c480a509fa2be423d848f01da086c03c80cd0032510419386b913ca030a066c535001a158c094839b0e86567c3628bcb08ba3342052c00d0f1204a416b946d28c20ebc06580c1027e1b142de80a5003200de01b850312c5029619381a50d6e04741098e150e82418407982730afe0292061c0b517b203342ae8bc2816b003405a8283010e02fe27c821a816b0da40b394270342006441c883b23e61f7c95b8fef0a060574083800d054e3342055c6dd136102563c7800e812308b46838094811f424c26491c480fb1384271843280d317d4034840080f701ec03a801c80971cb40ca4015801e0054057838910ba003c00a85770956003c00a8491091e02bc1c487490382177a020cbcb17b6012c5d94015802a01b40a5800f02ea05e4020858108ee13c443780fb054a01f203bc429026d01060078015029605d402086550ffa569403b8201109a4a74071817901aa12fc07d82a5023d01de00a80e3001e01dc2bc804103f603a432a85a1006602dc3fe85c72b4a4a74047809100b249346ab834d02ea213400c80a3022240fa051c18d149502461e884e8811f0d544eb830f293a0a62020c00f002a0e24047804100ee003c2bc801501d24bb405783890e92282c24c81c10066094412580810eb64fd420991f927f2066416283072499010600a8041020e003c0bc814b02ea01b40a890df0275010600780770af2005407180e90066010203bc00f002a0e2423b8077011f01ec03f812e80fb03ec03c80190a6a344a03bc00f015e16142b08389247e194423b8d57002a03a40bc806d029605d4019886f0666)))) (q (q (ReplayFast.packedGroup 6 0x29cc2af83a30b1e1f748f9814302d9010e0178011000a03c411f803f04c20e540ba8039009a22e405e817b004e1ea40c8959b00be011c399821b0952021c54c8ced19d6010c62a40618022077c8a7405f99a231ec5b98bcb12b633b2026c011000a03c411f803f04c200bc013808b025e0e7405e82f1010e2f2c6688ef518f500fe0178011000a03c4013803f01164d3409783f921ca0b641ce9395017a0f742ce804d19a231ec5b989531795013600280271ffe01045eb823b06be04d45d2403f805e0044acd803f008f46cc7c280ff233900fe017959b002200140788039117216f41128149000200fc1df8047022e539413c4047805e011c0a48011000a08940788039117202f42de8175004e4c9c0d0859d06be0bc4009817b1c79011e008800501e200e445c8225000200fc1df802f2b3604fc03585e9264d00fe0aa849d08bd00be008800501e204b424c803f040e00ba01fc00103de056422f812e80471794064402185e2473a002c0050022008404585bd03321ad410f4005802200840458023014a16f41f1932f007e00147c2403f83ce007a011c0110042022c00280df00463dcc0088f771f0611940638cd11a7a04ac7fb40238bc608742de8011264e032c1308463086e19e2010c06307f600147b0801120423e0c03180df1e6e008421f8023001a3e049a6926701b608f47ab8f7f04ae242c5588288804704b400880df000a00846958d2904c5008603c817702f2087a002c0210046028401f80f3008e071406f806320420014008934d025e499c8ac91c11fa644a4773846f00fa46fa023c021038a23a412d403f8142008c06f802100c6001481080111d96453c7e691ad269a448423791ab0b8600fc4f180b308a205740e2403f802246ac76580df00c600140e2821f00fa05e2010c011011616f401f80ff004244842f4804d0c3d008606f8011007e03fc049865f03c2022c8a780611f9a008402485bd0372178420891b1008e017c060904903324cbc09f88b905ae10fc9bd80a70ffd03060cc9316808f067c4f18047097e16dc8d740938022022c01f80ff229e018406f8fcd009249b4456821d224203048d58463012611bc21b80d926ea46b2060c011007e03fc9368ec91d9611440ae80c1086612f424e81aa8183004411291b281270044456912124da08747e6914f0b7a46ac231800d08de10dc06d91ad01823fea030cec903e207ac0f0912100c21f22026c20522dd00fe0089191009a066c06f8fc72292022c2de80a1007e436411b80930196466c96e911d0bd2187c102916c819700442f1862d246a014411d823104a60a042d1409382924c9c8cd85e925ba447201fc0a100224644026819b011622b488e803f0126188a01fc03f22920044045827b246a466c96e822d27be024e105916c809b037c7e3914900224644045863b088608f403c80a1043a118c21b804d115a44746c3919b0292178c13d8678809b004431d914923223f1c22180790b42022c2de8e6b043a08ac35a81fd047a093c86c80870b6a05240d0403d80b64f2a00bc17b0771004611380e70442005c0768233046a00442e384ab07c6002c0049299000a12eca47868d0e960d4c1ae81fb0cfd00460d98233046a49b401e801701da0044018809f245609ba018c24f04aa021a008c0ef036608cc11a801708f6535c008825108f205ca008c2350002089c0738221045206cc00b8233016612b49158e21075e032c008852907c20d6c13a8031039206246dd4011802e08d411980b31c42095c114922b01960ebc2ca94d7007a09fc07380ef036603b4936824f002205fc0c18093031636ec13a8669009a0be405090cd1f8245e42c58f5e81fb345412e81ed1002205448f403d802e26dc1198017002a170c99d4017802e08cc11a926d045203bc073803d01fa4d3413c821508462b4201ec235036603bc0f74017804e08d400b85e70bca17a40d98229044203bc073826704f200f43078fff00e2010201ec2791ffe2f0c56880a11e763e0c2388f72802f08d49938017047608c49cb82670e3e08c40ba809f004e04fc01b812b2135005e11a87d301de16f40ff8235264e08cc0d9822101ce005c01e812527f24d349368210824b08cc11a93fb04fa12640b3403d846a08cc0d980e7002e16f4396826e802f16f4acd803d06421cb41938205041604fc00c80a5002e3ffc8cd8bc3024a2f2a00bc017083900f605983e3265e00f20ffc28303fd045e08b82b8850716f411a8233036603bc0738279040a071c13ec0b307c64cc401e41ff846a1f4a0eed3270bd2178c13c826703b907d603694d501e610aa0f9c02704f21de40eec4230081065e10f83fa82fb24e40be4179832e05e42dc86b50332065c0bc81dd032e07cc8188f8f02f24cbc0f341f3832e342c0bc402d870200b40408eb50039065e11481f7032e04ba0d5d2b913c5065e0af929482f327240fa409b9f8e03d47e9401f845207dc0ba8179011649b445c80a503ba007c01c824f00f205dc01180a103563f340f090492356065c04d87f48357066c07f84431f8d05e611481f701d206ac6858033206201e40bc80f51f8e110c8cc41ab81c603a411481f71f9a342c0d541dd82be4c9a0d5d011229e46a4936803303c20f8ca8281f30b8e1fd48d786810842345412b8b01224242f48b740e581ca07fa097c12f03ba) (q (ReplayFast.packedGroup 6 0xc600280110066038c01180e9001a39ac2e18517005a08240038057044a08ec2a58175004e4a9c010804b02e20cc401e80b900620d3c331824b008e176c026804315d9011e0028023254e00843508d4b0042474402385d1238d01361a58cd48097078c0028033005a015c00880e9001a39ac112823b01c600c492d85cd008f0084008800500464a9c0b0916106963f5c82d9130805f4f1c2f5802e808705ec978400d801a00c60028033005e016c0408203005b001401192a700420044016402f800a038c0138023254e004413c802f01ca00c47ff8bae807f0dac1b48a9a80630014071827902ea008c953801101ca3ffc1238a44803b008c018400d85020084008800500464a9c01980e302c203a40ba8027043a198c01f80810132017c2d0800d291e0074026804304c248ac916867f0cf2085c2f581692a46487c09f804702f63e74683804a8087004400280e90b42018412782550085018e04d8fcc8087008c002817502f6436c331802700da0f74031820300d60a740388e3d008501c63bb831502461bfc0a7406b827e3e741964063800a03a40718021004600441098217245a03dc150868f173e12fcaa840618046004400280e90b4200849538060809b004400280e900be168401192a700420134030c02d0b96082202fc005007e02640198081000203a4071801108a210cc24e807b0162047c91982530cfd0136013800501d2093c12a8b4c80970954021cb6b169626145bc403f800a016c331828101c608740118011007e098433f80431fd60eac0544043800a016c02c80210022008c95380e302c211040218047800a008c95380210022023c0b2812b07164222021c023008604a462a4043804639ec676403f800a016c02c807501c6009c011802121b600fc33f8799088200541988d1120fe445c068403f8046436c002805b00b201d401392a7004200443bb802d007b0ccc3298330805b07548b74021800a00842f18d0b002208740a4826124b648b40984021800a038c002802d03a6008c0108fe7032a04cc0a88005006600f4017c2791ffe008c5e5402d800a342c01180211fce08740998033007a0044130802d005e09e402182f1004e00fc8e74043800a00cc01e8023005a00bc13c8133002203945e1403f812a1c6c399831102a22f3c5d08bd112aa2ec2017c0e3000900b600280e3005d00860028d0b005a146410e8011266e0014685802d0a2e4d9c025803f008608ec10e8023026600cc01e801108c2011c01380e3009a221c01080e51ffe2e3c75f8bae809b00140198d0b005a145c9b3804b08c2011c071803f008608ec01e8423004e008c02040478e4a4ff43ad862307ca284c1974043800a00cc01e80e304f100fe2f180051a1600b411d8519043a004492d9336805b16f40028d0b002203a4016849b0b4200fc51881bf246900fe002803301c600f413c8fff000a342c140803f0e66065201fc0051a160a0401685bd0d6a008c24e83a1026605445e5402f800a00cc01e8ffe805b0014685800102de0014685936705021c9403b80051a160a049b3872501d209541278623000a342c9b3802d0b3a0a0439281490002055c2de802300f600bc1af81cd027e5532017c1751472009c0118152805b001468593fd0501008e002812d005a342c5058499013200040ae803f00e2144421b8022805b011c0178005006604b450580810426126402181370502000404c843300be055c1ee81bd1356493c091821d0a5210dc128869901c6009c0ba8061005a08bc35682c70f32014406681a3071e1ddc0268063070a2a92031c75d170a33744a98bd880c30014023802f006604b450580810426126402181370502000404c843300be063c0ab81bd1356094434c80e901c6009c0ba848527ce07f405b80dd021a4b9405180190222395c64180bb18bd017e00a93651a0d011e0968005008e282c9d44047825a0014021813705020004074803301c6009c10e81751416126412883dd0102026429481570e5206f421984371356493c127832d26ca0af402381fd021a068c1c7825514722ca45b68b4d16a24eba023c3c303f1010e017812d02ea0014019849914160204000803f24da084c0468277000a00cc09684991416000401f83e3013206b201fc12d141600cc0ab81bd13564932017c499000a00cc02d8081005e071c01f924d03964a5413b403f800a00cc02d8081005e071c0e5812d026e0874056801d000212844d68437252a07f413b80c9028900be002803300b6020409684990926120c0e79294800b00bc031959b00220014078803900be0f74021823f007e098402385e3036e48b433f88d50cd201f2023c0430022001401780632b36018402380f10072017c1ee87a9007e064405e809702ea039403582790bd2187c0e3807d827e04ac0cf406b83ae560c3f587df0b1e09645e34063808e010c008800501e21ea401f8191047e0984017803900be02f40ba808b269a43941ce80871ffe2f6c525808917b1017e09788b90115011e0088005005e009c63c804701164d34872839d009b3ffc5d9404780860044002823f007e098401780270b7a566c023860f01ca48b433f88d5028619a409f819e808f16f40088005004e03c446981b70c3e03942f48f4d15d5010e008800501e21ea401f8191047e0984017809702ea009c0218c7d1906) (ReplayFast.packedGroup 6 0x77200fc059003d007604585bd000a042c7c291b3233a012408e91cf0066473400e9181011608fc10590f71e42070a00ed1611f0a00740024033806602bc10e933a806708ac11d9234804b471c80e802500630e2c8ce40258826000a00fc011032d000e008821f0006004c0028249004e038c01981d303b9004e0118200801b087c004c005004e00ca001c0050366000c00485f9000e087c1fc4009800617e40028009001a17e400385f10bea3d747cb84b51f2a16bc384803d0025000e0028009004a3df47c480310bd2178c2f385e51eba3e4c7ba801f08ca1324170800303c6011a018c0251f1200c40024025800a009425b94d4806309244314025806203fc0048005096e09240a38025208d00c6002800d896e07d2004c00900224242004c009048a426a004c0310012427c07980f51e8a422c006909a801300c47008e031a1600247a280ff211500c61ea80310096422c07f8f450072083c843404b80620f5423d821f2b3500c61ea843f213e03cc07a8f452116426c25a86010062092493d804b214a429c0f190a30b5e1c242eb86870c0622344478a07028233f2025c23b0c0249ec3bc40338492000425b84b5094a000c0d9821902ea07dc00380e3006601d4074809900ca03ec025804d236a41448cf901f22c63f64233810f0886021411e842503d1013607481f701c6000c026904b202a455c7e8811101fa00648938203024d013607481f70006078c07a900f229a3f2c2fb80fd01a60bac88f404ba372468c07a91d4808f227c9ad80548017002c14580ff008e08e40d840478382056a021c1f7000900fea5783951c8900e62148038807b078c001403980060012018c05d26a500be008823b046209b2014c1d30292099a012c5e7264d008e008821e803b097c00e90fa803f469c8de80ff1f2d006e11f82450455004e2e8860325c6006a003c01f000e004c07f8f88803f46d48ca81051ef9004e07a800680070924122862303ee0924013802500460ccc19883dd094a00bc00f8219049a091411f8003006200a4976836d005609c433f91d722c60104009828507d900a6122824d049200940fb801f005e008c01380030062000419883dd096e129425a8175043208fc68881a50692046c2948029086e09c47ec916301f608f40a94031802203cc07a80390276053c2ac87d523e605ac06380f102e2422a001c1f7002246d40fb8249004a00bc00f8219002209341228039000646e48ab80311fa2340c8ca402f803e07dc008824d048a071401780f0803f0934122801f116e037c0fb821904924e5487281f2803f007c12280e9002200944698027043209240a584a5096e008c000845f0692069201cc12b027500c684881711ef900960fb8027002209241268245004a00c4311814319022bbc05080e11ef205c484740318c4605d4013801101f60da48da8e3d02750096126824900620094013817501f601e4016c53506d2230471e8737107633ac8fb8ec4804b009c5778245014209240138025066600c41268c7b028632040a7828d01c21f54642802d23e60274a978bb2806309240fb802710de0ccc012402d8492091431181f7049a061c050802d004900be02e8196805b188c0ba8027066621bc32e8187005206041ac839507ee2dcc56780788053188c8ea402582ea009c122926d002212dc25a8249049a556c31180fb00f2006429a811122ea345c0799040804707dc75282450492009c10c81f702ea093400084a5096a083422f827f0046070c048813d2b4a06d2011c4b7096a035c34a8120803f09241228622800718ec001820c803b009468787f700e5002e014801d003e03fc8d5800b004500a6005801d2326066c011c1f703b5008601c88b9094a117a00fc00b003a3dec0cd81f71f2100760d982292399002e00e801f00160014aec909d096e051c827400ba69a002c00e8021019e179cacd93fb05aa09340ae844d08a6008c9c98bb903c644ac80c91c92356575c7ea4023848604b405584370b7a0142005c01d0042033c004c479025a06bc081800b00120ff407c8595097609ba010ceff0b7a0ca200fc01d1f0e16f42f3801f03a20f8a00fc5e71a66033cacd934d05aa3d6479e824d02ba11342298f7b040e3ce45dc9393010a3e2c0f18d54803b0074002824d116e3d640d98f7b049212d47c681c51e7a576499590e51e86020c7c582e10e1209a42358c4d031a2f1200ec00501e606cc0fb91b8801b0174019817c800f467c0798f74800b00440028023000e49b44e4823f004e05d40748255049e28e4006822b047600740a9400d800a001c01192a701d22724936801d003d001e21f8005004600cc00880e9001a145c11d8e6b0b8600b41048057006200840178006804300c40028011006603a40068e6b0b86145c016820900ae10fc38c8007800a00440718023000e0084953816101d22194031803d005208dc34881e5229100f62d885b7238500c600280110066038c01180e9001a39ac2e18517005a0824003805700424a9c0b080310e0e031401e86a1011e0e1c2ea81630d4900f60028033002203a40068e6b0062008411287390d721ac434c80230b86145c016820900ae18ec11d8175004e176c01e8321007e320c5f993a114e500fe1ca803f077220ec8fb8753183e315c6788a9b0222061201ecb1115da2c3c51283970eb9))) (q (ReplayFast.packedGroup 5 0x1fc400c87df105e23445698495169a0054641941726fa3204083823f048a221a005c007001204ac00180270002004403c8c79047e091413082531902320c98288ab00322d3404e8bb31fde03543f5849501690026013800900160044000800318f609041298c83013e320463c823f093202d401a93050fd62d3400c8fef013a2eca004c00b0476000c0038027000200446358c6d0aba090404f825318e2320c9828bf1001209943f58fef256e2eb46178101142d002e00581f7044a000c003802700f231e463d8c850a6a10c429587dd15a62d3400a81391905002e00180270022087c63d40098002004400d40038006001c03c8395004e05d447a8019022a0aec08388c1107247ccac1800904e633b40ec80368013001c1ca807911ea0064001811515a6230441d883923e6560c00683c5012e0aec0838015034e0674013800100122bec1988cff19d6317c58c823b013a091424c849303762f62004c003000e0e5403c88f50032045456988c1107620e48f99583001a0f1404b82bb020e00540d381a925da00ec1b4800100220024015800f161a00b45e582450015003e00a80270022003c3cc821e801f0004120812d052e0e0401386f7075a25742538e67044611244d58192801b001c03c817516e62e1c084800f17090026000801100fe10e418c80f116e6031c120891b007d000e0008003048204b445e4003801a1dac1ca8369004e0004008823f048a004c0a980150f32002400e822b00d23f7c3b591f311921c2c0014013800e20ac03c400d801a0da4008826b072a001c03c88f5003204e49a8839518be337418d93af017e2f62006c3691c7a001c03c839506d223d49a8801918aa030c67581190771002e142914e800f0f54000400582ea2a3a001d1f3119224fca97932d17b500060018001000a00440fb800c80070014af080128003009c002824d000222e40fb932f000500060028249264e08642528001003e12d400381f704fd001e0028249264e08642528001003e17a40a4801100160d4429381cd25061e64003400b800a092410c9373000212940ab9327003e0084021800504920524126862303a60044004802902ea000c0788045027e03eca3494d902a6082c0058112803f05bc0af401383ee000a003c0df002209e42118003000e019c0cb400780120044003821f00520102004c009000a10a400880092366008c008800901c603a4002807f004a00c48b18fd9010a004c8cf804f08ce4614029801f226601bc12e93aa806300240028023082600c2011c00901c6407200fc5cd0bc2476c8994009884e000c019801f00460022019c24901c6008c2de80270c4a) (q (ReplayFast.packedGroup 3 0x9c0ba8001002229d403c8005154603ec120800904a62a94299814d01d620e441d801923e6042404e844514950026002800302ea009c07d8aa7000209040968a75072a004410f84990f32340400a8839002d00160018175004e29d41ca8249000a00640178aa7001204b434f9594801305d4001802714ea001400c8365001100160018175004e29d40618aa506d60014004ce3d15310016003800302ea009c53a80c3154a01e404f8009154e12542af814d08fe0012004c00302ea009c53a80c3154a0924096809f12c22a9a001c007004e0004001800902561564005807918f2321429a84310e8e0e8c996959f0fd6) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40292 : (runProg 6 (evenMask 217) (s40292,get4 s40292 0) p40292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R Z7106 u64 64),(R u1 Z3 1)⟩,⟨Z1019,Z4702,Z1019,Z1019⟩,⟨(R (R Z1817 u97 97) u103 103),Z5615,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2649 u56 56),(R Z6290 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z191 u76 76),Z3764,(R Z7347 u28 28),(R Z191 u76 76)⟩,⟨Z1202,Z5159,Z1202,Z1202⟩,⟨Z2035,(R (R Z5747 u56 56) u120 120),Z2035,Z2035⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6488 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4182,Z7555,(R u65 Z446 65)⟩,⟨Z1402,Z5389,Z1402,Z1402⟩,⟨(R Z2293 u76 76),Z5935,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3049,Z6658,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4479,(R (R (R Z7717 u28 28) u44 44) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5502,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),(R Z6100 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3263,(R Z6864 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,Z7165,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5076,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1856 98),(R (R Z5643 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2678,Z6382,Z2678,Z2678⟩⟩,⟨⟨(R Z268 u8 8),Z3830,Z7390,(R Z268 u8 8)⟩,⟨(R u93 Z1299 93),Z5186,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z5780,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u42 42),(R Z6526 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z506 u76 76),Z4314,(R Z7605 u44 44),(R Z506 u76 76)⟩,⟨Z1448,Z5419,Z1448,Z1448⟩,⟨(R u109 Z2323 109),Z5994,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,Z6690,Z3087,Z3087⟩⟩,⟨⟨Z922,Z4531,Z7789,Z922⟩,⟨(R u29 Z1568 29),Z5526,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3316 u120 120),Z6927,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7242 u28 28),Z88⟩,⟨Z1117,Z5105,Z1117,Z1117⟩,⟨Z1934,(R (R Z5676 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2752,Z6418,Z2752,Z2752⟩⟩,⟨⟨Z291,Z3876,(R Z7506 u88 88),Z291⟩,⟨Z1348,Z5324,Z1348,Z1348⟩,⟨(R u106 Z2185 106),(R (R Z5807 u56 56) u120 120),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2992 106),Z6594,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4367,(R (R Z7638 u28 28) u88 88),(R Z562 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5445,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6026 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3104,(R Z6772 u44 44),Z3104,Z3104⟩⟩,⟨⟨Z959,(R Z4591 u103 103),(R Z7819 u44 44),Z959⟩,⟨(R u80 Z1638 80),(R Z5560 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2553 113),Z6198,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R (R Z6985 u28 28) u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7314,(R u65 Z126 65)⟩,⟨Z1158,Z5125,Z1158,Z1158⟩,⟨(R u98 Z1969 98),(R (R Z5704 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2786 u120 120),(R (R Z6452 u28 28) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4138,Z7537,(R u72 Z383 72)⟩,⟨Z1380,Z5358,Z1380,Z1380⟩,⟨Z2230,(R Z5835 u103 103),Z2230,Z2230⟩,⟨Z3030,(R Z6626 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z708 80),Z4422,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),Z5475,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6066,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3205,(R (R Z6822 u44 44) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z988,(R (R (R Z4633 u56 56) u103 103) u120 120),Z988,Z988⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5589,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u49 Z2591 49),(R Z6248 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R Z7042 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7122 u28 28),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z4710 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1828,(R (R Z5621 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2653 u56 56),(R Z6354 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R Z7363 u44 44),(R u1 Z207 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5164,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5752,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u49 Z2907 49),(R Z6500 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z460 12),Z4255,(R Z7570 u88 88),(R u12 Z460 12)⟩,⟨Z1406,(R Z5395 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2304 45),Z5960,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3054,Z6666,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4495,(R Z7725 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z5506,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6114,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3296,(R Z6873 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z7181 u44 44),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1860 98),(R (R Z5647 u56 56) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2682 49),Z6390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3854,(R Z7489 u88 88),(R u72 Z275 72)⟩,⟨Z1327,Z5190,Z1327,Z1327⟩,⟨(R u106 Z2166 106),(R (R Z5784 u56 56) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2978 106),Z6570,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4326,(R Z7612 u44 44),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1457,(R (R Z5427 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u109 Z2328 109),(R Z6002 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3091,(R Z6700 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z927,(R (R Z4539 u56 56) u120 120),(R Z7797 u44 44),Z927⟩,⟨(R u93 Z1583 93),Z5530,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6154,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3320,Z6951,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7265 u44 44),(R u1 Z92 1)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨Z1948,(R Z5682 u103 103),Z1948,Z1948⟩,⟨Z2768,Z6426,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R Z7513 u28 28),(R u15 Z314 15)⟩,⟨Z1353,Z5331,Z1353,Z1353⟩,⟨Z2209,(R (R Z5812 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3004,(R Z6602 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4378,(R (R Z7653 u44 44) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z6034,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6795 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,(R (R Z4606 u56 56) u120 120),(R Z7823 u44 44),Z968⟩,⟨(R u80 Z1648 80),(R Z5565 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2557 113),Z6212,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,Z7004,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R Z7321 u28 28),(R u65 Z130 65)⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z1986,Z5716,Z1986,Z1986⟩,⟨Z2803,(R Z6464 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4143,Z7541,(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1385 u28 28),Z5364,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2238,(R (R Z5857 u56 56) u120 120),Z2238,Z2238⟩,⟨Z3034,(R Z6634 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4446,(R Z7685 u88 88),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1503 29),Z5480,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6074 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3209,(R Z6831 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z993,(R Z4643 u103 103),Z993,Z993⟩,⟨Z1787,(R (R Z5594 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2605 113),Z6258,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z7083 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7145 u44 44),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R (R Z4718 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1847 98),(R Z5626 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2664,Z6366,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7376 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z5169 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2074 72),(R Z5766 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2933 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4266,(R (R Z7577 u64 64) u88 88),(R u12 Z471 12)⟩,⟨Z1410,Z5407,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z5974,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6676,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z894,Z4506,(R Z7769 u44 44),Z894⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R Z6122 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3303,(R Z6877 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z7206,(R u65 Z64 65)⟩,⟨Z1101,Z5089,Z1101,Z1101⟩,⟨(R u45 Z1873 45),(R (R Z5659 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),(R Z6398 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3860,(R Z7494 u44 44),Z283⟩,⟨(R Z1333 u28 28),Z5314,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2174 106),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2984 106),Z6578,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4347,(R (R Z7617 u44 44) u64 64),(R u15 Z525 15)⟩,⟨(R Z1464 u76 76),Z5433,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2333 45),Z6010,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3095,(R Z6712 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z931,Z4550,(R Z7801 u44 44),Z931⟩,⟨(R Z1604 u79 79),Z5536,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2526 49),(R Z6166 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3331,(R Z6958 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R Z7282 u64 64),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z5114,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1956 98),(R Z5686 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2778,Z6434,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z318 15),Z3885,(R Z7517 u28 28),(R u15 Z318 15)⟩,⟨Z1357,(R (R Z5336 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2214 u44 44),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3011,Z6610,Z3011,Z3011⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4399,(R Z7661 u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1491 93),Z5462,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6046,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3158,(R Z6805 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z972,Z4614,(R (R Z7832 u44 44) u64 64),Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6220,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,(R Z7015 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3735,(R (R Z7332 u28 28) u88 88),(R u12 Z161 12)⟩,⟨Z1191,Z5139,Z1191,Z1191⟩,⟨Z1996,Z5722,Z1996,Z1996⟩,⟨(R Z2809 u56 56),(R Z6472 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4159 u103 103),(R Z7545 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1391,(R Z5374 u103 103),Z1391,Z1391⟩,⟨(R u106 Z2269 106),Z5862,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3041,(R Z6644 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4454 u56 56) u120 120),(R Z7706 u28 28),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1507 29),Z5494,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6082,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3237,(R (R Z6838 u28 28) u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1001,(R (R Z4679 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1799,Z5599,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z6266 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R Z7088 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R Z7153 u44 44),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),Z4730,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1852,(R Z5631 u103 103),Z1852,Z1852⟩,⟨Z2674,(R Z6374 u44 44),Z2674,Z2674⟩⟩,⟨⟨Z255,Z3818,(R Z7381 u44 44),Z255⟩,⟨(R u93 Z1286 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5776,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2946,(R Z6516 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z502,Z4302,(R Z7583 u28 28),Z502⟩,⟨Z1441,(R (R Z5413 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R Z5982 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,Z6683,Z3082,Z3082⟩⟩,⟨⟨Z907,Z4518,(R Z7777 u44 44),Z907⟩,⟨(R u29 Z1564 29),Z5520,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3312 u120 120),Z6887,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3614,(R Z7233 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1108,(R (R Z5098 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z6406 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z287 72),Z3868,(R (R Z7501 u28 28) u88 88),(R u72 Z287 72)⟩,⟨Z1344,(R Z5319 u103 103),Z1344,Z1344⟩,⟨(R u106 Z2178 106),Z5802,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2988 106),Z6586,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z558,Z4358,Z7630,Z558⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6018,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3099,Z6726,Z3099,Z3099⟩⟩,⟨⟨Z936,(R (R Z4575 u56 56) u120 120),(R Z7811 u64 64),Z936⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5551 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z6184,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,(R Z6974 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7309 u28 28),(R u65 Z116 65)⟩,⟨Z1149,Z5121,Z1149,Z1149⟩,⟨(R u98 Z1963 98),(R (R Z5698 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2782 u120 120),Z6444,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3963,(R Z7532 u44 44),(R u72 Z332 72)⟩,⟨Z1374,Z5349,Z1374,Z1374⟩,⟨Z2222,(R Z5831 u103 103),Z2222,Z2222⟩,⟨Z3023,Z6618,Z3023,Z3023⟩⟩,⟨⟨Z671,Z4410,(R (R Z7667 u44 44) u88 88),Z671⟩,⟨(R u93 Z1495 93),Z5467,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6054 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3183,Z6813,Z3183,Z3183⟩⟩,⟨⟨Z983,(R Z4626 u103 103),Z7844,Z983⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z5582 u56 56) u120 120),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u49 Z2587 49),Z6240,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3434,(R Z7026 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3759,(R (R Z7342 u64 64) u88 88),Z177⟩,⟨(R Z1197 u88 88),Z5151,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6480 u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4174 u56 56) u120 120),(R Z7550 u44 44),(R u1 Z415 1)⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨Z2274,Z5867,Z2274,Z2274⟩,⟨Z3045,(R (R Z6651 u44 44) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4463,(R (R Z7712 u28 28) u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),Z6090,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3258,Z6857,Z3258,Z3258⟩⟩,⟨⟨(R Z1010 u28 28),Z4691,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5608,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,Z6276,Z2628,Z2628⟩,⟨Z3491,Z7092,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7111 u44 44) u88 88),(R u1 Z4 1)⟩,⟨Z1023,Z4706,Z1023,Z1023⟩,⟨Z1818,(R Z5617 u103 103),Z1818,Z1818⟩,⟨(R Z2650 u56 56),(R Z6292 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z194,Z3765,(R Z7348 u28 28),Z194⟩,⟨Z1203,(R (R Z5161 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2041,(R (R Z5748 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2839 u103 103),(R (R Z6490 u64 64) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R Z7556 u64 64),(R u65 Z447 65)⟩,⟨Z1403,(R Z5391 u103 103),Z1403,Z1403⟩,⟨(R u45 Z2297 45),Z5954,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3050,Z6660,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4490,(R Z7718 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),Z6102,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3291,(R Z6865 u44 44),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7169 u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5079,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1857 98),Z5644,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2679 u120 120),Z6384,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z269 u8 8),Z3842,(R Z7394 u64 64),(R Z269 u8 8)⟩,⟨Z1304,(R (R Z5187 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z5781,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2973,(R Z6528 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z512,Z4315,Z7606,Z512⟩,⟨Z1450,Z5421,Z1450,Z1450⟩,⟨(R u109 Z2324 109),Z5996,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3088,Z6692,Z3088,Z3088⟩⟩,⟨⟨Z923,Z4534,(R Z7790 u64 64),Z923⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5527,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z6947 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7243 u28 28),(R u1 Z89 1)⟩,⟨Z1127,Z5106,Z1127,Z1127⟩,⟨Z1940,Z5677,Z1940,Z1940⟩,⟨Z2754,Z6420,Z2754,Z2754⟩⟩,⟨⟨Z293,Z3877,(R Z7509 u88 88),Z293⟩,⟨Z1349,Z5326,Z1349,Z1349⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨Z2994,Z6596,Z2994,Z2994⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4370,(R (R Z7639 u28 28) u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1484 93),(R Z5446 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6028 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3105,Z6774,Z3105,Z3105⟩⟩,⟨⟨Z960,Z4598,(R Z7820 u44 44),Z960⟩,⟨Z1639,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1639,Z1639⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6200,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3357,(R Z6987 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7318,(R u65 Z127 65)⟩,⟨Z1160,Z5129,Z1160,Z1160⟩,⟨Z1974,Z5706,Z1974,Z1974⟩,⟨Z2787,(R Z6458 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4139,(R Z7538 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1381 u28 28),(R (R Z5359 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2233,(R Z5837 u103 103),Z2233,Z2233⟩,⟨Z3031,(R Z6628 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z711 80),Z4426,(R (R Z7677 u64 64) u88 88),(R u80 Z711 80)⟩,⟨Z1500,(R (R Z5477 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z6068,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3206,(R Z6823 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z989,(R (R (R Z4635 u56 56) u103 103) u120 120),Z989,Z989⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5590 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2602 113),(R Z6250 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,Z7054,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7127 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z4711 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1837,Z5622,Z1837,Z1837⟩,⟨(R Z2654 u56 56),(R Z6356 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z218 u13 13),Z3793,(R Z7369 u64 64),(R Z218 u13 13)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5166 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5757 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2921 113),(R Z6502 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4258,(R (R Z7571 u44 44) u88 88),(R u12 Z462 12)⟩,⟨Z1407,Z5403,Z1407,Z1407⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5962,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6668,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4498 u56 56) u120 120),(R (R Z7726 u28 28) u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5508,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),Z6116,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3297,Z6874,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7202,(R u1 Z43 1)⟩,⟨Z1091,Z5085,Z1091,Z1091⟩,⟨Z1861,(R (R Z5648 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2693 49),Z6392,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3855,(R Z7490 u28 28),(R u72 Z276 72)⟩,⟨(R Z1328 u28 28),Z5191,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z5785 u56 56) u120 120),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2979,Z6572,Z2979,Z2979⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4334,(R Z7613 u44 44),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1460 u76 76),Z5429,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,(R Z6004 u44 44),Z2329,Z2329⟩,⟨Z3092,Z6702,Z3092,Z3092⟩⟩,⟨⟨Z928,Z4542,(R Z7798 u44 44),Z928⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6156,Z2522,Z2522⟩,⟨Z3321,(R Z6952 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R Z7271 u64 64),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R (R Z5111 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1949 u34 34),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2769,Z6428,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7514 u28 28),(R u15 Z315 15)⟩,⟨Z1354,(R Z5332 u103 103),Z1354,Z1354⟩,⟨(R Z2210 u44 44),(R (R Z5813 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3005,(R Z6604 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4381,(R Z7655 u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6036,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6798,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,(R (R Z4607 u56 56) u120 120),(R Z7825 u44 44),Z969⟩,⟨(R u80 Z1651 80),(R (R Z5573 u56 56) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6214,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3373,(R Z7008 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7325 u44 44),Z139⟩,⟨Z1172,(R (R Z5134 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1987,(R Z5717 u103 103),Z1987,Z1987⟩,⟨Z2804,(R (R Z6466 u44 44) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z392 72),Z4146,Z7542,(R u72 Z392 72)⟩,⟨Z1388,(R Z5365 u103 103),Z1388,Z1388⟩,⟨Z2239,(R (R Z5858 u56 56) u120 120),Z2239,Z2239⟩,⟨Z3035,(R Z6636 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4447,(R (R Z7687 u64 64) u88 88),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5482 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6076 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3211,(R (R Z6832 u28 28) u44 44),Z3211,Z3211⟩⟩,⟨⟨Z995,(R Z4647 u103 103),Z995,Z995⟩,⟨Z1788,Z5595,Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6260,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R Z7084 u28 28),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7148,(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R (R Z4719 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1848 98),(R Z5627 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2668,Z6368,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7377 u44 44),(R u65 Z239 65)⟩,⟨(R u29 Z1261 29),(R Z5170 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5767 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R Z6510 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4274,(R Z7580 u28 28),Z491⟩,⟨Z1411,(R (R Z5408 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z5976,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6678,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z900,Z4507,Z7771,Z900⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6124 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,(R Z6880 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3595,Z7207,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1105,Z5090,Z1105,Z1105⟩,⟨(R u45 Z1886 45),Z5666,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2719 113),(R Z6400 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3861,Z7495,(R u72 Z284 72)⟩,⟨Z1335,Z5315,Z1335,Z1335⟩,⟨(R u106 Z2175 106),(R Z5793 u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2985,Z6580,Z2985,Z2985⟩⟩,⟨⟨Z528,Z4350,(R Z7622 u64 64),Z528⟩,⟨(R Z1465 u76 76),Z5434,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2337 45),Z6012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3096,Z6717,Z3096,Z3096⟩⟩,⟨⟨Z932,Z4551,(R (R Z7802 u44 44) u64 64),Z932⟩,⟨Z1606,(R (R Z5538 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z6168 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,(R Z6959 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,Z7285,(R u1 Z103 1)⟩,⟨Z1146,Z5115,Z1146,Z1146⟩,⟨(R u98 Z1957 98),Z5693,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2779,Z6436,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R Z7520 u28 28),(R u15 Z320 15)⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨Z2215,(R Z5826 u103 103),Z2215,Z2215⟩,⟨Z3015,Z6612,Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4402,(R Z7662 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z5463,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6048,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3180 u64 64),(R Z6806 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z979,Z4615,Z7835,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6224,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,(R Z7016 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3741,(R (R Z7336 u44 44) u88 88),(R Z164 u8 8)⟩,⟨Z1193,Z5142,Z1193,Z1193⟩,⟨Z1998,Z5723,Z1998,Z1998⟩,⟨(R Z2810 u56 56),(R Z6474 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,Z4166,(R Z7546 u44 44),Z406⟩,⟨Z1392,Z5376,Z1392,Z1392⟩,⟨(R u106 Z2270 106),(R (R Z5863 u56 56) u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3042,(R Z6646 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4455 u56 56) u120 120),(R Z7708 u28 28),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6084,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3242,(R Z6849 u44 44),Z3242,Z3242⟩⟩,⟨⟨Z1002,Z4686,Z1002,Z1002⟩,⟨Z1800,Z5602,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,Z7089,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7154 u44 44),(R u65 Z31 65)⟩,⟨Z1042,Z4731,Z1042,Z1042⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R Z2675 u120 120),(R Z6376 u44 44),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z256,Z3823,(R (R Z7382 u44 44) u64 64),Z256⟩,⟨(R u93 Z1287 93),Z5181,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5777,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2947,(R Z6518 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u106 Z503 106),Z4306,(R Z7586 u28 28),(R u106 Z503 106)⟩,⟨Z1443,(R (R Z5414 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R Z5984 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,Z6684,Z3083,Z3083⟩⟩,⟨⟨Z908,Z4519,(R Z7778 u44 44),Z908⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5522,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3313,(R Z6905 u88 88),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7239 u28 28),(R u65 Z69 65)⟩,⟨Z1109,Z5100,Z1109,Z1109⟩,⟨(R u109 Z1917 109),(R Z5672 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z6408 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z288 72),Z3873,(R Z7503 u88 88),(R u72 Z288 72)⟩,⟨Z1345,Z5321,Z1345,Z1345⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z5803 u56 56) u120 120),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u106 Z2989 106),Z6588,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4362,(R (R Z7635 u28 28) u88 88),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6020,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3100,(R Z6741 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z941,Z4578,(R Z7814 u64 64),Z941⟩,⟨(R (R Z1630 u16 16) u64 64),Z5554,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6186 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R (R Z6975 u44 44) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7311,(R u65 Z117 65)⟩,⟨Z1151,Z5122,Z1151,Z1151⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,⟨(R Z2783 u120 120),(R Z6446 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4126,Z7533,(R (R Z352 u79 79) u103 103)⟩,⟨Z1375,Z5354,Z1375,Z1375⟩,⟨Z2223,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2223,Z2223⟩,⟨Z3026,Z6620,Z3026,Z3026⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4414,(R (R Z7668 u44 44) u88 88),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2396 45),(R Z6056 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3195,Z6815,Z3195,Z3195⟩⟩,⟨⟨Z984,(R Z4627 u103 103),Z7846,Z984⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5583 u56 56) u120 120),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u49 Z2588 49),Z6242,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3437,Z7029,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3760,(R Z7344 u28 28),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),(R (R Z5153 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,(R (R Z5739 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2835 u120 120),(R Z6482 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4175 u56 56) u120 120),(R (R Z7551 u44 44) u64 64),(R u1 Z420 1)⟩,⟨Z1396,Z5384,Z1396,Z1396⟩,⟨(R u106 Z2279 106),Z5868,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3046,(R (R Z6652 u44 44) u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4466,(R (R Z7713 u28 28) u44 44),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z6092,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3259,Z6858,Z3259,Z3259⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z4694 u56 56) u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5611,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2642,Z6278,Z2642,Z2642⟩,⟨Z3495,Z7093,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R Z7117 u64 64) u88 88),(R u1 Z8 1)⟩,⟨Z1024,Z4707,Z1024,Z1024⟩,⟨Z1824,Z5619,Z1824,Z1824⟩,⟨(R Z2651 u56 56),Z6350,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7351 u28 28),(R u1 Z195 1)⟩,⟨Z1206,Z5162,Z1206,Z1206⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5749 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2893,(R (R Z6492 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4187,Z7559,Z455⟩,⟨Z1404,(R Z5392 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z5956,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,Z6662,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4491,(R (R Z7722 u28 28) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,Z6106,Z2482,Z2482⟩,⟨Z3293,(R (R Z6868 u44 44) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7174,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5082,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1858 98),Z5645,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2680 u120 120),Z6386,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3843,(R Z7396 u64 64),(R Z270 u8 8)⟩,⟨Z1307,(R (R Z5188 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5782,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u106 Z2975 106),(R (R Z6530 u28 28) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4318,Z7608,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1452,Z5422,Z1452,Z1452⟩,⟨(R u109 Z2325 109),Z5998,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3089,Z6694,Z3089,Z3089⟩⟩,⟨⟨Z924,Z4535,(R Z7793 u64 64),Z924⟩,⟨(R u93 Z1580 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6150,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R Z6948 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7244 u28 28),(R u1 Z90 1)⟩,⟨Z1128,(R Z5107 u103 103),Z1128,Z1128⟩,⟨(R Z1945 u34 34),Z5678,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2756 u56 56),(R Z6422 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z298,Z3878,(R Z7510 u88 88),Z298⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨Z2203,Z5810,Z2203,Z2203⟩,⟨Z2999,(R Z6598 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z564 u79 79),Z4373,(R (R Z7641 u28 28) u88 88),(R Z564 u79 79)⟩,⟨(R u93 Z1485 93),Z5448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6030,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6778 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,Z4599,(R Z7821 u44 44),Z962⟩,⟨(R u80 Z1642 80),(R Z5563 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2555 113),Z6202,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R Z6991 u28 28) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7319 u64 64),(R u65 Z128 65)⟩,⟨Z1164,(R Z5130 u103 103),Z1164,Z1164⟩,⟨Z1983,Z5712,Z1983,Z1983⟩,⟨Z2801,(R Z6460 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z386 72),Z4141,(R Z7539 u44 44),(R u72 Z386 72)⟩,⟨(R Z1383 u28 28),Z5361,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2236,(R (R Z5853 u56 56) u120 120),Z2236,Z2236⟩,⟨Z3032,(R Z6630 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z712 80),Z4434,(R Z7680 u88 88),(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),Z5478,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6070,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3207,(R Z6826 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z990,(R Z4639 u103 103),Z990,Z990⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6251 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R Z7057 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7138 u44 44),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z4714 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u98 Z1845 98),Z5623,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2662,(R Z6358 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7370 u44 44),(R u65 Z221 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5167 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u72 Z2069 72),(R Z5762 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2927 113),(R Z6504 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4262,(R Z7572 u88 88),Z465⟩,⟨Z1408,(R (R Z5404 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6672 u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4499 u56 56) u120 120),(R (R Z7731 u28 28) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,Z5512,Z1552,Z1552⟩,⟨(R u49 Z2497 49),Z6118,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3300,Z6875,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7203 u88 88),(R u65 Z62 65)⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨Z1864,(R (R Z5649 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z6394,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3857,Z7492,(R u72 Z277 72)⟩,⟨(R Z1329 u28 28),Z5192,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5786,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u106 Z2982 106),(R Z6574 u44 44),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4338 u103 103),(R Z7614 u44 44),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),Z5430,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,(R Z6706 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z929,Z4546,(R Z7799 u44 44),Z929⟩,⟨(R u93 Z1592 93),Z5533,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z6158,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z6953,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7277 u44 44) u64 64),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z5112,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1951 98),(R Z5684 u103 103),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2770,Z6430,Z2770,Z2770⟩⟩,⟨⟨Z316,Z3882,(R (R Z7515 u28 28) u44 44),Z316⟩,⟨Z1355,Z5334,Z1355,Z1355⟩,⟨(R Z2211 u44 44),Z5816,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3006,Z6606,Z3006,Z3006⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4390 u103 103),(R (R Z7659 u64 64) u88 88),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6038,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6799 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z970,Z4610,(R (R Z7826 u44 44) u64 64),Z970⟩,⟨(R Z1654 u88 88),Z5574,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,Z6216,Z2575,Z2575⟩,⟨Z3375,(R Z7009 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z7330,Z141⟩,⟨Z1186,Z5136,Z1186,Z1186⟩,⟨Z1993,Z5719,Z1993,Z1993⟩,⟨Z2805,(R (R Z6468 u44 44) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4147,Z7543,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1389,Z5367,Z1389,Z1389⟩,⟨Z2240,(R (R Z5859 u56 56) u120 120),Z2240,Z2240⟩,⟨Z3037,(R Z6638 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4450,(R (R Z7698 u28 28) u44 44),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6078,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6833 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z996,Z4675,Z996,Z996⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6262,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,Z7086,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7151 u64 64),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),Z4722,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1849,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1849,Z1849⟩,⟨Z2669,Z6370,Z2669,Z2669⟩⟩,⟨⟨Z244,Z3811,(R Z7379 u44 44),Z244⟩,⟨Z1278,(R Z5171 u103 103),Z1278,Z1278⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z6512 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4294,(R (R Z7581 u28 28) u44 44),(R u106 Z492 106)⟩,⟨Z1412,Z5410,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,Z6680,Z3079,Z3079⟩⟩,⟨⟨Z904,Z4510,(R Z7775 u64 64),Z904⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5517 u56 56) u120 120),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2506 113),(R Z6128 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3309,(R Z6882 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7209,(R u65 Z66 65)⟩,⟨Z1106,Z5093,Z1106,Z1106⟩,⟨Z1894,Z5667,Z1894,Z1894⟩,⟨(R u113 Z2720 113),(R Z6402 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3864,Z7498,(R u72 Z285 72)⟩,⟨Z1337,Z5317,Z1337,Z1337⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z5794 u103 103),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R u106 Z2986 106),Z6582,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4353 u56 56) u120 120),Z7625,(R u15 Z531 15)⟩,⟨(R u29 Z1468 29),(R Z5435 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6014,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3097,(R Z6719 u88 88),Z3097,Z3097⟩⟩,⟨⟨Z933,Z4565,(R Z7807 u64 64),Z933⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5543 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,(R (R Z6971 u28 28) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7307,(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z5116,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R (R Z5694 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2780,Z6440,Z2780,Z2780⟩⟩,⟨⟨(R Z323 u8 8),Z3923,(R (R Z7521 u28 28) u64 64),(R Z323 u8 8)⟩,⟨Z1359,Z5340,Z1359,Z1359⟩,⟨Z2218,(R Z5827 u103 103),Z2218,Z2218⟩,⟨Z3016,Z6614,Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4406 u56 56) u120 120),(R Z7663 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),Z6050,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3181 u64 64),(R Z6807 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z980,Z4618,(R Z7836 u64 64),Z980⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5580,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2579 49),(R Z6232 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R Z7017 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3756,(R Z7337 u88 88),(R u72 Z173 72)⟩,⟨(R Z1195 u88 88),(R (R Z5144 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,Z5724,Z1999,Z1999⟩,⟨Z2828,(R Z6476 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4167,(R Z7547 u44 44),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z5378 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u106 Z2271 106),(R (R Z5864 u56 56) u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3043,(R Z6648 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4458,(R Z7709 u28 28),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1509 29),Z5496,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),Z6086,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3245,(R Z6855 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z1005,Z4687,Z1005,Z1005⟩,⟨Z1801,(R (R Z5604 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z6272,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z7090,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3564,(R (R Z7157 u44 44) u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),Z5073,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R Z5639 u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2676 u120 120),Z6378,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z265,Z3824,Z7383,Z265⟩,⟨(R u93 Z1292 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5778,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2959,(R Z6520 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u106 Z504 106),Z4310,(R Z7598 u44 44),(R u106 Z504 106)⟩,⟨Z1444,Z5417,Z1444,Z1444⟩,⟨(R u109 Z2321 109),(R Z5986 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3085,(R Z6686 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z920,(R Z4522 u103 103),(R (R Z7781 u44 44) u64 64),Z920⟩,⟨(R u29 Z1566 29),Z5523,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3314 u120 120),Z6918,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3616,(R Z7240 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1111,Z5102,Z1111,Z1111⟩,⟨(R (R Z1920 u97 97) u103 103),Z5674,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2742,Z6414,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z289 72),Z3874,(R Z7504 u88 88),(R u72 Z289 72)⟩,⟨Z1346,Z5322,Z1346,Z1346⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5804,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2990,Z6590,Z2990,Z2990⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4363,(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),Z5440,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6022,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3101,Z6743,Z3101,Z3101⟩⟩,⟨⟨Z957,Z4582,(R Z7817 u64 64),Z957⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5555 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6190 u28 28),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3351,(R Z6979 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,Z7312,(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5123 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u98 Z1967 98),(R (R Z5702 u56 56) u120 120),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2784 u120 120),(R Z6448 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4130,Z7534,(R u72 Z380 72)⟩,⟨Z1376,(R Z5355 u103 103),Z1376,Z1376⟩,⟨Z2224,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2224,Z2224⟩,⟨Z3028,Z6622,Z3028,Z3028⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4418,(R (R Z7669 u44 44) u88 88),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6058 u28 28),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3197,(R Z6817 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z985,(R Z4630 u103 103),(R Z7848 u64 64),Z985⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5585,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2589 49),Z6244,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z7033 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3762,(R Z7345 u28 28),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),Z5155,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,Z5742,Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6484 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4178,Z7553,(R u65 Z434 65)⟩,⟨Z1400,Z5385,Z1400,Z1400⟩,⟨(R u106 Z2280 106),(R (R Z5870 u56 56) u120 120),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3047,Z6654,Z3047,Z3047⟩⟩,⟨⟨Z830,Z4467,(R (R Z7714 u28 28) u44 44),Z830⟩,⟨(R u93 Z1529 93),Z5500,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2478,Z6094,Z2478,Z2478⟩,⟨Z3260,(R Z6862 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1017,(R (R Z4695 u56 56) u120 120),Z1017,Z1017⟩,⟨(R (R Z1814 u97 97) u103 103),Z5612,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2644,Z6280,Z2644,Z2644⟩,⟨Z3498,(R Z7094 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R Z7120 u28 28),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z4709 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨Z2652,Z6352,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R (R Z7352 u28 28) u64 64),(R u1 Z201 1)⟩,⟨Z1212,Z5163,Z1212,Z1212⟩,⟨(R (R Z2054 u8 8) u56 56),Z5751,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6498 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4254,(R (R Z7567 u28 28) u88 88),Z459⟩,⟨Z1405,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1405,Z1405⟩,⟨(R u45 Z2300 45),Z5958,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z6664,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R Z7724 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6108,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3294,Z6869,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7176 u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5083,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1859 98),Z5646,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2681,Z6388,Z2681,Z2681⟩⟩,⟨⟨(R Z273 u8 8),Z3852,(R Z7397 u64 64),(R Z273 u8 8)⟩,⟨Z1316,(R (R Z5189 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u106 Z2165 106),(R (R Z5783 u56 56) u120 120),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2976,(R (R Z6532 u28 28) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4322,(R Z7611 u64 64),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1454,(R Z5423 u103 103),Z1454,Z1454⟩,⟨(R u109 Z2326 109),Z6000,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3090,Z6696,Z3090,Z3090⟩⟩,⟨⟨Z926,(R (R Z4538 u56 56) u120 120),(R Z7796 u64 64),Z926⟩,⟨(R u93 Z1581 93),Z5529,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6152,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7264 u64 64),(R u1 Z91 1)⟩,⟨Z1139,Z5109,Z1139,Z1139⟩,⟨(R Z1946 u34 34),Z5679,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2757 u56 56),(R Z6424 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,Z3879,(R (R Z7511 u64 64) u88 88),Z300⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨Z2205,(R (R Z5811 u56 56) u120 120),Z2205,Z2205⟩,⟨Z3000,(R Z6600 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z567 12),Z4374,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6032,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6794 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z967,Z4602,(R (R Z7822 u44 44) u64 64),Z967⟩,⟨(R u80 Z1644 80),(R Z5564 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6210,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3366,(R Z7002 u44 44),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7320 u88 88),(R u65 Z129 65)⟩,⟨Z1165,Z5132,Z1165,Z1165⟩,⟨Z1984,(R (R Z5713 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2802,(R Z6462 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4142,Z7540,(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1384 u28 28),Z5362,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨Z3033,(R Z6632 u44 44),Z3033,Z3033⟩⟩,⟨⟨Z722,Z4435,(R (R Z7684 u64 64) u88 88),Z722⟩,⟨(R u29 Z1502 29),Z5479,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6072,Z2435,Z2435⟩,⟨Z3208,(R (R Z6828 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z992,(R Z4642 u103 103),Z992,Z992⟩,⟨Z1770,Z5593,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R Z6252 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3458,Z7082,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R Z7144 u64 64),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z4715 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u98 Z1846 98),Z5624,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2663,(R Z6360 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z227 65),Z3795,Z7371,(R u65 Z227 65)⟩,⟨Z1254,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1254,Z1254⟩,⟨(R u72 Z2071 72),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2928 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4265,(R Z7575 u88 88),(R u12 Z470 12)⟩,⟨Z1409,Z5406,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3076 u28 28) u44 44),Z6674,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z883,Z4502,(R (R Z7732 u28 28) u64 64),Z883⟩,⟨Z1553,(R Z5513 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2498 49),Z6120,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3302,Z6876,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R Z7204 u28 28),(R u65 Z63 65)⟩,⟨Z1096,Z5087,Z1096,Z1096⟩,⟨Z1869,Z5654,Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z6396,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z3859,Z7493,Z282⟩,⟨(R Z1330 u28 28),Z5313,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 (R u98 Z2173 98) 106),(R Z5791 u103 103),(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z2983,(R Z6576 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z524 15),Z4346,(R Z7616 u44 44),(R u15 Z524 15)⟩,⟨(R Z1463 u76 76),Z5431,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3094,(R Z6708 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z930,Z4547,(R Z7800 u44 44),Z930⟩,⟨(R u93 Z1594 93),(R Z5534 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6956,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,Z7278,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),Z5113,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1953,(R Z5685 u103 103),Z1953,Z1953⟩,⟨Z2777,Z6432,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z317 15),Z3883,(R Z7516 u28 28),(R u15 Z317 15)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R Z5823 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3009,Z6608,Z3009,Z3009⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4398,(R (R Z7660 u44 44) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1490 93),Z5461,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6040,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6803,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z971,Z4611,(R (R Z7829 u44 44) u64 64),Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5575,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6218,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,Z7011,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3733,(R Z7331 u64 64),(R u12 Z150 12)⟩,⟨Z1187,Z5137,Z1187,Z1187⟩,⟨Z1995,(R (R Z5721 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2807,(R Z6470 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4154,Z7544,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1390,(R (R Z5369 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨Z3038,(R Z6640 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4453 u56 56) u120 120),(R (R Z7705 u28 28) u44 44),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5485 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z6834 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4678 u56 56) u120 120),Z999,Z999⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6264,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,Z7087,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7152 u44 44),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),Z4726,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1850,(R Z5630 u103 103),Z1850,Z1850⟩,⟨Z2670,Z6372,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3813,(R Z7380 u44 44),Z247⟩,⟨(R u93 Z1281 93),Z5178,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2107 u42 42),(R (R Z5775 u56 56) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2942,(R Z6514 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4298 u56 56) u120 120),(R Z7582 u28 28),(R u106 Z495 106)⟩,⟨Z1440,(R (R Z5412 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,Z6682,Z3080,Z3080⟩⟩,⟨⟨Z906,Z4511,(R Z7776 u44 44),Z906⟩,⟨(R u29 Z1557 29),Z5519,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3311 u120 120),(R Z6883 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7231 u44 44) u88 88),(R u65 Z67 65)⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R (R Z5668 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),(R Z6404 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3866,(R Z7500 u64 64),(R u72 Z286 72)⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z5795 u103 103),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2987,Z6584,Z2987,Z2987⟩⟩,⟨⟨Z554,(R (R Z4354 u56 56) u120 120),(R Z7629 u64 64),Z554⟩,⟨(R u29 Z1469 29),Z5437,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z6016,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3098,(R Z6724 u44 44),Z3098,Z3098⟩⟩,⟨⟨Z934,(R (R Z4574 u56 56) u120 120),Z7810,Z934⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5547 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2531 49),Z6180,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R Z6973 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7308 u88 88),(R u65 Z115 65)⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨(R u98 Z1962 98),Z5696,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2781 u120 120),Z6442,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z3927,Z7531,(R u72 Z329 72)⟩,⟨Z1360,(R (R Z5348 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2219,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2219,Z2219⟩,⟨Z3018,Z6616,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4407 u56 56) u120 120),(R (R Z7666 u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5465 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6052,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),(R Z6811 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z981,Z4619,(R Z7839 u64 64),Z981⟩,⟨(R u98 Z1751 98),(R (R Z5581 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2586 49),Z6238,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3433,(R (R Z7021 u44 44) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3758,(R Z7341 u88 88),(R u72 Z174 72)⟩,⟨(R Z1196 u88 88),Z5145,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨Z2831,(R Z6478 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R Z7548 u44 44),(R u1 Z414 1)⟩,⟨Z1394,Z5379,Z1394,Z1394⟩,⟨Z2273,(R (R Z5865 u56 56) u120 120),Z2273,Z2273⟩,⟨Z3044,(R (R Z6650 u44 44) u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z819 80),Z4462,(R (R Z7711 u28 28) u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),Z5497,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2470 80),Z6088,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3246,(R Z6856 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z1008,Z4690,Z1008,Z1008⟩,⟨Z1811,Z5607,Z1811,Z1811⟩,⟨Z2626,Z6274,Z2626,Z2626⟩,⟨Z3489,Z7091,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,(R Z7162 u64 64),Z35⟩,⟨(R u29 Z1050 29),Z5074,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u98 Z1855 98),Z5641,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2677 u120 120),Z6380,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z267,Z3825,(R Z7387 u64 64),Z267⟩,⟨(R u93 Z1293 93),Z5184,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,(R Z6524 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u106 Z505 106),Z4313,(R Z7604 u64 64),(R u106 Z505 106)⟩,⟨Z1446,Z5418,Z1446,Z1446⟩,⟨(R u109 Z2322 109),(R Z5988 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3086,(R Z6688 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z921,Z4530,(R Z7786 u64 64),Z921⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5524 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),(R Z6142 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u120 120),(R Z6925 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3617,(R (R Z7241 u28 28) u44 44),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨Z2751,Z6416,Z2751,Z2751⟩⟩,⟨⟨Z290,Z3875,(R (R Z7505 u44 44) u88 88),Z290⟩,⟨Z1347,(R (R Z5323 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5805,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u106 Z2991 106),Z6592,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4366,(R (R Z7637 u28 28) u88 88),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6024,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3102,Z6751,Z3102,Z3102⟩⟩,⟨⟨Z958,Z4586,(R Z7818 u44 44),Z958⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5557,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6192 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R (R Z6981 u64 64) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R Z7313 u44 44),(R u65 Z125 65)⟩,⟨Z1155,Z5124,Z1155,Z1155⟩,⟨(R u98 Z1968 98),(R (R Z5703 u56 56) u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2785,(R (R Z6450 u28 28) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4134,Z7536,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1377,Z5357,Z1377,Z1377⟩,⟨Z2225,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2225,Z2225⟩,⟨Z3029,Z6624,Z3029,Z3029⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4419,(R (R Z7671 u44 44) u88 88),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6060 u28 28),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3198,(R (R Z6818 u28 28) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z986,(R Z4631 u103 103),Z7849,Z986⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5586,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2590 49),(R Z6246 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,Z7039,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3763,(R (R Z7346 u28 28) u44 44),(R u72 Z186 72)⟩,⟨Z1200,(R Z5157 u103 103),Z1200,Z1200⟩,⟨Z2032,(R (R Z5743 u56 56) u120 120),Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6486 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4179,Z7554,(R u65 Z440 65)⟩,⟨Z1401,(R (R Z5386 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u106 Z2282 106),(R (R Z5871 u56 56) u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3048,Z6656,Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R (R Z7716 u28 28) u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5501,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2479 80),(R Z6098 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3261,(R Z6863 u44 44),Z3261,Z3261⟩⟩,⟨⟨Z1018,Z4698,Z1018,Z1018⟩,⟨(R Z1815 u97 97),(R (R Z5613 u56 56) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,Z6286,Z2648,Z2648⟩,⟨Z3500,(R Z7100 u44 44),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40292 ok40292)
