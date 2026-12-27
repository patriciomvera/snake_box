import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s26274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 900812289685913640) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7674521149379438624776) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 127557308317776) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 11437512781245968695318) (lf 8855401020266358947884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 102762089264516544363790356) (lf 78074720927756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175194349)) (node (node (lf 712727) (lf 100060793061411) (lf 712727) (lf 712727)) (node (lf 12685058221) (lf 9298059832039456702516) (lf 12685058221) (lf 12685058221)) (node (lf 6510288969) (lf 114359276273686) (lf 6510288969) (lf 6510288969)) (lf 1711436585663037500)) (node (node (lf 88859811120682653817520134) (lf 117660831105102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 9298122889031309770816) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 130855172161606) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 8855392010868080934952) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 90169080578056) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623227781164) (lf 7674737348549831868472) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13758734477) (lf 1135001675037114412) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 8855256906177794457646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206549) (lf 101164599672846) (lf 134705007206549) (lf 134705007206549)) (lf 16577880275)) (node (node (lf 5972860937) (lf 1135014320695902262) (lf 5972860937) (lf 5972860937)) (node (lf 12953575609) (lf 7379562420672666271798) (lf 12953575609) (lf 12953575609)) (node (lf 1827027) (lf 7969822184643240591382) (lf 1827027) (lf 1827027)) (lf 16913400032)) (node (node (lf 31338833174565) (lf 1008923970718318659) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 7379508371979579588652) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 118756383326216) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 8560262135479863541828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739465) (lf 1008901980485607470) (lf 1006739465) (lf 1006739465)) (node (lf 4362543145) (lf 918829986730311726) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748167) (lf 8560036925811680657422) (lf 119311441748167) (lf 119311441748167)) (lf 1135041812513980628)) (node (node (lf 2342934) (lf 1080969471201927232) (lf 2342934) (lf 2342934)) (node (lf 97926681079912863791333380) (lf 954863182198456374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 118758262374436) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 128104447402149) (lf 774711500119310376) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1135023662652096590) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 107763280150566) (lf 6912794663) (lf 6912794663)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 900812289282998307) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 900814488709169196) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430988) (lf 8560172030501967134728) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 8781623070961850581072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 98961281540148) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 8855446057362144362542) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 82473304375316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805122822326)) (node (node (lf 88255274414894044026257412) (lf 1135017065582231619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 114361557975096) (lf 123709890961617) (lf 123709890961617)) (lf 3227941)) (node (node (lf 11611234443) (lf 7896017203845363302440) (lf 11611234443) (lf 11611234443)) (node (lf 99740291179273090748661770) (lf 78074452492296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 108863999754296) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 9298059825442386935848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 91268592222216) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 127557845188696) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091751) (lf 6715425586424339398702) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 101164465455116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16175194321)) (node (node (lf 100065692762246) (lf 954863187500105782) (lf 100065692762246) (lf 100065692762246)) (node (lf 16980091053) (lf 1008905279020580916) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 134150485868566) (lf 119311441764553) (lf 119311441764553)) (lf 16980549869)) (node (node (lf 127005338443943) (lf 131952334995534) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 8855355999663247949896) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 129756331606096) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 9298122875837170237480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920481182758551566) (lf 8560027915313891016712) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639757) (lf 8560226100085774745656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 122887) (lf 819750800632234030) (lf 122887) (lf 122887)) (node (lf 3825655861) (lf 864786791201767470) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 118756785979406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679253)) (node (node (lf 1261056275651919880) (lf 105558351282211) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 7969885235038023893014) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 57728185999399) (lf 1135024762163740739) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1080976068271784012) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 8707610890496253411364) (lf 15906676901) (lf 15906676901)) (lf 3293511))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 64324987412517) (lf 7084369473998944649260) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 134149546344456) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 8560226107782356140102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 149534520999944) (lf 1135002774548742190) (lf 149534520999944) (lf 149534520999944)) (node (lf 101717107974313) (lf 9298077843139431333934) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 114358739402766) (lf 122610110881943) (lf 122610110881943)) (lf 1135041811574325428)) (node (node (lf 352291) (lf 918844280247222339) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 1135007169977630774) (lf 125907840344261) (lf 125907840344261)) (node (lf 2072797) (lf 114360350015526) (lf 2072797) (lf 2072797)) (lf 3408153)) (node (node (lf 101716168319113) (lf 8855211866882985787432) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 1080987063388209230) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 127554489745446) (lf 15638257831) (lf 15638257831)) (lf 3211601))) (node (node (node (lf 73733) (lf 963862690173468712) (lf 73733) (lf 73733)) (node (lf 103915996881045) (lf 9298059827641410191404) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 9076870055333542608976) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10182981059645083369476) (lf 963869287243235380) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 53332287348821) (lf 7969669061156398088212) (lf 53332287348821) (lf 53332287348821)) (lf 7986913337)) (node (node (lf 99517145063557) (lf 112163272900684) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007083520135) (lf 7822338327135587500096) (lf 127007083520135) (lf 127007083520135)) (node (lf 1013431976714764496) (lf 130854232637496) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162407)) (node (node (lf 8633859947400709554314) (lf 7084369471799921393704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 5534689829625983565832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388457) (lf 129754720993336) (lf 132506789388457) (lf 132506789388457)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 8855355982071061905448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 108860778528776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 134155988795496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167489029) (lf 918841537910636588) (lf 5167489029) (lf 5167489029)) (node (lf 135802102669479) (lf 810743595673223214) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 7969930265536739541004) (lf 117112149942421) (lf 117112149942421)) (lf 16175145169)) (node (node (lf 117659959222406) (lf 1008906383028650038) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819292335) (lf 8855392017465150701620) (lf 12819292335) (lf 12819292335)) (node (lf 119311374647496) (lf 91269531746326) (lf 119311374647496) (lf 119311374647496)) (lf 25636552814)) (node (node (lf 127005875364007) (lf 138551552344142) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1008916274136858696) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 127557845188696) (lf 7852630117) (lf 7852630117)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 6715398563727063498796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 7305658325498614562824) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 9076770962947600744504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301723147) (lf 918829992434565166) (lf 5301723147) (lf 5301723147)) (node (lf 3825655849) (lf 8855301942174068244526) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 134149948997646) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 12684796045) (lf 954868685058244672) (lf 12684796045) (lf 12684796045)) (node (lf 1630403) (lf 7822320307239519846454) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 9076734915458884042774) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 57727112224777) (lf 1080987068958376032) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013063) (lf 8265105227498765598796) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455)) (lf 3457353))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 7822239236948668891180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096337) (lf 7674674271766769500168) (lf 7584096337) (lf 7584096337)) (node (lf 7584211051) (lf 8560262136579375169606) (lf 7584211051) (lf 7584211051))) (node (node (lf 149538950184968) (lf 900818886352863267) (lf 149538950184968) (lf 149538950184968)) (node (lf 105565532897460) (lf 1080959575597367342) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 135249460641806) (lf 135804116164807) (lf 135804116164807)) (lf 974935)) (node (node (lf 1400995) (lf 954873077803057219) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 9298122883533751631926) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401323098192) (lf 1622086) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359007)) (node (node (lf 1044936279962468516) (lf 7895990182247599030312) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7969930299079227113608) (lf 9298167936022699835476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 135251071254566) (lf 16577781959) (lf 16577781959)) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 1008913530189774888) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857885867424759956) (lf 954857684640317484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 8560226073697495678984) (lf 14295916691) (lf 14295916691)) (lf 62129856946281)) (node (node (lf 14295408773) (lf 1008913530995081268) (lf 14295408773) (lf 14295408773)) (node (lf 8389140541) (lf 7896071253637961613364) (lf 8389140541) (lf 8389140541)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (lf 7852597337)) (node (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 963875879145553984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925349) (lf 118760409858116) (lf 1925349) (lf 1925349)) (lf 3457321)) (node (node (lf 11068316684945203691532) (lf 8855256902879259574312) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 7674512142180183867400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 114362363281476) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 1360147563759878158) (lf 1080956277062484008) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8707854107422429315212) (lf 129751499767816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 135256305746036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 1008900880973979692) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 819750794927980590) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 7969669057857863204878) (lf 119311307415701) (lf 119311307415701)) (lf 13651122103080490516530)) (node (node (lf 3825393673) (lf 1080963973643788342) (lf 3825393673) (lf 3825393673)) (node (lf 175926223011896) (lf 9298122882434240004148) (lf 175926223011896) (lf 175926223011896)) (node (lf 190221686292554) (lf 127553416003606) (lf 190221686292554) (lf 190221686292554)) (lf 16980517089)) (node (node (lf 8486285992611741450374) (lf 1080980471888609364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 8855392028460266979400) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 135254426697816) (lf 7852564517) (lf 7852564517)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 783720898397323308) (lf 12282405043) (lf 12282405043)) (node (lf 5436465225) (lf 101164197019656) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 8707755023276515573828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95667109314694) (lf 107214061289518) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 7822320302841473335342) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003847) (lf 7305649321597894688782) (lf 65426781003847) (lf 65426781003847)) (lf 134706483601589)) (node (node (lf 14765490316) (lf 1008911880586788928) (lf 14765490316) (lf 14765490316)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 9076897045045469675542) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 10920940896786378440712) (lf 1135039058432458864) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119310502125705) (lf 9298167931624653324364) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 8560181053094384680996) (lf 7986864231) (lf 7986864231)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 810740302842593320) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 864785691690139692) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 9076626821371245559816) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960527) (lf 8707908146763358076998) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 918833290969448500) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 9298113871936450363438) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 8781541969884674048014) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383)) (node (node (lf 55528894341157) (lf 1008916274136809539) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520556769360) (lf 1933420) (lf 193520556769360) (lf 193520556769360)) (lf 3490079)) (node (node (lf 1044936279962452104) (lf 7084360464600666636328) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443753096) (lf 76974940848136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161893) (lf 8560226090190170095654) (lf 7584161893) (lf 7584161893)) (lf 3539285))) (node (node (node (lf 900812293645844612) (lf 1135014319756378152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424767508519) (lf 1135001672419491884) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9076770936559321677832) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1657386792662171728)) (node (node (lf 1237015) (lf 1135006070465912884) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 900818886755680308) (lf 12953559221) (lf 12953559221)) (node (lf 6510288981) (lf 7969930269934786052116) (lf 6510288981) (lf 6510288981)) (lf 1693418338862694456)) (node (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7896161332227578953792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 114362497499206) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 11068532865973856010252) (lf 7896071247040891846696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 6051207670890045292552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 118760544075846) (lf 7449976939) (lf 7449976939)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7896107275837910876200) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7969669054559328321544) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 129756331606096) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 878300894926897196) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 9298122878036193493036) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 82472767504396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107217)) (node (node (lf 5838921751) (lf 100066497511478) (lf 5838921751) (lf 5838921751)) (node (lf 1548469) (lf 918833285265195060) (lf 1548469) (lf 1548469)) (node (lf 794713) (lf 118757322850326) (lf 794713) (lf 794713)) (lf 1711436585662906428)) (node (node (lf 88859811120685952352403462) (lf 123156241842254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 8855446067257749012544) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 135253218738246) (lf 1925315) (lf 1925315)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 9298113868637915480104) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 6789140484234552836104) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 7969885253729721565240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891447050372) (lf 1135001672419401772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 9297978763947629002798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 107761669537806) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 5973155861) (lf 900825483422752832) (lf 5973155861) (lf 5973155861)) (node (lf 12953559225) (lf 864791189248278582) (lf 12953559225) (lf 12953559225)) (node (lf 1827019) (lf 8560117995003019984918) (lf 1827019) (lf 1827019)) (lf 16913400000)) (node (node (lf 22542605918217) (lf 1080981569252753494) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 954875276826361932) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 7527082324569524437036) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 127552476479496) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 8707836088069808390212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435940877) (lf 1008913530592428078) (lf 5435940877) (lf 5435940877)) (node (lf 532537) (lf 7822338317239982850094) (lf 532537) (lf 532537)) (node (lf 135804250415315) (lf 101164599672846) (lf 135804250415315) (lf 135804250415315)) (lf 1135041812513980596)) (node (node (lf 2342926) (lf 1080971125838446656) (lf 2342926) (lf 2342926)) (node (lf 97926681115941660810297348) (lf 963870381587415094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810645) (lf 127554355527716) (lf 1810645) (lf 1810645)) (lf 3522833)) (node (node (lf 101716168335497) (lf 7822194198753371848744) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 1008923970718318670) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 108862791794726) (lf 16040927463) (lf 16040927463)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 8707745983091911983112) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957436268774) (lf 9076770976141740277840) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5704425491) (lf 107214463942708) (lf 5704425491) (lf 5704425491)) (node (lf 1548459) (lf 7084369478396991160372) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 82473304375316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398)) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 8855337980866691924032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 118759604551736) (lf 15101305049) (lf 15101305049)) (lf 3260709)) (node (node (lf 15772000427) (lf 8264952085320225423400) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8559928836122088685576) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 114361557975096) (lf 132506789404873) (lf 132506789404873)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 918826688195428392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1114120) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 130856380121176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 864785690951942188) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091735) (lf 7084360467899201519662) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 108861046964236) (lf 119311307530437) (lf 119311307530437)) (lf 16175177961)) (node (node (lf 117657878806662) (lf 954870335600754742) (lf 117657878806662) (lf 117657878806662)) (node (lf 2072765) (lf 1080962874132250676) (lf 2072765) (lf 2072765)) (node (lf 123709622509769) (lf 135249997512726) (lf 123709622509769) (lf 123709622509769)) (lf 16980549853)) (node (node (lf 100616656707719) (lf 131948912164931) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 130855843250256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 8855446054063609479208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 8707601867903835865096) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 8781587028970692018232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 385039) (lf 864786790262095907) (lf 385039) (lf 385039)) (node (lf 3825655861) (lf 7822284274044454305838) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 127552879132686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566565)) (node (node (lf 1261056277933637652) (lf 105564055650368) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 8560181045397803286550) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 1135019264605536332) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 101166076067876) (lf 16443547845) (lf 16443547845)) (lf 3375433))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 7379517379178834346028) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 135249057988616) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 8707800060372300988486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080049508360) (lf 819754099167117364) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 106115288719529) (lf 954858784151945262) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415303) (lf 118756785979406) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 8855392018564662329398) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 118758396592166) (lf 15101321431) (lf 15101321431)) (lf 3424537)) (node (node (lf 128105521160357) (lf 7379481348182792060968) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 1135030259721961550) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 129753513033766) (lf 16577847527) (lf 16577847527)) (lf 3277139))) (node (node (node (lf 335881) (lf 963862685005930536) (lf 335881) (lf 335881)) (node (lf 134702322458773) (lf 918828887218683948) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 8707754990291166740488) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131957436235950) (lf 8707908156658962727000) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12147925139) (lf 963869282075697204) (lf 12147925139) (lf 12147925139)) (node (lf 104466222563498) (lf 8855256909476329340980) (lf 104466222563498) (lf 104466222563498)) (node (lf 5973401685) (lf 1212436) (lf 5973401685) (lf 5973401685)) (lf 7986815065)) (node (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 7896125303430559924288) (lf 127008023044231) (lf 127008023044231)) (node (lf 876645) (lf 134152767569976) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 1417261) (lf 819747496393097256) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 130854232637496) (lf 128108474212521) (lf 128108474212521)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 954855485617061928) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 114358336749576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 130857722298476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167751181) (lf 94568939372588) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669463) (lf 7896017207143898185774) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 82472901722126) (lf 134704470319253) (lf 134704470319253)) (lf 1085498367919587536)) (node (node (lf 1543675913) (lf 1008906378532118582) (lf 1543675913) (lf 1543675913)) (node (lf 105565935550638) (lf 9298113875234985246772) (lf 105565935550638) (lf 105565935550638)) (node (lf 123159866671304) (lf 101165136543766) (lf 123159866671304) (lf 123159866671304)) (lf 3129462)) (node (node (lf 127005338427527) (lf 963886874261880899) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 1080973869248528456) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 129756868477016) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 7674593206973476683784) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823917) (lf 7674737355146901635140) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301985295) (lf 95662746484771) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 9298023799943902789678) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 135249460641806) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 12617678988) (lf 954868679756505152) (lf 12617678988) (lf 12617678988)) (node (lf 1663171) (lf 7896107283534492270646) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 8560262110191096102934) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 57728185999369) (lf 1135030262339436640) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 8855401037858544992332) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 134151425392676) (lf 7986815079) (lf 7986815079)) (lf 3490121))) (node (node (node (lf 10134560903) (lf 95668450910254) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298487368) (lf 7969822176946659196936) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211047) (lf 8707836089169320017990) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 900818892459933748) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857256) (lf 1135002771931119662) (lf 101717040857256) (lf 101717040857256)) (node (lf 118211661586583) (lf 8707745986390446866446) (lf 118211661586583) (lf 118211661586583)) (lf 974903)) (node (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 8855446061760190873654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401323098192) (lf 1704016) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408159)) (node (node (lf 1044928033423917192) (lf 8264925063722461151272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 8855446079352376918102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 8560118003799113007142) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 110512261111941) (lf 1080956280485314600) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002857884217955877012) (lf 963864884029276204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 8707800026287440527368) (lf 16309215443) (lf 16309215443)) (lf 62129856946257)) (node (node (lf 14295670933) (lf 1080962877555081268) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 118757188632596) (lf 5973401673) (lf 5973401673)) (lf 7852597305)) (node (node (lf 8412490009117514285188) (lf 1080976068271767619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1008911876090347584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 11068532865973856059428) (lf 7379562412976084877352) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 7969660047360073564168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 118760409858116) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 1360147563759845390) (lf 1134999473396236328) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8707854109071898083468) (lf 130851011411976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 7305793459875714990136) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 7822239238048180518958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 9076473702282449567758) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691)) (node (node (lf 5972877321) (lf 1080971125167358006) (lf 5972877321) (lf 5972877321)) (node (lf 175926223011896) (lf 8855446060660679245876) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827037) (lf 135249997512726) (lf 1827037) (lf 1827037)) (lf 16980517057)) (node (node (lf 8486322021408760414342) (lf 1135023665269669972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 9298113886230101524552) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 134155988795496) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 7822203208151649861676) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 107761266884616) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 7969930296323065118788) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11678113930) (lf 954858784151855150) (lf 11678113930) (lf 11678113930)) (node (lf 3825639465) (lf 8265042160611307880494) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 8560027918612425900046) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461525)) (node (node (lf 120958896734348) (lf 1008911876090257472) (lf 120958896734348) (lf 120958896734348)) (node (lf 55531042086981) (lf 918834384776822838) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980386013) (lf 91270471270436) (lf 16980386013) (lf 16980386013)) (lf 3383707)) (node (node (lf 10920940896786378424328) (lf 1135039055815114819) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147913) (lf 9298239989218691383372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 8781541981979301953572) (lf 7449927751) (lf 7449927751)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 878300894658461736) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 7896071249239915102252) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 7305793433487435923464) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 9076843028238220197958) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 918833285130903604) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 8265105211006091182126) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 9076689875064563744782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805928259798)) (node (node (lf 88255274414894044227608610) (lf 1080973869248479299) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172895966150788) (lf 900825483825446976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 1949806) (lf 123710025179345) (lf 123710025179345)) (lf 3522847)) (node (node (lf 1400875) (lf 7379508369780556333096) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8707493781512778776584) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 8781587019075087368230) (lf 7584161865) (lf 7584161865)) (lf 3359063))) (node (node (node (lf 109962438189190) (lf 783720896249823267) (lf 109962438189190) (lf 109962438189190)) (node (lf 30239992635415) (lf 7896161321232462676012) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 8707908112678497615880) (lf 1744981) (lf 1744981)) (lf 1657386792662138960)) (node (node (lf 188435) (lf 864791194952532022) (lf 188435) (lf 188435)) (node (lf 12953559213) (lf 7822320306140008218676) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 1228822) (lf 5973385289) (lf 5973385289)) (lf 1693417238545760312)) (node (node (lf 30239724216359) (lf 116553870327875) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 9298113881832055013440) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 118760544075846) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 95119232770189) (lf 8265006128515753967656) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 82472499068936) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960523) (lf 127556637229126) (lf 7449960523) (lf 7449960523)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 8265042157312772997160) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 8707538817509052563464) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 130855843250256) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 1146892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16175194345)) (node (node (lf 118209782145171) (lf 100060793167926) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 954862082686828596) (lf 16980091061) (lf 16980091061)) (node (lf 729161) (lf 129752439291926) (lf 729161) (lf 729161)) (lf 1711436585126035516)) (node (node (lf 100617059377319) (lf 123151745400899) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 918844280381472840) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 118761215164496) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 8265105207707556298792) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758551622) (lf 7305649318299359805448) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057873101) (lf 9076689898154307928120) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 1135014320024813612) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 7379562416274619760686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 108861181181966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1108019665060905138)) (node (node (lf 5973155849) (lf 918839882200670272) (lf 5973155849) (lf 5973155849)) (node (lf 106115624304824) (lf 7822284278442500816950) (lf 106115624304824) (lf 106115624304824)) (node (lf 1728715) (lf 9076626829067826954262) (lf 1728715) (lf 1728715)) (lf 16913268928)) (node (node (lf 57727112241189) (lf 1080981565829988419) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 963882476215320652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 7305658340891777351716) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 810742496161595436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 8707908145663846449220) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435940873) (lf 1080959579020197934) (lf 5435940873) (lf 5435940873)) (node (lf 466985) (lf 7896125293534955274286) (lf 466985) (lf 466985)) (node (lf 119311441748119) (lf 107761669537806) (lf 119311441748119) (lf 119311441748119)) (lf 1135041812513849524)) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1008906378532208694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353229) (lf 1359910) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 128105521160359) (lf 7895981175048344272936) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1080981565829988430) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 114360350015526) (lf 16577798375) (lf 16577798375)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 918826693899681832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 8265042159511796252716) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 7674737322161552801800) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 8707908152260916215888) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3556941829) (lf 954862087988478004) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 7379517383576880857140) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 6789077440436839301140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986913385)) (node (node (lf 95119098552453) (lf 112155421147171) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 9298059838636526469184) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305041) (lf 127555697705016) (lf 15101305041) (lf 15101305041)) (lf 3309861)) (node (node (lf 11745452171) (lf 8855247895680004816936) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 8707502788712033533960) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 118759604551736) (lf 128108608430249) (lf 128108608430249)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 7896125290236420390952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 129757942218856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 909820592747806859) (lf 900814488306475052) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802505339063) (lf 7379508373079091216430) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 114358605185036) (lf 119311307530389) (lf 119311307530389)) (lf 132507057856721)) (node (node (lf 117659959222418) (lf 963870381587324982) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575607) (lf 1135006070466002996) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 6789140491931134230550) (lf 123709622493385) (lf 123709622493385)) (lf 16980484317)) (node (node (lf 127005875314855) (lf 131954482479182) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 954873077803106376) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 134154378182736) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 9298167911833444024360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 91268592222216) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 9002947957855609290808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 647183) (lf 864786796906020910) (lf 647183) (lf 647183)) (node (lf 4362543159) (lf 7896071250339426730030) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 129751902421006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549)) (node (node (lf 1261056277933637640) (lf 105558351306816) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 680003) (lf 7527172402059630149686) (lf 680003) (lf 680003)) (node (lf 6510321741) (lf 9002902903167637831702) (lf 6510321741) (lf 6510321741)) (lf 3326211)) (node (node (lf 31338833158153) (lf 1080987066810892384) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 8855392030659290234956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813)) (lf 3408201))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 7231952413996934955016) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007367613317292) (lf 8781587036667273412678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 149538950201356) (lf 864790095440904244) (lf 149538950201356) (lf 149538950201356)) (node (lf 106115288703145) (lf 963865983540903982) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441649815) (lf 127552879132686) (lf 119311441649815) (lf 119311441649815)) (lf 974963)) (node (node (lf 1351843) (lf 109956397858883) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8265105215404137693238) (lf 125908377215173) (lf 125908377215173)) (node (lf 15034212566) (lf 1507384) (lf 15034212566) (lf 15034212566)) (lf 3490073)) (node (node (lf 128105521160329) (lf 783718699374067752) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 1135039055815114830) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 130853024677926) (lf 16040911047) (lf 16040911047)) (lf 3342675))) (node (node (node (lf 598025) (lf 1008898686447255592) (lf 598025) (lf 598025)) (node (lf 6936804533563976614036) (lf 7822338316140471222316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9076689871766028861448) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 9076843038133824847960) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295408787) (lf 1008905283517022260) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 7379562419573154644020) (lf 4362575925) (lf 4362575925)) (node (lf 5973401685) (lf 101165002326036) (lf 5973401685) (lf 5973401685)) (lf 7986815033)) (node (node (lf 125906229502117) (lf 954875284275494988) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 8855355995265201438784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 59926403964965) (lf 7896026211044618059816) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 81372987424776) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 135252279214136) (lf 132506789159081) (lf 132506789159081)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 963862685006020648) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 118756383326216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 135255768875116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11610988683) (lf 94563235029036) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 8264952088618760306734) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237781) (lf 82472901722126) (lf 121510599237781) (lf 121510599237781)) (lf 7986913395)) (node (node (lf 3825393685) (lf 1008913531129298998) (lf 3825393685) (lf 3825393685)) (node (lf 1581121) (lf 8265105214304626065460) (lf 1581121) (lf 1581121)) (node (lf 761939) (lf 108861718052886) (lf 761939) (lf 761939)) (lf 3129454)) (node (node (lf 6715398561535624495238) (lf 1008922871206674499) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 1135017065582280776) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 130856380121176) (lf 7315693605) (lf 7315693605)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 7379481350381815316524) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 7969885260326791331908) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95667109314694) (lf 95668451000366) (lf 95667109314694) (lf 95667109314694)) (node (lf 466999) (lf 7527172397661583638574) (lf 466999) (lf 466999)) (node (lf 48934106488855) (lf 6125057700878335901710) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576213)) (node (node (lf 14765162636) (lf 963875879145439267) (lf 14765162636) (lf 14765162636)) (node (lf 1728707) (lf 8265042165009354391606) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 9002983967960930648086) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 10920724715757726105608) (lf 1135030259721961539) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614601) (lf 9298122895628379537484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 7969822192339821985828) (lf 7047274567) (lf 7047274567)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 774711505823563816) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593222676) (lf 8855256905078282829868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 8560117987306438590472) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 9002983994349209714758) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 900818886352986164) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 7896161322331974303790) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116164759) (lf 8781532962685419290638) (lf 135804116164759) (lf 135804116164759)) (lf 7986667575)) (node (node (lf 29140078370853) (lf 963880277192015939) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 9298167919530025418806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556802136) (lf 1769560) (lf 193520556802136) (lf 193520556802136)) (lf 3440927)) (node (node (lf 8560118005452542083208) (lf 9297942731852075089960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9298167937122211463254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 9076626837863919976486) (lf 15503777959) (lf 15503777959)) (lf 3473749))) (node (node (node (lf 92368171745412) (lf 1080956277062393896) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 1008900880974069804) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8560262102494514708488) (lf 14430134419) (lf 14430134419)) (lf 62129856913489)) (node (node (lf 117110136283269) (lf 1080962874132160564) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 8855301945472603127860) (lf 8389107765) (lf 8389107765)) (node (lf 729175) (lf 7674674278363839266836) (lf 729175) (lf 729175)) (lf 7852466233)) (node (node (lf 8412526037914533249156) (lf 1080976073842098252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1080969471202017344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 129755526299716) (lf 1876163) (lf 1876163)) (lf 3457325)) (node (node (lf 11068532857727317475340) (lf 864783492666884136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 8707529810309797806088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110232232) (lf 127556503011396) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 7896161319033439420456) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 134149546344456) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630956) (lf 7674728341350577111096) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472325) (lf 1080958476085649452) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 90169483231246) (lf 134705007206597) (lf 134705007206597)) (lf 16443662547)) (node (node (lf 5973155863) (lf 1135007172595253302) (lf 5973155863) (lf 5973155863)) (node (lf 21475369020) (lf 9298167918430513791028) (lf 21475369020) (lf 21475369020)) (node (lf 1810643) (lf 7305739397988488773654) (lf 1810643) (lf 1810643)) (lf 16980385985)) (node (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9298122893429356281928) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 134156257230956) (lf 15906709733) (lf 15906709733)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 7895990184446622285868) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 108860778528776) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 8560226106682844512324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11678113926) (lf 963865988708352046) (lf 11678113926) (lf 11678113926)) (node (lf 3825639465) (lf 8855337970971087274030) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419557713788998) (lf 8781388847497343172622) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 139104664461493)) (node (node (lf 19193315342) (lf 1008913531800387648) (lf 19193315342) (lf 19193315342)) (node (lf 46734412128261) (lf 8265060179407863906358) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843421) (lf 1343524) (lf 1843421) (lf 1843421)) (lf 3375377)) (node (node (lf 101716168335525) (lf 1135039060579942512) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311039013061) (lf 963886874261880910) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 8707908128071660404772) (lf 7986798663) (lf 7986798663)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 8265006130714777223212) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 7674728314962298044424) (lf 123159329734856) (lf 123159329734856)) (node (lf 110620845065368920025317422) (lf 9076897071433748742214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 918841538447507508) (lf 14161207443) (lf 14161207443)) (node (lf 172627352502314) (lf 8855401021365870575662) (lf 172627352502314) (lf 172627352502314)) (node (lf 8191327264458147414166) (lf 8781587005880947834894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805928259766)) (node (node (lf 88255274378863047984037892) (lf 1080973874818842696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 15101321433) (lf 1998964) (lf 15101321433) (lf 15101321433)) (lf 3178789)) (node (node (lf 3154485291) (lf 810740297138339880) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 6051171642093026263048) (lf 5302231115) (lf 5302231115)) (node (lf 7584161833) (lf 8707908129171172032550) (lf 7584161833) (lf 7584161833)) (lf 3408215))) (node (node (node (lf 109962438189188) (lf 783720904101576748) (lf 109962438189188) (lf 109962438189188)) (node (lf 65424633159703) (lf 9298113870836938735660) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 9076842994153359736840) (lf 64327135043605) (lf 64327135043605)) (lf 1657386792527921232)) (node (node (lf 188423) (lf 900827140072210486) (lf 188423) (lf 188423)) (node (lf 1581245) (lf 8265042163909842763828) (lf 1581245) (lf 1581245)) (node (lf 729173) (lf 101165136543766) (lf 729173) (lf 729173)) (lf 2072701)) (node (node (lf 88859811120685952419553314) (lf 117653516173347) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 127556637229126) (lf 1892547) (lf 1892547)) (lf 3375413)) (node (node (lf 130303739125925) (lf 8855301938875533361192) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 6789077433839769534472) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 134153707094086) (lf 16040960235) (lf 16040960235)) (lf 3539297))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 8855337967672552390696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 90169080578056) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 135253889826896) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11476787339) (lf 878301994438541356) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 9298167914032467279916) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 118756651761676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 132507192074449)) (node (node (lf 118209782145159) (lf 107214598160438) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548461) (lf 963869282075787316) (lf 1548461) (lf 1548461)) (node (lf 123709622509781) (lf 130851950936086) (lf 123709622509781) (lf 123709622509781)) (lf 14020088509751603462204)) (node (node (lf 96218610196615) (lf 123158389325902) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 8265060189303468556360) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 127557308317776) (lf 1990851) (lf 1990851)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8855401018067335692328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322785372643846045710) (lf 7969732104954111623176) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057873069) (lf 7969930289725995352120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122891) (lf 810743601377476654) (lf 122891) (lf 122891)) (node (lf 1515577) (lf 7527136368864564609070) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 114358739402766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007157)) (node (node (lf 1261038683465875464) (lf 918841539252813888) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 565315) (lf 7896071254737473241142) (lf 565315) (lf 565315)) (node (lf 122060556353738) (lf 7674737329858134196246) (lf 122060556353738) (lf 122060556353738)) (lf 16107962560)) (node (node (lf 31338833174537) (lf 1080981571400237142) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1008918473160114252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 130851011411976) (lf 6510223437) (lf 6510223437)) (node (lf 8855504637150434525356) (lf 7969930297422576746566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435924489) (lf 1080959575597277230) (lf 5435924489) (lf 5435924489)) (node (lf 106115288719541) (lf 8855355985369596788782) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 108861181181966) (lf 122610110881991) (lf 122610110881991)) (lf 1103514964915290292)) (node (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 1080963973643878454) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810637) (lf 101166210285606) (lf 1810637) (lf 1810637)) (lf 3375385)) (node (node (lf 128104447402121) (lf 8264916056523206393896) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 1135024762163740750) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 118758396592166) (lf 15638257863) (lf 15638257863)) (lf 3178833))) (node (node (node (lf 1122313) (lf 954855490918711336) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 8855337969871575646252) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 8781713142954398154832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704687637) (lf 954862082686738484) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 819754093462863924) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 7674521155976508391444) (lf 1777753) (lf 1777753)) (lf 7986913369)) (node (node (lf 125905692598437) (lf 112155421147203) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 918839882334961728) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101272273) (lf 129754720993336) (lf 15101272273) (lf 15101272273)) (lf 3326245)) (node (node (lf 15772016811) (lf 9297969753449839362088) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9076437670186895654920) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388489) (lf 127555697705016) (lf 132506789388489) (lf 132506789388489)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 8265060171711282511912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722662989) (lf 130857453863016) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 7527082325669036064814) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 118756651761676) (lf 134704470319301) (lf 134704470319301)) (lf 16175177937)) (node (node (lf 963870385950048390) (lf 963877534855512118) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 123159866687700) (lf 7969732112650693017622) (lf 123159866687700) (lf 123159866687700)) (lf 1139544861982818492)) (node (node (lf 100617059360903) (lf 138546787237955) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 963880277192065096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 135253889826896) (lf 7047258149) (lf 7047258149)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 6641611587432091074604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 6789149491433807593480) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 8560262128882793775160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 8265006131814288850990) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 130851414065166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8389566517)) (node (node (lf 1261056277933621256) (lf 107215269249088) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1614019) (lf 900819986267308086) (lf 1614019) (lf 1614019)) (node (lf 8389402717) (lf 7969930271034297679894) (lf 8389402717) (lf 8389402717)) (lf 3350935)) (node (node (lf 57728185999397) (lf 1080987063388209219) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 118758262374436) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 819749695416352812) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 7305739390291907379208) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 9076734941847163109446) (lf 1957999) (lf 1957999))) (node (node (lf 149538950201352) (lf 878307492533633076) (lf 149538950201352) (lf 149538950201352)) (node (lf 864792845495992488) (lf 1008901980485697582) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415255) (lf 130851414065166) (lf 135804250415255) (lf 135804250415255)) (lf 974951)) (node (node (lf 1368227) (lf 109964249645128) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 8855401025763917086774) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1605700) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 828755251310133384) (lf 7822203205952626606120) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443769540) (lf 9298122900026426048596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 4899282953) (lf 1008898681950724136) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424759972) (lf 8855355984270085161004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 7969930263337716285448) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 9076897081329353392216) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1008905279020490804) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 864790089736650804) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 129752305074196) (lf 6510288983) (lf 6510288983)) (lf 7986683961)) (node (node (lf 6641602578041397330052) (lf 963882476215304259) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 954868679756595264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892581) (lf 114362363281476) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 59926403915789) (lf 8264961092519480180776) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 6789068426640514777096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 108864805060676) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1360112928808026126) (lf 1008898681950814248) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 135255903092846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758472331) (lf 954870334929666092) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418967) (lf 7379517380278345973806) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771141) (lf 7305586271203111387150) (lf 134704738771141) (lf 134704738771141)) (lf 7986896979)) (node (node (lf 5972877333) (lf 1080963977066709046) (lf 5972877333) (lf 5972877333)) (node (lf 175926223011896) (lf 8855401024664405458996) (lf 175926223011896) (lf 175926223011896)) (node (lf 761931) (lf 118757322850326) (lf 761931) (lf 761931)) (lf 25636552814)) (node (node (lf 8486322024707362447522) (lf 1080980466318344259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 134154915053656) (lf 7852564549) (lf 7852564549)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 92487031301390908245950482) (lf 7527055302971760164908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 8707610875103090622472) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 8560181070686570725444) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597698182) (lf 95662746656814) (lf 9597698182) (lf 9597698182)) (node (lf 4362543157) (lf 900815588220796974) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 90169483231246) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576181)) (node (node (lf 14765490324) (lf 963875879145463872) (lf 14765490324) (lf 14765490324)) (node (lf 1613893) (lf 8855337975369133785142) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 9076843001849941131286) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 10920940896786378440740) (lf 1135030264486920288) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107668906183) (lf 8855446073854818779212) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 8560118002699601379364) (lf 7047274535) (lf 7047274535)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 7379562415175108132908) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 9002839845076273135624) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 9076770970644182138950) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 900827139937992756) (lf 12013707411) (lf 12013707411)) (node (lf 105565532881064) (lf 8855392014166615818286) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804653068487) (lf 7969885230639977381902) (lf 135804653068487) (lf 135804653068487)) (lf 135805995245751)) (node (node (lf 29140078338053) (lf 963880284506996808) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 9298239977124063477814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556802128) (lf 1900648) (lf 193520556802128) (lf 193520556802128)) (lf 3473695)) (node (node (lf 1044936279962468488) (lf 6715425583125804515368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443769480) (lf 9298239994716249522262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8560181054193896308774) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 109960357789828) (lf 1134999476013858856) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 1080958476085739564) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 8707836055084459556872) (lf 16309182611) (lf 16309182611)) (lf 62129722695761)) (node (node (lf 954862087049461892) (lf 1135006073083625524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 6510288981) (lf 7969822183543728963604) (lf 6510288981) (lf 6510288981)) (lf 7047159865)) (node (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1135012667535769664) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 135253084520516) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 11068532865973856059404) (lf 7822284270745919422504) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 82472499068936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 114362497499206) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 8265096200508301541416) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 6125057697579801018376) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630434348) (lf 8560172056890246201400) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112711552835717) (lf 1080971124496269356) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1163278) (lf 121510330671253) (lf 121510330671253)) (lf 16443662515)) (node (node (lf 3825377289) (lf 1135007169977540662) (lf 3825377289) (lf 3825377289)) (node (lf 21475369016) (lf 9298239976024551850036) (lf 21475369016) (lf 21475369016)) (node (lf 1810635) (lf 7674674279463350894614) (lf 1810635) (lf 1810635)) (lf 16175079617)) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 9298167929425630068808) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 135255903092846) (lf 16443580645) (lf 16443580645)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 9297942734051098345516) (lf 12282388627) (lf 12282388627)) (node (lf 7583965263) (lf 114358336749576) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 8707800059272789360708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95667109314694) (lf 963865983540813870) (lf 95667109314694) (lf 95667109314694)) (node (lf 466997) (lf 9298059828740921819182) (lf 466997) (lf 466997)) (node (lf 12618104419557713788950) (lf 91268994875406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 139104664330421)) (node (node (lf 19193315342) (lf 1080969474624847936) (lf 19193315342) (lf 19193315342)) (node (lf 55530505150469) (lf 8855355989767643299894) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832804045) (lf 101166076067876) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 92919941079177) (lf 7379472340983537303592) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 1080980466318344270) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 101166210285606) (lf 7986798631) (lf 7986798631)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 864783498371137576) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 7527172396562072010796) (lf 103916265447589) (lf 103916265447589)) (node (lf 131955422757064) (lf 7969876220142187741192) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 8560262142076933308496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 945853788350218387) (lf 98961281417251) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564861) (lf 9298122879135705120814) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 9076770939857856561166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805928128694)) (node (node (lf 88255274414891845003001860) (lf 1135017068199903304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 7896107289032050409536) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321425) (lf 2015350) (lf 15101321425) (lf 15101321425)) (lf 3195173)) (node (node (lf 11745468587) (lf 7822230227550390878248) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 6124958618387998687240) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 107764488110136) (lf 7047028777) (lf 7047028777)) (lf 3424599))) (node (node (node (lf 1138699) (lf 878297596391964716) (lf 1138699) (lf 1138699)) (node (lf 11437512781245968695334) (lf 8265105209906579554348) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 102762974726248130400632900) (lf 9003074032256896827400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107241)) (node (node (lf 450583) (lf 918841538581725238) (lf 450583) (lf 450583)) (node (lf 16980123837) (lf 8855337974269622157364) (lf 16980123837) (lf 16980123837)) (node (lf 6510288969) (lf 108861718052886) (lf 6510288969) (lf 6510288969)) (lf 1711436585663037532)) (node (node (lf 88859811084653856798556166) (lf 117653516173379) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 129755660517446) (lf 1892515) (lf 1892515)) (lf 3391797)) (node (node (lf 130303739125901) (lf 7527172394363048755240) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 7305586267904576503816) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 118761215164496) (lf 15906726059) (lf 15906726059)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p26274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e4607982709c0b020405a46e18102028a36fc6df0af61b82338ce031c0a19c47004f8f8c821c827c6c0ed1ef93e2e1878f069f1314f42b44f8785ce08227c2c32f0a6e14e41ad478b90a20b743cd878a9f070a044258785905a1e127c0c32f0ae611dc1ad854301da12a27bfc32f0b560d6c2a184a3026d3df62a181369ef70c3c3324f7988de1a927bbc081016d3dd60a881e1004109e613c81809ee70c3c1924f718b820d8619483609edf08e41754f6d829e173c2c540dd81ba131423c4f6b8386173c02a81988f8f1e943e34845908a211c3e74f6983be089a7b3c47f1ecb20f43e9c82d0fa53d8e3728d8c9073170c2f8482b856a0b0c590473190721cc43f985548e671ccc4154f6185e21c02419c52f0dfd0d0619383408f4b20cc3d24f5f9a7a355c0d28d4482bb05140ae4f5d80a601da7adc2f50e013d662e185ee9eaf077c04380b49eab0f7429683f287f30fe42aa4f538a7e0d1c2094f5181fe05027a7c0b302853d3635d86b50b153d2e17b86190e093d262ab83f9863a0fd63fc87fb0f2d01f61fa851707f101ee03e800500f53d1e02083549e8b005c00880b69e8718041f44f41810a0ff40514f3f8aae3cf638a8f3b9d0a1fc279cc7f50e9720b43a54f378b420d4a79ac14f051e07140cd449d8936143a247c48f093a149a799c5c903350876043821d01693cc612082ea9e5f08e414e4f2d808203da795c2f106393ca623685269e4f077c1034f258b5e010c1ab47a18fde1e823afc8350ebd3c8e2e38f208ecf035c175472f8e5e1d9a77bc089016d1d4677b875086df0cc41b74f2186620dc278fc5cd0baa08a278ac3311e291ce63ad85570e721ff2786cf0d0ea13c76327822c9e37109c78cc7350ead3aae00b81088f873aac3e14f178bfa198a78ac5d506e106760a7819c9e2703540844f1188aa15a2787c53d1ce93c3642387f09e1703c407680209e1316043614f0783be08b2782c53f094d3c0e2e8837586620dd2780cef90aad3bfe19885d506e93bf60a785d503393bee29c845508251f0642387c08e8b205c3a2480f904a203a3cfc8350f3d1f6e42387da8e6b1cd43e1477390761dca77cce9b0fe53bde42388368fc31fec3f047df8e661f7a73bc54710170bf409c47798f421fbc3b2473b85f63b5239bc5471ced1bae2a4873a8cd71e7c41a880a8437116422a842b0e6e1bac335821a8e770c2c09c421b97262af4057865b0e2a2114426873b0e6a1e3c41b87790f8610a428b821b16c6086416c831c84371c745d08ef515fe0be47418325140e0b1c59b817b04353bd635782f50e053bce17e83249de33bb42fe86449daf3ba433c4d9b8d3a149a3acc5cb0cc51bde0ef82288de717142f746eb8eb21c7439b845908aa159c6aa86f31d061bac6ab86f71aba1b9c6af85c50bde15cc37a86dd0596353237bc59f0d8615ec2f746eb8de21bac37b8d5d1abe353434d82cb0d861c462b786dc8de7159c6aa87590e3a116422a855f0a7210ac2fa8d570de21bac37b8d5d1abe353434d83230e221bcc09c81370d8a0ff424985268e2335542fa8d570de2357476b86f71a9a04dc13387108de704dc07984fd173117de2fb86f10de6358a2fbcd650dea36422fac5f50ade17da6b5cd6b1b2e1bdc6cd47118caa35546ad8eed1dde1b0c6ae86e70de21c42777c57b0b02198a776c56f0ae2198a775c5cb0db91c4632a87110cf63ba6422884710353b9e0358c0a903b1cd440e4ee58e76211438a4ee38e263b6674288368e2319543884ed185f60c923acc4590e461cdc22a855f0a7210ac76c87591cee0c2c09c8a67011e0bbc18e87950e6a1d0476880cc8eb310ac75f8e77061604e409b8edd1db6023c1fe80970812149c387869d0926036423c8759004139f61778e7c8eb31d6405280cd0e821cd43ca8ebb85860c7a3accebb14c20bbc3ac831d031e041c3c7873b108a1c4c38a86cb0c9e3b861528edf85d208c275dce7d05de3aec7474edd813a04e276dc15102a60baa76cc7ff16c53b4e769831a9daf2e4c50085dd1aae167c2fb4ed583be0832769ce790e2939f632a8e7c9da302b45c94ecf87ca149a766c3090c821c3a765c059016d3b2675a831a9d8f1cd43a080cc9d8b0b446a64ec382c60c041034ec185e20bbc534477f90761dfa75fc333066a149a75ec4eb08d2120a75dc0ad14c13ae611c8eb783be0c041754eb59d361e42759c139026a0c0c07b4eb18b3e17ba757c5ab06b132ce3ae876990661da239bc45908aa32cc39b866b062202f43accb2f055f1b4c15787131cf20c7a335c0bb0cd202f455b80ab0cae32ba334c6690af219aa39bcb93015a050c3ac8737109e1c54389865b0da62af41888b3699673abc5b18b93061a0c3c59b80bb157a196c05686d3195e32cc2e5866a9d5f1ffc18780bb017a2adc756c0ab193d1ffe5ad80bd815a3a3a05dc0bb001e02f23ccc7390f311ca639487ff0ad93aae40f884c9d531c5410c884d1d4f207c3bc4ea58cae1c52751c6550e293a8618787228eef211c3bb4e9f81aa008274ec46d09513a6e41d88389d33014405b4e97863a3a560a18e938f1e3a4642387509d1f1954746c7151d17050c744c84f1d0f1fec3ac4e85908e2112741c2cd1d030be41924e7f8602082273ec7151cf70c7473cc845108e1e3a73bc0a11ceb0c1c09c4e738876155a738c3e30821) (q (ReplayFast.packedGroup 6 0x1a7e34f8244a02b16bc0219014a08f00fc2d6826b02e9411601e8354a08716bc021835aa08302147a1503f8b0215c4363503d80860d62813c3eb204d131e26384c10a4d1fb624c8f46877f16841df87ec9973010465c47ed807a1fb281dc3f70f7a1f2a81cc1cb0b4640de1318174a06b166c1a0503387c6181a818c239053d40be0cf85f4a05b17540cc420184be0802815c05500e940a61868e82a04f0d0433585e0a04b1f4c3e650238b5a05d2810c23906220a7a80fc51b09bd40762b78f20a037168c0b95019861e3a0a80bc26302650806100816e9b77170c6dd43438b3605743bc8342a02b3f6c0cc8175044605ca809c5af02e940462d781729feb014c03a4fed80ae3fb220dc3030a8e04da20ac4150a3e106a24ac4951fe93f0617581ff0bfe3f02807c555201b1dec3f9500b847209b2804c1e70b15401e251835a9f83020c0f44fa99dda20e233fc5c30b3a19fc2f84f818a8e3aba7acc59d0be13d5607f8b429dc317341ba45978b2e0d0a76ec5a106ad3abe17e81369b771a142f74dab847e037a3fdc7fb1b5535ae2918568997b1d6c28c4cb989463aba423c3e5011920ee1888ee0905b0ba415245b58b6a0d82411c58d0bc1207e2d38356902f1a142fa4803900632e42108dba90133bb47ac48079dde3fea402c53d0269200e20f841d19791fee6d881a91b4116ee2e7819882ff16ec0bf47f985ee3ea23f7c0091f0117de2fb8d6a8fdb0cbc80347eb865e3f0213ec04f04f90a8e19482a28fd310bc7aa479b8a8e3b720adc14502b505860a2816082bf05140af4345864e0d120c1c14703050d8e194836282fb051c0be475b8f361d6a3a7c79b0e9d1d0e3cd87428f131fec3c447d78ff61fe23dfc7fb0fad1ece3fd87be8f1b1fec3d9474d8ff61d32396c78d0e590f863f783e080071fbc00147bd903e1ef23d8c81f0f611dc640f87708e83207c3a047af905a1eba3c0c82d0f011a6641d86988ef720ec3bd42dd90760b723ddc83b0f751ede42387b68e57205c3954237902e08da34cc8230d3115b6404856c8fcf201c2b647e5900a15b23f1c8030ad914663f685188f9b1f9c28c47cb8fd214623dbc7e30a311e263f585188ef71f9428c446b8f9a11aa395c7cb08d50f863db83e085bb1e2416e42378ef608da001c72b00051cb639680029f8b1c242d28fc49f6b141c7da4fbb86623eea06ec33501b93dc60278f709e870ccc7a14f47865e3d1a768c30f1da13cde1978f36843b016c10e41e982a207a20ccc14f0331065e0a7819687d30ccc1f44177829a05da0bac14d02e905c60a6817082e705340b94195829e06521aac32f06a90d6e197835a86e70cc41b9424582a6091223cc33508f105be0a6816e86af0cbc1ab4353865e0d4a409c5d110253cd602f8f349dfb018c77e4f25865e3c92766c5451d99401e2038356a00b0ba4173829c842311b426d420b84160b8c1085003875e3c82800c05706e93ffe2e88f209f9b17347904f6b8bfa190a75cc5a71f99088e1888eb88337070c02a814f1ed6173c10f822303363ff614182ea9ff7172c36d4ff980ea001c05c4ff785220b527f9c14f0522174c0cb464d8a8e19327d8c5d11f613e863f987d190761f4277fc0631dfd127e24f8fa086870c9c1a14181828e06020bfc1471fe608540bf4fdd80ba0dd226bc4d71fb91dbe3b7856d0f1a20227fac48d0a4d20d602e8f7690270cc403084d906e5200632e856d102620d440048258a7e12a21b8c33100ae0dc240ac82510293f3e2d084991f9d1e1e423878705b93f5e2e38fd69fe716ec21183609fe300cc03b4fef8d361b727f6c3310b8e0eec1b84feb8936144a799c14f1e6512be0198074895712ac28e84ae84f3013c13c4fe981ee150c4054359865e0d627f3c54302693f962cf8fe38b8a17c27f0c2fd02653f7e17482269fa30b8c1134fcd865e00f47ef47a984ce126c363476d84c2096417542799f9a1db413c4205840a191213cc14704f10a1614282ea84fb0ca413e82a31fa21db63b687a89fbf103c1ab440d881a10042934fd78b423f5a7eec4d10a4d3f6e0a7819a9fb316842f942798b7e09e27ebc3ad0bdd3f56193802706853f3e1978fce89c7138c321470b83ce0baa250c4a10e161b027e9c1470b7e09f40c04fcf80823f3a7e8c1470b82060279ac5c91e693f3e1e0835882ff1ea43b6817e9f9b0ca42de84b306c53f2e00280150b56125c1ac47a78f3e1e9a7e4c49b04ce03da3b6c7ef0ed93f1e29184108993132426285269f8b1914271c5810d811386270852109c53c560318f149f8711b426f4fc18d3616ac2c54eaf865e3aba151c5bd09760d8a150c2a105ca0a8a7dfc009000a04227dec00502150db6198836c9f7701741b84fb98e263ede74481409f6b14dc7d9c54b0ad13ec6265836c8d9311543644faf877e16842f74111806201d400780a2821b0444008810c9a873ebc7d88d43035a35927d8c1b1036634fa7d7cc17181a06bc6034fad829a00ec0b746c98a6e14342b446c58d9215cc362464d802e025c75946498c9a15c43244fab88aa14e420d4fa98a6a024c7a5861903ee3e9e41f8775903e1dd27d2c13501aa3aca7d1c299052607427d0c4910a4d3e7e34d86c29f3b1a6c2d586c29f3714ec3914287851a0a1c1754f9986220a6a7cbc0d502153e5621f845108922e9a7c9c0d501ed) (ReplayFast.packedGroup 6 0x32128d8c23d05d546be0558142a3270c048c951ad815602b456751ab9d263d428d4c07507a5469e01e835aa34b10fc8d051a3811e03428d0c547027210246a9519f9816466c6a2519d88c2354a800c3d920020f3a8cdc055032946660508bb6a32f0d1c2085195815a050a8c9c2092323095c175518f8c2635628c6c0f3027545ae2a1916aa317024c8c4c43307ed11be23784a4a30f078c81951859d22050a8c1c0ad1d2d460618380a1041945fe18380a11da945f617890d71087210c3cc831c9f630c0c7d8517b8a4a1042874c61121d145e60ef8e7ea2ef0b0418f5175860604da8b9c30102da453e0ef8208a28f024c88b50a58cbe19842c54f71889e3dc2326c0070c9913462d584d086c316648a34047808e0d8216dc2bd05b540d618090a4868700bc1a1472b865a1caa235c32d08d508de0a5823687c30cac1f04597805e40d2016c02d0b2d421e0298f968e0f0bdc3834fb18a86421a100c03b04010a8e1988fb0809b0134151469f8b52453a12ec25d0d3d401e2d59006a023010c808517186161c3c31d86290a4e11cc2c542519d223a1438981410d9603e426f41f184a207c28b7cf251d72081a8b6c139224e028a8b5c137027202047855169831601440e9516781e204ea8b2c84322c71e647955161830a3e628afc6d121f23aea883c2ef062d13461a98547220d0dce2e884d106e54576028822aa2b7062433086f6819f050c82980cea2b304040a051578aaa3cee79d8712a0bf0c4482f451987ba14c428c51558a2a1b443f0c7e10e25427e114822d0102427a8a9c2f1211132662598c98a2a3151c09c514f8076080c0bb440b87fe102c2934f1b9e3604fa34fc0d70d3d401e0209006a29b2f8466681ab197d452e65b8cbf03462f828a4c4cb0dbd138e2d284e2a28f093c0af479f8f3e450a8a2c0051e4105fe027817e82bb00bc2cd815ca28716341a04f019e021c128a0c03b0b52080c0b94cb3996605721b0c37f06c13a4e749831aa05b018c816513fa0ea3a247a850cb8b9217c20e2c5c903893c2678486449ce739cc86587f0838b07142f85121807e448289ec1c10be144ee2e78662a2731a042e58f1686c7011c1b151378bfa3db289ac32f06620f52899c16b040d44c61e385eea25f0a3c7df512d8b920662895c101027d40562ea8063202918c631286310b1544a60a8814f044d449e37580391b79442622b86350a8a11b42848347221212947388f4ca24b1384272846d0a25448e2368509094d4486135822ea23f0794116511d865e0ccc20846238c5e188c2c5511b8d6e1af42c55119a0ea3cec2aa511780d60342754c1dd015e3aa288ac57b0ade1b1a889c3d907a2171c1ba4ea98cb63aa2888c0ad087a050c887cf0d0ab144362ac80cd22171d0c3fe51098bc60d941e751078b5632e41ac9105813a04ea881c5250a46137a16cc14303f33c342aa41f583f20b640fa51019c7a31c41bf8e48a1ff0de41c88c4ea1f70614115509b830a0b5a6dec54921f536a66158dbd035636a2117c5ad02ed08ae11782e704553d2e296909b1e9543f631a84108f131e2438250a1a00a08a2840c71321020ae485050fb861604da16dc6af05ee184c380883d107e1e043ba82daa1f339e43894b9b8d5e1ac45cd50f78ba6065a87ac52f1de91fe60ee87f8a1e711d406f50f183ba439a877c5dd141143b602d8194a1d70bcc0aa82bd04a943a629a8704a1cf1b4c11a878b0e2543960c3818f05a5438e37c90810e253c760528f1ca1c316a40b850df861a3bca7bec2fd1ef90b6e0aa81f304a30b6c1284f5b8d5e3d6a86ec17121b716b42d4870ea1b3177470447078c3214d438350d78a6a3d2a86ac0e109010fde1ee83f6a1a7063c7cc50d180061f9a313c6330c4e162a3f0c7e1097d433e1658324908b11a427586d10906211438950cd9d0a42ca865ce851d4543260b1826ca18f08e413850c58a46105a861c5a706b11e263c48840a1831b2c07c82a0a0ef41dc3c750bf9d6a1c1285ec525082d42ee1ee83f084ff05e413f50ab85ea42aa85cc5ab06ad42de29e813688e308fc23880dea16b068c6e448318f3220c2859c6d10e2542c641b8ef4a15f081c856c5a902e942ae1298781107a1c0a854c5dd0cf9429e0b190a50e120822852c16304dd428e23684dca1431ac437c4b338da21b4c599509f80b6008284ec6571dad2bee35686af15f5426e42087d70aa1420e369908320e942662998ef4a12f1b4c140509580c23c4a76bced70e293a2e7458712a12717441b650918f861092847c65b0e29423638a87c30851422e13982e904113e1e7c38324a11314cc3568702a10f03cc09b50859db21c0a841c6f921031ccc42547d38fa611fa83fc30f045941f6070907b8a7a3aba83cc6d50e2541de74290758da61c4a839c52109493b8e3698ee31de941c62e481968fc31f84427506f8ba20dc23d9c7b3108141b641e87330df541ae1f48526a0d3169436185810c85419e1868e81858e3a02832c49b0d89418e01f816ea0c303e4365829ea0bf0614113505d8e6a109a82dc5a302e1416629e880aa0af14f409c505580c20dba829c7410ead41461888ffd0461413e01a81729d3f016474f44878f6e1f3c2434f71887e11247b8504d80ba3f322cbc47d0b2d412e01d8172a0931e3c18e4f7186821e9c7b8503d8b5e40f281cc03f2071))) (q (q (ReplayFast.packedGroup 6 0x5ec180854902b63ee4387415b8e6e0acc0bd86bd0d7e3b0c31b920d01360d6c761816302f618dc337819f0dfa07ac1238d591a7a353c2ca815b0ec2203c2b5861d07da17e46a986891ab540d61338dbca02f112484e4ec382f63b0c7dcc63705670acc3934ec39d8605ec1808db18a9236f4133870e9b431b4c6af4c21984236c485a8c42984330840d581b11b4132ae90c8caa9f6f06946a34f9580a201541134ec3856637ae6a682c319570b144fd4821955e02ac8f842b3860205ec15982cd064a0b3418082e505ce429a159c17b056620841878eb704b236f2410c82105660b1c9274821856632ac0bd83011dce3b0c6f587091a7600cc90a88209d873b9c6f5816b0062082a6f5c2b3058e487c03a4d3b8602095c9254c21984206946164cab86420ace76882b2953f15f42c1866293a73a2c3698e8e90430c040b58820868736fc10a8dea85670acc1a190671a750fbe36580f91f710d0e38d817a856705ec159871b248506762e292410db905ee919817b033a0c3c1888b290da647ac745420f8da23a2a0cec725033a0c840bd419d8e4205ec18683ef1dfa0b9c172830103d6083c0cf8163206a082413686390b4a401c345868f03b201544e9819d0af646b43608cab194a32746538ca308f60e0c1a143ef82f60b9c1808721041e058c104868b03a1083e390817b061a0b947618a9f015646bc3ab8741247e27bc173830100d6033c064808f041a083c8c6863906b62cf41f78c3b198a01448764ec3847647ec159c2b31a99274e0288ec282f705ec11189d3246624f40bd8f9523a205ec91989d31652077c11680a504751f8623487e09f2b274c9198b83017a2dca7abcfb70e29274e4e98f57029e05ec0ef8301248e3e542be85cf23de427c80b82069f2b274c0bd81df24620b1c1668f57237a3f6c8e3801523a211848da8f951aa543b61808c8121d949463688b4c9d1f2d4c5a291c11d1d44ce1be8c64a1db44cc03a4f5793a605ec37b872103be1a048c949d39da205ea0cac239053505ee0bd8f570e4a0b34163919b032a43b402f8ead13a5493e89f89eea49b01b4282812c9eaf3d5c392524b83fa0baa7abc17b058e0b347ab921fa496487c92780511d59492e029805924953d5e18082c7059a49349289253040e082c7ab9255243f487c54f5255a33e327c33f8f5f23f5494e7028c812495274e4e98a9f00d603fc5fb5251859a0b1c926816b00ea493e773921f13dd49367df810900ea005c05a924b9dce47ec64f5247860203bc04d8132a43701d464080330265467e6a28c9f042a356a640c03100e92f865f08c81018e33225eccbe117b2030c61f4c9380a6042211dc6d31d1505ee9198301064a2abc0bd919f0476062c923423ba33e058c0bd8301064a2abc11d81d90b92492c0ce423b86020c94594919f02c605ec55780551d8602ac07f8c93047604228cfc17b06020c9455789fb1a9a467c11c921b053e174c0cc924b80b63ab290dcd4d233e08e402f81990b92355c0d9921aa33f05e40cb919f0b9206cc6ab417b86020c945578939127a05ec0b181d124962ca411c829d206a171434d859f23e6162a925c2b51a9949260188076a48f3b0c756417b86020c944fd817b1a9a351459481a704720a6c90dd21b181534ee69d8a9ea48b11e42934d3ba46e2d4a604cc09035a069c69d4c0998120684603524393a648dc51552418ae617c212dc25b05d53fe60288ff8a4370c04029807502d6486a91fc30102d603bc13648218062081a3a1c743104148f60ef82270dee029491dc64f1d1948e602a8fdaa3a345cc32f866123a148de32b91af246b3a2438a5233862a1c92918c301239a02841318206a45f3efc7fa51738c6645ca916c09b040d0a0607f8280a45701b4282812ea4530bc4913c31d244b1e3c74891aea31b150c8c652238d9603e41525221a1ee3bf40ca805f09c1487e07f8cfaa43b02b4067521b806609b290cc2c1055a27ba90bc06b181908ee11d80d504d948561748272a4270bc43815211814a43ea907c78f063d188636587128c3f46b48f8456b8c4215ac30f46e38b961b8a38bc6cb0c9e1c5a906c163041543e687c831aa41702ac0665199887e481a7cacf95233210cc5e4520988922ec2903d195240b02b47635203860a429a0b4c16904d948062ee8d56a3ff1e3c8fece91232947ee05589d2a3f33c5427051f786ce1382830c71320c205028fac15323a53c7638a8f1d0285431628d90c4a3e7078c17551bf85e246fc18e51cd81424732763cec70ead47c605d8c9e8e03182438051ef84763ada3d9d0d70f66462a8f6c0ef220947ae0568b72a3d30d1c891420f860218cc0b6820ea3cf0a7c02f8198a3cb1b0413851e381d603bc01051e18a7e465a8efc2c323bb3a4c8ac4f9186063e428c5c5350c32462a8edc01b016d47660358c18a3af0ba41719008a3ab09bc138803f02e51d363a68796935b26b44d8858aa3a708ec01051d186023adc76d823d0b15473e29f834722f612928aec05522b947362a3813aa397450413951c981d600828e3c229237a08b28e2cd871b5a06946a451c3826e46ec09c50099db6402417551c1815a2d1280dc03b203546fe3c88e9b22a546f602d8fdaa37700e405151b9827204dc01c86e082f705ec6a251b7815a329a8dacc851aa6030c64f4ec39eae381476151b3818e) (ReplayFast.packedGroup 6 0x69e12f919082f7069c0d98c29034a06c40bd41b3834e06cc0d4817a9853308c0d58da2834f069c61481a1035a05ea614cdd3034631520d3cdb71b4e069c61451b38b561b026e4cd532366302a6dfd2db1b7e37240d98c2ca5b74b6c62181a918714b6e0d581a71bcd483e748920ea5b3016402d8194a5af068469e51d386063b6c8e982eaa5ab15ec2b786c090870bc442192129d93454c1788ec8a5a7155c7868142a3cb3a4c0a14baf8a5e14b42958bae99e733c4620811f19e5471e8e391e4a5a3345c620811319e533c66f28c39024233c2967c50100da11341d14f1d9d0a3a440ef83111e394b362c385750d8d12fe25f8ef4a1c340448708fad08294b2e27a810102564562964c46d04a12f467d6906302652c761758283044d2c3e5878bd116392c3e3578b0ea58f150c09c52bf80b2042a916c4b5198d05960b2922c852f0a5c95f4be180a22f8405b52c5990a302c0608c9ea587001c00280b6a58300d403a52bf81b61a8c12252ab815e4aaa8d1d1a30dd5473618391cca2cf150c183809b22cd4af60d28c709e3302ac06744299e3210a2811c31120454aee515815515092c3e3568b0e948f03fc093c12702811dbe0aa8d3c82fb0bb41778a46828f051c3b7817ca57343b412952b785e21c1295ac6eb224e45b4370911ea56700f4370469b9fde1a6c6f552b19e0a49223c2d2b11ea10a063c28280a5631d543c286d305014abe29a8ef4a55b18e48c04281846a0aa414052ab8cb610a260fcc1f21654aa6003801701ed4a062a685269d7b047c75e51619b7a449c07b480f814a4a02124c311030a45841f7829c83e71dcc16e824903e5085e3a9875705ba3a9c119880f042d4a9e7768f6aa54b06f410351298032004c89452a386120baa950c16704154a7e10385fd0b52190a94ec019002602d25e8c6b117a14a6e18486410c3e3b3294cc185062248f294bc185252b0c4437b5293876a01da948c4770d494a3e12182eaa51b15fc2c28662a5173a447428f1ca5130bb483c50e98cd2333a867c30d219d0bd617a90e8a50f05340a781d088530f742198428a50b195456746d582061b52866d0cd0f1d09fe369827ea50710fc212527f9d223a140a18715014a49fa937ce9124dd44ae056912aa50303e4365864f107549fe327823084ff0aac11a87131d16439c42580a503b61e1413f8226a4fb0c3c867527b832220ea93cc191046149de25a81408d331b3434c88490e2549d634d91150db949ce0c2883aa4df1e3c88352638622061416592631d0e213c38987150d96193c85052638596050c0a080a501f2417c1749160a0f30ae418d4f8384520b8c19246d58daa3e0c83c52619ab23574784c5a51e1144862d49120a4a3077c76a8209247f00ec2d18174a24300d40ba50239d223a1483082e91e391d463a88ef4a027494c2928f529f4711b436584de9bd715bc36140438086404a4f7c009002201d230fc20d0412165e01d902282b7056c30f89ef060a165c11c83110a9236f417581e522da37ac16382671f6d37ae0ad89ef060a152430f8597062208e417581e522da36f4075870b1db6449c6f590671f463ede61787269f470c4411c8185053a458489087270e123e8c91f8691223937ae2cb90671bd535967db8d649d1f0cd419784a493a71b4c928459793de1bac2cb87270b2e49844f789d30c3e056c8938dbd0a920c146a682670e1e30bc340868f0dc208ac6a98c9f038632ae0628c0a93a7165c16a8caa8b2f27bc375861f13de1c6c187830502b6091c93182cd0a9236f4133826304b21c3c1758d5d1a7a07942cc916d13a60fac8d0840f089e353c01785970f461cbc0af926f1d1d44ee2fe913aa4e33ddc02e805107a548fe11c80212236172c91f526b845a08a402d8f769e0b003c00280a293a72f2405689d286a30c1435f85410e1d03d61a880f51e09499e4d88655130d498615a926aa49f0ddc2cb49ef8e4a419c4f78724a3831774930908893df499c16682f9249e27bc605921b00a2470464f524f859a493c937c0ff00d633ec9178c0a995732ac6a6526d8af617c2935c2c3165149a67898136a4cf498c392526585f23dca931c3031ee6187a930c4fd0d5a41b225fc515097d497e0688421019149760f28097108d496e04780e10275496632780a50455495e3a58754a4ab14242369253868e3c12925c05f0455490e0568e8aa48305440a78228a47f063c8698059045544a605b9128a46701447bb5231831208aa90fc46d0a1214fc1a384a4a43316742f892158af21912906c2b3045547ee34586e51aad47c629f8f28991b327c0628d5297c3001c03a49ef80d627ba5eccbd917c203040628c8ca3db151c18191eca3df1a6c38886c0a3d711b425684a90a123ae20b4c30301de05a28eace7923a30bbc18e47779d221ddc09e821701f205e414d412981c204a2095c7550e9604aa8e4cfb10606151c3cd864d239245d27dcce9b21113e9e86b8fa71f7141867488e8520c1471e13685ad04e146f62198445172143b60708dbc8fc313b43f050b584de16a48ea50a785ee42227dcc0930c3207d2093c7550e96049a761c0ab1d1530d682980c8985f151431a870e983f213c7439158901f05e414e476180b2042230ec2c50b2b01ac097456b80a201d210cc65704310ace2e986dc835f06bc6e4417b985e307c0d78c3482b7)) (q (ReplayFast.packedGroup 6 0x1b4c70c4d35897634d26cfc5491d7d351e11c82c7061a0a6a604cc091a8d360621e898c934f151c050841892d3111c2ab494f86660cbc87e42798a7a253c13c896908b61a1438c85690a964d64102899113561b446c78d9f08423a2a4b4c27922861c649ad4279a6ba09e24abc57d0aea17c213cc5830afa255c331853b129e15d4198801506660cbc19a801b0e3a17bc2f883d1033e07340e385270a964d6405b822b134e09e491b88b884f3450c1988969087e19547268e611cd209e46ed49a7934e457c4a14969887e195471549579b024d744ab8205132219542c1857d0cc615d432189790862399c4c8843126bd255e2c1857512ae1cdc322494fa6d225a49ae894e9b0308144de4969865e0cc49ae83ce929f450c4ae894f0caa160c2be86631b0225a46c553698e324da4198832f08b60f3a9b4d14326b5224644889750c32227a448c6110c2622429afc61113220f7432a80ad21194d6e1028962a4ef342c68151db8a9613727b4c30f1ed1450e8a192770702476c9ad914324ee0e1c8ed832f26d237d293bc32f23b60cc46f751dba2860dec1c9838d06ee0cc46fb935f1bf5450e19792772286476c9b4c37726bf15f42ba936aa3b749dc19791daa68b4d742315277866237e28edce0906fa37ca8a1cdff06f237ca88ecfa10901360e8a18389073e0e5471b4d7786f60e1c630498188121baa1f6c39318d1081629e935726ba0fb437e8d77223a160c2be85690cc6152c9ac8981040a357a4c0c3311aa10816198832f07a2160c2ba8d83131a260425984bb1b2a340c33990871b2604d410281369b07107c20e8d83195d44762c1857d06624d5c6c28d790ad2198c2a58d8b26b2363c25993449b0700548ed4d778ac6160c2be895d1b0235dc331894f0caa362a6c0c95d0b0615f41988663129e19546c04d778ac625a64a7841f083a3a321f6d35d07d9255e29c911c87db4d5c198832f07da255c1e786851ab5255e9ab856306620ccc19a853d0a4e152c38a895726b2213c3688e871b3249dc6c143ed86623544199832f066a0fb49af841d0a7a149c2a5935913021b446bb43ed8ac6354c199832f083a253c9b4860907da422c4b4536986620ccc19783350a7a149c2ae854b079e4d644c0868b26a71b4470a4563a6de0ccc19a935d26a615742b18526a6a70cc49b4936d26a515962b28526a6df4d7c198832f1ada0e049ab8d70a6db0ddc2be85750bde1a446a9536b8d2217ba9b4c38d06f235ea9b3c57d0aea17ba899c39722654d961c6837b18c9432611c830121914d8e0a4814b05b94d863568d96a6bf4d6c9aec55f0aca3afa9adc32f1add4d662be85870db54d5e2b1855d1d7d4c2621e896891e3056c4784ffd9ea223f22ffc2891ff917f62fe85ff04594c1e9849306a6ab0bf48b55353a6a636446c283831af5342e6858cff096e360a685c4b50966342a85cc4a7217212a29a9d3531b0e0e1c6bc535387320e046be53518a6e15a29a7c32505fe1c823f5c5d10fd54d362e68692a6972b1c32d8ba8a6931b4450a534793de03da81bc03f206d4d164d3865513014d0e1ee9024a6831b9470a533f8b8e075a99ec6d115394cee368890ea6733fc409b53378ade1b6a99ad03d08aa410a999c5ab1d394c7e297931ea66313dc997c52b0aa93c0617b86131e014cb6056843d25a54c9607f8f51055204aa2cbc1bf19010996132859690234c94408532b80a201da6a3cd3f1a8e068c6064161805e058295dd2bb16354ca6292851f09494c9e2a590a2a64b1e841a253238a061562990c53d02753a7629b85071d391b5611a86d49d2b3a5418f531f85e215548ab87f30ffa3a6c3cc931da4261ba418d531b86360fd42ac53198b8e0db298bc55907ea41e2819c62920654c5631d86bb0e1d1e2e0ee878b1d4913be2778554a25b016c8965309a6120e5c1c58deea5231e6418f51bd888e46f21b0c02b06c107162cf81c4a483090c94851718a9245c284fd241213d07c617981f08f130bc43c44f018a5e3c028fac30323c647d41394f3d9e7a1552975c331029e4baa989d1431ba64c4662f838f18e94c3e17b87029b8b30fc0d18dc4a61b02ac16c4c299852155a985cf050271369e2078da69bb306c40d18dd8a61337d41bf8dfaa5db450c62f92ed18e94c1e6218c3b06fa30f279dcf3b0aad4c1617282df04dd4c0e2ac930187ea0c7a97fc0170012028a977c14d25dd4bf62a4870ea31b0c0c8c652fb9aae06c469e52f980da04b297bcc0b1aae06ac6a246b9847a1ae297ac3971c754bce31b8350a5e3478c09b5143a28639041bf8e50a5df054410452ed86fa319a8a1c38b072e38d2561c52d0a562da2411c52d0a562b0a335c8230cd6450a975c5d50c614ba62a486eb010245b2973c59f0b4609ba972c52b223103be0778354a5c716841ac4db1860a36c2970c267185d2dee297852b16f54b7e27c84f1179d1efe3df8796a5bb0c341878efc92db14b4295896ca5b70c1488d870e81df0c0c077803d0265469e6d78dc7034631028c8c545082109c618191f504e209bc0a691e2a117151c208504f829a422a0fcc5a9209d04fe0fc813e9ef33c948c846b98d723de28c8c4a704d61292845c14f039d374e7238e5f071631ba6dbc3012115369e2d391a69b4700cc1394cab80ae00d403c4c299e1a050212fcc9f1956354a0d9c1f90281) (ReplayFast.packedGroup 6 0x332197c2c71e5d085618786f6835f374410a8e16801b1c6c13c8871035e0054006832f003e0bec1868325059601d4833857502ea08142be801b134e261c2ab87f31d36104405b8f8b03322a7c3488f5e882321e477a885a8667140c88c432f84f221c438d801f134e261c0d785570fe23a147489075232a241a0d7c01f04f221c439b9308819b0b1c818401f85fa007c2a489b105fa007c2a483330e1e0cbc96682790e36033418682c7269d033600f80cd1b3e09e438d832f035d0cce0668981003d06be21588710822139c2ac87f11d0a06bc199401f8ff60cbc13c90cd10e24d74066801f001a006c2c3845701463f8407b90670a06243a2c3c5750b0e1b044b189530a064d823fdc27926ba0cbc06685130792115c006801b0146005405b92c4865f0cbc2a182fd0036470a2cac06b019d0cbe2a182fd019a10ac13c88710aea00540068587026e3ec40708177065e01d43fd871b0d221b0c74784e71aba15643fa874b1066350c15385949067216c35788788ff70054006832f00ea0bf42a18137019a202c204895726ba1c3c24d913526890cbe17e8543026e033440584091d7e09e419784570e421c3c24d87fa865f150c75f8fb110660bf409b80e1001a005403b857502ee09e44388331065e0764165930711ad20ce066857d0aea1a4489880cd0d221fee13c8411061a0b2c9a744419b2a35ec654817f1a9510462be85870dba0cc400f8015021213842a641af90e210ac28185590fe23a140d7852b20ea39cc48341afa0ea242a0d0c7fb1aca06840d74333a0ea246a066c0cd04f221c42088333113e11448d493230fe23a1417e8ea520ea21fc93e88868667110420880cd04f221c4199832f0e36229429785472116104c304889109ce155488c87f3110e3a6c77a883311061a9c3568239058e3e4444b441188820ccc19784110c97151c2094411819a1044325889104f221c4220871b06660cbc845860909ce223a448c331002a0cbc1e783d10bda3202447d11111222642431d1fd0fe1192e13c8871131a160e281911088970bdc7dc44118cde09e44388d81088223c4220866f019a08142c1857506660cbc28d84110c8a112c8d48d851b1622e413c857d003e161c1878e611d061b748b08d8f0a124cea225c2790a0621c2066c44104f221c4325888f011e112c9ad80cd04f24c8c43840cd8fee03343a0920b115d033610287f10fee3a443a08ffd222e033490888628897192c46e93670896499a46ec441002a3fc47c0488f86660cbc20989bd0829112e13c8871086a112c4c6464b8882223c325489185ee1cc629787310e09223e199832f21160bf42a3827910e2005409b8ff1089a1a2c933464b84f221c4220871b06660cbc44789630a5e0bdc84586090e0a21043eb827910e2154629785030aa9110613c8871136e4dc42208e030b0615d432586468883154430482050ce215444db88910e36252c13c8871088225d2448c5511a2e22422a8c9b704f221c42be857512ba1c6c4c385f31db2450c27388dd114a15443f887f31d0a3a6c83a8ef5110e40a444148dd84f221c44ae871b136e3b648a184e70aea15f42f98987124225e42a887f10fe63a1474d90751dea23fc81488dc924315d44db857d12ba17cc30c871b04f221c476c914309ce261c2a887f11d0a41d449090fd8596437a4aec9b726cd252e447894b0c2a25724dbc5830aea4d5c32390fd136e22446c4535d84f21c829abd357001a006c0518dc8a6af003400a8d170bda01d287ec279261221c268bc2050b0615d4349864b8e36192a487c57d0662007c00a85870dba0424270890f1a2d02be32d80af21193b664a5888f0c32258a13cd35704f137161c1839d18b522e632b86551171108e21180ab11712a7e6e28dac93571c542b1ced921ad08162b1935d040a21c22b1d35d10e209e42b18a9f12c6142c4d590b3109e3a1c87e4a9fa6ba21c438c8a9e8ac74d742b18870a6bb4dbc9ae8d5283370bec0cd536fa6de4c262239308a6e3111c226894a88830cc419784411c0237c41be8df6a6df2a7c199832f26ba1a04845535d8d122a7a4dec5830aea4d743234891912226f4452861512f14db639b8460a6d7126c6de51a98afa15d41988015001a0cbc8d4533b8da64cea8d4c5f12351066e7b4819b1da139868338e60a6d33b1c0a1535f9af2361425a8d00a6bb15143224ce9823e33a2487c0ff0202243a6c0c4511b014d6e228844d12b9499e198832f24ce44041be935987163172933c331065e38cc8998e48a01b40342a950fda2b226aa866c3770a26450a786c3f50635261e297852d12f124f60739324922b3c342a948fd887a2642478c5471d7d235e47e88d70a064c92438c8f110e2245438d893d05da41e43c78e91232a261a4a7c545129d39a631b916c936f0c2c2a489b1803645b248ac91511e1269e199832f0c72269a48ac2470aea26dc2c388c38d86226e3578d5c87ef10c41fb487190e239a449e487191e2433444d8247001a15d40bb82470afa161c69e815510e2230c73086dd1b422452461c9b10b0615f446186650cae356a19cc3391add43364d88987153e499c21f873708c2362a734c3150e4d399e31b914e9cc30c3c2ba800d059606141928ed105c605dc11481d10d0a4d3a726c30b02750cd619783350d7e15042564e2b85da386686690789bb7)))) (q (q (q (ReplayFast.packedGroup 6 0xc4448d4b9b82a2054c5cd830d05fa0baa5cdc2a716ae217c9129106835b2e6c0d68093011e4a7467682df1d5a45444584ced97364a740d6808f0016004c96291b500ee3ab404988b108aa023c3758bf10e492e6e1889128835b06b45ab885519da0b2c44482c911020bb418b878f1d222e6a68bc0ab1d2933b60d68d4c90cb4a7475644a1823a30520d6c1ad054e023c2bb858902a6053443282bf11020be4136826f094204e2432c2c3111106b60d6814d1ab207bc69e41ad854e21940478ced1816345c6e4814f029a1a346a28d3d035a355a68bc08f0b0a15dc375864499db16142bb800b002601dc03a8ced0c8a33d61858eda99db0a9c676486581262d5c047814f0016004c0a682df06224a7443281cf250e46d41e5807690cb023c8a8886499db17b4943499b91ee1ac44cd4ce78d5a2392659c30d17e30bf476d4b9ba32a224a5abc14f1a8a053469e819f0016004c0d1807518152d4e0a7814d25ae3512595c1851e5d295652a8c011a3e047c6734a5594aa2fc408c8cf494ab04540898c50943f08b447f822693e3360c9899365136335dc62d4999a5161fc24c3ce930281260629b83471df6143429284a68fc314cc3bd46ed83ce40ca28cc193045513c68ca843d240909ae08084f10365009e0138b2b0a3229541358b53168e10f42d9d1d10f2e1f5c9914519968e09ac5a9873708c210f46a9449d81aa04da135c027165609ac5a3849d1332457c2a58b4e893b2cfc1ee843304d6307c24e80ad232a2d3c5758e8b0eae1d6c2a58fb10d961cd45a584270a320d7423384da893b009c59582b905da0c6c50f878e827b03e409e434180ee3032135c26b16ae36f407084e7004e2cac161915f1d762d3c3c9850b0e9632ca135c26b1696009c8df8b2a84d7009c5958507169e3ec47158aea827f12040709174804f009c29e85490e41009e1358b53004e2d3c24e84f102021f8409f402784d62d4c4d8826b16a60bf409b80e126461fc43f987f51d221f4474d874b0e6646bc550830f0a060d0430e89f120323bcc57582a7004e01b4097402784d62d4c5a5852b0a060c3c17e813701c2202c01c82470d62426415f80f713021bec24486f916ae04bc00b81df0b66009c2c6916d00d6409a1a0c5030fea1d2c7d88aeb057e0ce4097850917350ce62818d5484d70bf409b871d16ae307c5a7854b0672159c1358b4b1f6211b45758251106e3bd429a8999167d09ae2b38b5708f61ab427e89871b2e09ac13391ef25aa35046b18d99058a1bb46c88faf1d620ecc6b883cb1af60d0460a43398a961c745ab82fd026e202c7da85691696142c29986ad0672028452a930f143e20da19ccb3716962cfc7a38445067132ce0978b9b80da2cda50fce91232a2d1a241c6b109050fd61fa8554937b0bc485f831c81e30c2c2a480f1220926de320917e936310f45a3449d8a5a2cfc2978b570a52140c5a7830b0a9e1b4436f8dbd0dd6366424e8b470e1e10f42048d8e934f3e84241499f825e1d3418d49998a7a15a422a8b3700da2d1c4c8c42b243926360568e94930f2bac5a584fd130e2cac38e8b570d8a1acc6cb498795d613f418a82b705a2358a4c0c47b12f31d9c07b47e1815a2d1a3e3c64f1f1504ae095814083030b0c17891dc808b04043f04025804a068c0228cb3030116d61c184530f8e16d24bac081007200324b6c2d71a99258e02e836e88270d2c04e841292bb02b41ee84331e3508462a5821092af00f46d3835b0b561c3a006c00d1d3d254e0069354929f00349784271801a09c24a5c00d23e9250e00692da925f00348e94927801a478a490c00d2391246e0069008921f00348eb490b801a45aa483c00d213d23fe00691368c4f003431348fd801a45c2478c00d2149188e006862291c700348844631801a18c246ec00d22351e860068f0a8ecb00347ba46e9801a3db22dec00d1e99162e006858a8043003401041ad8b6e01140d685bd056a06022dec58f035a00943b5875f057e057a25ccf210af20fa21b1c05720050d061bf859b0b7a009437482bf02be1d743b287a50f42011c1b18fd5068212e429893431d7922f6456915f1179235e24c8f2c919f00dc1aa48b9855a46aa452c59d114922be2e481c7247122963458644913f015c01b8076912f02b451c489180ae01da447c88f0cb6195456e488f959a195c5e2488797362bec5804883887a155a43fc46d0a0e129243cc13b094e12a401e85ab08020d5a438c4511e91216e67e8c0d022633b2422c2bf05862762276c4ed143e13c450e44ed89f213b4512483380123ef23fdd08f1d123d3a2c3c2ed262d15f622685588aeb12ec6bd4145828a166c01790d0884743546de427984724182006c00d04f221c200fc6ad0a662112006c503001a007c208c54f0e49007e006801f084610442aa85590a5a10ac4a789268823007c2084423801a007c4a184510ab210463f88e910821007e98f801f066a4cc42aa8559133e25b42158451129e266219ac7fd0f323aea00fd31f003e0b0c47e9302803f0cd400f93010ab210ac21e88e305da4c5c6c0894f261110460069195125d0cd6079833486633a4474287130d961384102c0f90281007e00682c3057e233a00dc0a5233d00568ac84f1221d0036102801f0036005405b8f8b04f221c40068d8106621cdc2308ca71b16108c6bc40cd861a) (ReplayFast.packedGroup 6 0x4bba102c73700560abc45488851d52240a0f9c6eb011e07cc17786eb011e13c40a389891126114439b919c83e70c743c787950f2e3a443a087d7232a2624228814101a2046c2ac41ad8612399a05accf5061e02d465988a90afe162436e8da0816b02d467a4151861e05420a9d0751205051e38c8147227e06b20a3c8ad05860c7c3c78e850c4222b418a8cf505860c4c0a7814705420c7c3c78e910409051e0a39035115a0a9c0f981470aee1624363936b02a507ce18a854b117a0c7c3c78e911d0a3a943c14153828e15dc2c486c719ea22b418a831305160a9c7e188bd063e1e543a086eb26a2023c215920a828f16142bf8665115a0c2c67a814f02a6053445a929d028e1b2c146826f05860d0c453871305da07ca1a1c3431985051e45a929d04ea0c2c29d870f0c1216142bf8665029e0534015919f0c82231442988b108923b5c6af8d5d1a7a3514328865316ae1b342cc8146916b22b418a831319e922b638e8719110333d489f8859062223ea43ec311054921664569237127d20c68d780ab1d8d1e2e61881a518d11e0e8ac89a28eef0b2459547458f1e3a4474283ba8c874d4429b907289ff4b243c743bb8286496438a43619d3643d2136c9091d922472127c6f910620c7a10cd2e5126107ce73c9078817f1524726401d8b122fc4186857f0dba02fc009801d02121b4c07f8d1a817f02fc5f8830f061a0b7c0a9814d03e62174166874504de09b410c86bf1212413c27e871b115216142bf85770cca245c2f78657079a382a10cc5770b1203cc36041f386422d4a05fcbf1061a0c3c05f824f115102fe0f986fd017e2fc41868218850314bc98742198afe15dc2c486dd043107ce05f8bf1061e093c43e81f31191093e5f880b580260c3c00c80b51d5908663618dda83e70c3418788a9114e08d407f82a903e61e0c84b41f3861a0c3c45482a9046a0bcc3bf92b8817f2fc418680bf11021e1444241afa0ea0a0442540bf8d4e02fc5f882df25fa02fc2c48bf1061a15fc36e8609061a0c3c2c2857f0e360c847bd81af122e232c4548ea505e607740f98848835f1b4c83a884d1d4e093c0a788a711e607740d78218849f1b4c1558dec817f2fc4187830d0b0a15dc42c80bf0c8a1ddc05f8609061a0bdc469907510923a6c382852f0e3e0d8205fc589061a15fc36e830f017e0eec12786131169093e47b891d11920bcc11a878a817f0c341878643017e093c3bb871f06c213fc469c6af1195230e245840c89ff14bc27f911890cb44fc48e46438c8614fc43240bf8c861a9c2c2857f002600644328457068e1d8c994866d017e1a4c1e6825e90cb16242bf86dd0eee219430c88b59c2a228635786d31195219635788d88eef23dc48e88c905e643c23b1c457232d1d1616692868c87266c3578ce689df36cc6e781a3189105460a8815307eb0bec17543bb91e61abc4dc436191da1abc4d9429d8f1e152c964424b8b0a15dc39b83070c864bba0d6c14f02a2004c00c928d016e08c41888917017a240a0bfd0991d6a4a22064d26f232900ae0058013003200ac0bf86a704e200ac14e8361035a092c033888122520322074cc35028503260a988a701d2077406487770e790d8614e824b00ce05fc353802b035a0534188930501d2229c61a91ae853b004c00c80b70056053c0bf829d06220544113429d829a4a7414e80ab015a22d214ecca1049a3272125c24b0056413a127c8d30d5e257a0bfc02b0496093c188800b002605fc03b904e82ff053c0a681cf06ee4a740cf85850afe053c94385ed077619946a28c9f1ab605fc6a8424f9aba053c0158153053a15dc00581510026054c00c892f05d60c2c7cf40e98156229a015c24b0aee162416480e90d8600ac6ae40e98056002c00c81ad04960b241658c850146151c0a88013003a36f418591611db60a1c188828b253a093c03b836107ea03a4249825f1e82149c2af854c81d3002c00c830b0146151c387840f01d10fd62bf80131e4213821b0cdbd0016007424c8fc901d1093e94e800b003236f4051801d068e03a47e48493049e137c881854b06c2115c39343618e124642127c00b003236f4249801d1f92028c1a3929d0a8e093c1fa8361039a097a1facf4125010d861a3857f2001093e2bf801308aa444c0e6900081d30c2c2a385850afe053c6178cb10e4e199400d887f117900ae0058019035a092c16482cb190a028c2a3857f00260074353802b06161c3c8b08c2f1db6103c20483110e4e4a7443f825f00ee0734286900081a70fd418f402b84960b24353800b003206b41658c850146151c153819f049e233447b86ad063e23943c987970e961f5c01580e12456234c1a380d31aaa143428488ed09de23a2069c4e709ea129423688e880571ab447286a70016004c0a6886511a601b428292f900ee301c5f5802b06c2034c3b1874501d121961a39123095623a428688ed09df14bc277424f8596093c357814f029a074c605806d12be17b4391424f82a205340e68d3d1aae093c3728ceb1abe04c4143485991021abc450424b84962d5c42a424b835a32144618d4d001600645cd857f0aee0544009858902a6053469e88570622246c497813110b2092c675485790ca215a5cdc8c316a72d4c6a648c38aee16245cd830b06062d5c43b88c310b12e6e5ab8b9b0afe15dc2c4815310ae)) (q (ReplayFast.packedGroup 6 0x3c2432148fb91f610cc21f897291f7259c224898a91ef0c9c196832b0a6a1edc3dc83f107e61844047905912811e2629a86110f1123ce29c8f1091e30cb419587b70ef620dc42492130dce1c4a474c98f11d2152c4d490b3109e3a1c8ca48e9884623a47c448ed997a0502474c32b08560ca405684270e6a213422d8ea313751f2e1968329065625ac4bd8535015a41743e548e58a7a21fa471c7cd13252366193832d0d5a14cc7b39152906b0c9c1948d7b1ae20ea41d78d85182a031c0628c87106a32a20dac1550369219e178931c8fbf1f7c43347d3865a0ca4195877b11b11f3629987cc8847142c28684230fa21f4c273884b897a1f7e3ef884b21651f4e2738327065a264c3e989a911bb1ab4299847e8fa71c644d280bd12fd108e286850b09ce1e443ee8423097a264c29989a90e3a3aec49b44238a1a142c3ee84e7065a0cac25e89930f9a26a481284e7064e0cb421147cd864e0cb419586ad0fa61f3225ec32d065212f246cc7dd0979234e03582bb025d145617c8f6e890b121428a8488919b02ac0568ad0919707ec0d348c98d4e4c3a462c6a70df522f6281930291431564885911690ef08e486382730592412a439c1df05c208fc1048ed50076008242bc311030a08a40a982e9054e092228bca0d138a185451340af90ae145c057486d8a6a25a2434c32b065a1dea433c515097b1b4425e46298c520532432d099108321043eb933090bf0c2c2a492b48cf719ec774871490bb14ec38741ef8a5e3b8a0ddc81d0ee21d042ee806b222e0b1485481ef03751bd6178931f0a5e0c6c37786f5210a1c4a42bc43d0cb63cfa42ac52d12d11fae18592e88f430bbc7a446c3896e12cc68e464582b62bf2318c02101ee0254963462785ca3b7a311c07b242d16f668e8d2509663482005c00b12e9162e00587ea801b002c00645898016254a1a2c00b06891616005894a8aff002c4a145778016249a29fc00b12410b76005890a84f7002c3134271801623f2136c00b11e108660058622840b002c47141f3801618c20f6c00b11b9054600587a0829f002c2de414d8016162a010c00b0041051e0258fd280172d5c00540b59a22069468c402b8a7e1494929401d82aa07c200dc11702422fea005c14d003a002c05a8722801702d40a6801d0afe162400d8fb100160b2436e8d5f00160b2415386d304da051a00dc14d003a15dc2c486c30036357401581ed05e239ec389401b829e251447b82ed05724a240a9878f1da62324748864f0036050a015c1510aee16243618d5d00560c1c8fd92ee83db1abc46641518afe162436e8d5f10ca15dc36188a11ab9007600e8205003a0bec977821917e1053605a887704e221b4137814d10be00740a88856829b053c0a682f103e6215469e8d45137a0c740f6878f0f220b74748814104f600ac42e41f3937a18240f9427190ee16142bb827110e6081442a8645231d09c6138871f10bd09c643b82f1062a15dc2c491df058621a476488671f6a3ec428386910d860b5c2fb40198a060fe2009cda9002637740d18c7a802706c40d28c36801715dc00580130b1200643608270916b14bc44148b188a23c02456c6d11abd22a67488e850282430438948a788da141c26f48938a963e8a444c167229d221608e8119182922062a2870e90ff142c7d948598dce357a429c23f21e516be2d790368f4f0c2c97e47a38932369a026c009000a043a016c04d0f4e00b23b1ccf70226314a29fc53f0ec5104e2a384128f070e246bb4745871e44ca36ac2a90da9165e02a85968e5f00cc7fa42118a0e0842197c30d065d199629b887e8b33151498a41618b360582294c2e7121d13c6316918689db0c4458e43458606253a077cfb101dd0d0e2cc826f0a5a14ac29484f10686114418586eb1b7a354c8d08d59080e1c3c6a790470b2634f401783450f461cbc0af824705ae21146a643438686153c278859904de14ac3328a1d09da04048aa46658e6e3ec433289fd144e27244f282ef1c3119967d88dbd061630bc16b88450936140c6b1434389e2166413780b50a560d0c1378dbd1f620c2c2a782d7108a1c9c4718c2f0a063fac6b144f184de14ac38d84f10b0609bc2cc82ff0a524c54078871b016a286422893230fe23a447428f51235e27ac4e6814302821c5438980a501f2193c365925d0dda20ec0c78191004216f4920858a8c43090435245998a5a160c5054343868613c651080bd14250d0e185871b185e27dc1a189c3239a411c50981ad0ff6273a1a1d1d10f1e3a448ca8a128627408c3c742ab88a20052146c43d08a22862137c52f0b06286a125c1df255908d6786855484331a2c1909286840b02d412541f3860e4bba0a9c7450635051e164913f11f502d61858cf5016a054c0a3831110b209bc0154147816a054c0a388cd03e61d4c8ca892a828f02d40a988fb028e24e47d88503043107ce3bf830b0a92006410291c325de1c240f94205816a054c0f986a711f608d46de80e10e6e222417982ab04a507ce185854900321c3c0f98c2f1cd107ce0a980b51101054e0a981f30616051c2bf858904de00ac36e8da1122107ce0a381530dd6023c2c2857f0aee16244d691991305054e1858549029a00640f981532386399c10241538dd6023c27887370056224c8ea8152840b07cc1858549003208148e1826f8c6e) (ReplayFast.packedGroup 6 0x1c744b086b1074623e43d58e9120ce3d4448f4437827e093c27384230faa1ec438e83a312c110c612784e70f9904fe09f8423124610c421c892c886304fc1d0892c885b1c541f8c4210285093e09f824f0a960fc42168925027e2504218892c885b04fc29c8569086e24b21f8c24f0a9604fc1f889250a7211642b443f1849e04fc38c89470846248c196832b0a6a1edc3dc83f1085a24b21f8c535027e0c9c19583f107e618640478f0f1115093e29e854b0ad21c7c12783eb0846117a243c4331299093e2a5871f049e25cc29c8569131610de21583a087fb1b2c449424f8a7a152c2b490590846093c4a483270bb614141fe424f8a9614f4127856887fb35c41df8d9086331e34417429f8f7a023c1f9424f885614e42a5871d20b23abc1fe80e10a4e11b43e2898f090e25ea09fc13f053e093c43487ae853f108c12787af053e223427d8737106a36f40708437112a0b0c17788be85c31efc242429f8f5e093c21b897b097a093c3d7843708460a7c4bf424f85860c643d7853d049e141444682f10dfa22fc070917511ce1b1444d424f8f5e108c127829f8a0e1c02127c4bd1f621ebc282853d062a23ac357889d01c204dc17082df0e9a093c07c86cb0e7e0a7c152909b0fb922763d7850505e222fa18cc7af114e1cdc45189bb113a36f417780e105860c643c9874b2455231e358848491471cdc29e87af08b21c6445182ef0f9626a47da899d09fa0b0c46380e1117d231e39b88a305de45d447c80e7117f01b44cf48a7827e25cc38c8976911b13ec46c47af884604fc4a488a70436139c39b888d05de14e419383291096255428389510f5e0b0c3758dbd063603843c887d1090a1a9c3d38403081e131c6b648a78846152c25e8954843714e410d85689127152c4534869886e259a41ac961131e10de21b87c48fbb48a445f47c586520cac3e244ff86da0dbc2b7800506ad11fe1ab8664853b0184790413f88fe0a74211813f106a256c3e58fb5134904fe2af8835053a1f7423f847b027e36f4485928909fe224a380c5050e0120d638c87dd88fe20d443485350fb920d609f8fb5084620d429a88e912aa25fc28288c691d323c442548c7885a3612434c42b0f6920d621189611f6a26a43e5c4f310951ed61d0898e8f13001480e4701864e0ca40368c151ae2227c6bd447f88fe13f42118951053a265c1f584450e321f2c4ce447f853a1c044cb83270a620cb419587b70f9e1204070847f0a7a45d46de88f50d6626ea380c7010846254422283a112f51c0621188d90e021c644b047018a620c9c196832906561edc3bd87ab0f9e212423f84810e261e2438043a3864e0ca403683a2892b04dc09c904109291ebe4b088d912a11cfe42586d3121912ae0368443864e0ca406883a30f5e1cfa09fc4230886139c14e8327065a0ca4195813f09561edc43487010f1e1eac3e7884925121c4c47388d508fe12043c4c6e502260e9209fc443053a0cb4195813f0f1e12ac3db413f88860a7409f84ab8a6214d42558996827f110c14e832d06561edc434883710921c4c09f899710ce12ae38c899c827f0cac19687b70f9e14f42738327027d110e27384230a0e212c4aa8835085a0e8605684aa853b108c14e84e70886141c193832910960e844aa44438f1214c414e84e708460c9c19489510743110c16185db07424a443da429d886248dc14e88b68f130c9c195832d0f6e1ee422483f3011e1e2437588c68f130cb419587888e9b0b0c75d874d2499231e3ad898e90eb1e3c94447df9f3621fa3e1c0e101ce45d447c475b9d461f0c3ad47778d4e1c1430491ce8eb70ca41958655250512ae194832b0eb5108e25587190e3a0cac21180ad0fbe25043fd91951d16231c74886cb0da61e3c48c9289062223d43bb917710e91f7e32a843f2119108e21184ab0a7621fc41a442389561c6421184550fbd224e38c8835097a2694218c329065610c241ac4bd12fd10c621887c59d461954848442389561c641f58329065623ec41a84230eb7109c3e2875b0285108e41a83eb11f60c9c194898b084619a445b80bb0cae336466e83a919a920d605680ab116e108e2558423053a1c74496429d906a14c44bd84bd1d760a744bf4835865a0cac3db877b0e021e3c42480f901fe4a2418f8713120a238415386cb20411c06196832b11d912ae25588e88c87116c43f44ab8e0214f438f8315095620d425e842312fe26942438ea31326212432188690a6a25ba41ac4230a9621fc479842b11ee1f7e4b980bd12cd12f619484f50fbe12f23eec32d06561edc41a470192121f74195832d0fc21c044bd91951d2220d63c78f2a8e03108c48487dd10d214d441a82f10e0203e4080811d12061e3c7488e85232a224c472897e9217265c07988f48fbb108c3a987910282240c08e8119064e0ca43ee4909921221a429a892511ca307c49b48e588aa2392484c753232a24b2255c423065a0cac070890b20fa05043a98e9b0fc221a429a84ab05e21c061618986895724cc484892508aa0d1c92980a10956149444586a723c20bdc380490b88460c9c194811702261f766bd87dd1ae1224e4b788930e25242649989811249240e178831a8fbb0ebc60a44bd865a0cac27a877b0fba12f247ec5350c2226f2243c327065a0cac29986ad090d190e39b88f30a4611547d8834723c2))) (q (q (ReplayFast.packedGroup 6 0x3e4150818f20c208fc04e44ab861e12ac0ef84bd13321542255c30f1de60bf4255850f1f623e342a1880b026e00e425685a79d223a1494583bb03ca4394010450f8a06143c6aa44ab85fa2a0c255906724c60e8458c8155145114667489195178d13ee05584fa819b033456f87fb178d13ee28182d889d71fec5e144d197ae02f45e344bd84960c3c0ef8bb525161fc442a40cd819a085c74884ad8fe2154210bd1af1ea22a72066c52f0aa21fc43f98e911d0a3a6c8d781410e263bd407c86cb019a2a4a0eed1af0156077474586cb042d12ae89f8b50894736f400586ea890709ec439429581ce120a087c2c31179036e14a80db021d121e16b82a0890b2104844410f80be043a240c78f0842461221ac239059209220f8c26d24d506de0aa81b70dca43ac92d81f0886305541d0cbd11a790cae36f8da086530b9c8304327861a0a7e1638278849f16ac1a9413f865604fc127829f136a0c9c25e89a1065214144ac82050e9a1c9a194c32b027e25c4195813f0eb50c9e09f832b049e13f44ca429f827e1bf439282fd027e0cac12784fd132a150c1948fb1027204dc47783a1064e128c14f90b0864f04fc195824f09fa2654193898481930adc06443a18262002c16e805d00a233fc08d8c10864f0c9c19480ad0742328c652842b068e227c12f431386264742217c5c5084b0fc42f843f386161d3c2688701017d027604b809d00410fc62cf859d0f4d0cb601e8f7e8657140c127c24f090a212c19589a9049e0cb44c990ed09f50cb6196896f07e2269438d8635126e0d4447582ed0e7e4c5a1f8c3f10fe21f044bf865508490fc633783f326450cb625684ea8657093c19583f10659109e93181bb06850fc638d843122220fcc4c58559246e1fc43fb88b71d223a140a18715014a193c7c588951ea206ec482926306850cb6243824e8657093c1958947065a12ac4bb432d865a26741f880f311f20bb494482b70f1e1e5c7698e910fae15640a18421131d0fc62a38327065247a44b0898f086a15643fb87b1259d0cb62a387c309f50cae1278dbd01c210bc1f8832b09f6169c21e83f3089a08144a6432b864e0ca4195847b087615643f887f70ffa3a143d8879925122384751890b259e081446a432b8ab203843f987d1065a1ff43cc928911ce1fc474287150c9e1f042a48329065625ec3d58ea3084e423c4cb80a5117618d437685190afd0cb6193832d0a5612023d5c7fd0f321fc43e08e8506520cac4bd9289084e423c47380a5117649742bb474f808232e486187a687e30384196832b07e21d3c296900c8f1b0ec4289474f89f615644b587fd08761e6494488da87e3038425584fb12d610ec46d82b705da4a24769878f1d220fc44b344ab8a5a10c2217c24f09562494275842f125913ae29684ea89571bac6de80e10616093c19384ab128230bc21184fb126512ae04780e1064e114427d84ab1266248c211921e8e7f10f44bf45a7887a25ea27dc327065a14ac88e932e895b10bc4bf44438e6a2134847424f909604fc4d0824f05860ad415f893b0886244a0c6c18d0299110e83388ee849f04fc127893b095a26d4481878f1d22110a256c5a7027e093c49d843b11de0bb42568ed3135e19544c244ad827e093c49d85a70e7e1e4c3a5878f1d22050c05284ad064e36f4211c49b084512b627d87a701c21a3c646812e887711b42a1843b0d7e0d44079918d1d7212b239fc13f06364a2417788ef25e622622d3c13f049e24ec4ca85a7136a056c6de88ef01c21cfa2d3c32d0656240c3f08790849f04fc3a78995049e039c2d3474f9efa04fc070824f132a03cc47793250e9e244a3adc98508660e823a7c13f130a04fc8ca87fb0eaa23043a592630c3a21ba3a6c13f0e3626bc3ad8984849f04fc193874d02b6093c477474d827e1f3c3ec8e910e9e3d440978913235e01ac460926310dd1cfe19382e08e03369c3d345a782b623ba170c2ed0d620b8418d44fb817e15248f587a68877152423686bf01e61424254442586520cac21d842489d70cb4195900c894704fc297853512e1121e4c7843d0f691216195832d0a5e403a221d195130910de372867c88630cb4195900e8847128c6b843f388a210f44c543a588a24c8a1d1c1511fcd0c66185854912ae02fc020900706b6169c3d3424f81ce231a09fc13f0632093c21183a50a661c741d189a8874b04fc38e831908f6093c21183a512aa26a427d88e2874b0c6427587d28633093c211813f183e25544c98fb10a0a23ac15f871d13521abc841890d061a0c6443582cb1de50c66193832900de177c1d283190df50e8e3e58960853f0cb419587b6849f04fc127850709ce10c42218485053e25ac1d187ad0fa210dc38e8976853f1214221813f049e141c273832706560a7c1d187ad0f76416404783f30a6a1c744ce429f827e093c2738327065a14c414f87d520fa120214fc443027e0c9c195829e890b110c218813f049e141c2738423064e0cac4a489510a6212144b084370faa0a7e14f9058890b1c7409f4443884610c422184871291110e21884450872259a218c24f0a0e108c2188951088610e44bd4443849e141c211843112a2139c036813f20b2023c2214437864e0cb446e4431827e108c21884370e3a1c7c4b0844f137510de218813f0a723abc070824f09ce108c1938437090a) (ReplayFast.packedGroup 6 0xcac10b830f03be2002425c5ff1e6209b4114484384da08aa420c011000a03da41ad1af015630d2417c7f10fee3a443a080d11ea201ac4f64433811e10cc28188a0902b01ac4e247e78fce20064cc93228fcf2c543c28b4c8fcb00cc9a347e383ca054210bc1b5042e3a443f893228fb30afc54947cf9e72234a3bbcbd3246e2b6a219ca27246e27420dac433036a2f4a117c22f0d3e1e9a1a8c1df0eda3b42048c02b06a21c640484743832221f2377c2d720c1033604980cc812302443ec8776897b11540dbc3470a1a0f42048c77700560d44048830b0a761cdc75d82c30f1e1e443ca8e911d0a1f3c77287730efe1dc43a18ea30c9e223c74a81410e261bb405280f90d96497441d927302f2063c0c89349097a06dc58340918dde02443eccbc50e9b0b0c4c64091812202f45d240918dde3aec3c78e851d4625f404847399076064448d4701831e20ea048c44905863aec74a878f0f2a02a40538e911d0a1d0440e81410e2a1c4c2ec80fb0ca6194436687b9000601a404880d08ddf2dfc5b58b71085302b48ca8655085112f61858239086a15dc0f6857f239602fa1a8c3510e010b8615b84fd01ce0b821a8c7e50e9a1f64393802b06a218d43d384bd23a21e3c3cb8e911d0a3b943eb871320ea193c99886cb0dda46540a1814116862ef405280f924f6053a25eca730e721f8c888435180561d3439387e50c6a1f643f384bd06a23a2c74a82b90dde444458347e78fce14ac5de80af15a91f9e3f3843d015e1e8451e47e794e62ef417784f707f11f9639b874c8fc73a543778e8a8e9b1f643a6810e8fbb140c65447d98a0644445b8467d847e0a920acc09b0041055e0ab81590d290a5627e829483ef024c30a81f6825b01ac15d812c8c1f18f4315814c8bb31764307867c8fab1b4c5a747c58da627b23e0d1951d2221d23dfc1550d6236ca3d7d0690c3d1ce60568a72803b0af400e469580061ee230bc52f0aae3be486b460b961e1b146ae448585ee121228cc6d3267912ae39c91ae8867114490440cd8866481a015c02b019a2e0430584ab1506474428c878e895700ac1578b51253228a416084ab1d29182e56f84d181560b6e1618e94819b00ac066871f09a101ce47e853505e226f4421831d0c2e182c3c78e911d0a465438987150b721a543df402b8faa1f143d7807305e203343ec91d10f1e1e443ca8e911d0a3a6c3b88ee50c9e0b0c84487dd0f8246540a0814305b61c4c5de80f9014a1b2c92e90fb107628540bc818f00d606e40a886e50bbe3d845c786090a1a00aa3eec3150cde1c8a3eccf2b0f1e3a443a147d58f8a01cc795878f1d221d0c8be919517491f4e2fc85b90d2a185c3dfc65d102a1efa3e7ce9105b51f3601f81748f97058c73f47c580e61ebc0ef82f1063a1e3c74882db0f870c4494547c1a32a2f123d7c07324521eba0a2d08f178904fe09f81448e5b04fc39647bf827e1f8a3dcc13f0fcd15b609f856c8f6b04fc3f24729827e1ca2001c13f00051ebe178918315991eae3698b428e8746545394285861e0bec0ef82851da10b6e7a89195168501ce06680730e3e03343a187ab20b2023c16d913f004e498c513806b178a02b461a919485b7416404b873720f6038429e80bd14e644fc5a19263142a01ac16282db024e2c1c07c8345031e351a3d6c0bd15991d0e06687ab20b2023c3a18bb3178a44fc05684330f591d0e05e874308922e923d6c0270196498c0358a268e8702f45d2913f0c222d0c9318a1500d642a43a180d08f5702ec334888f195e12f605580ad1599032e0a19053019501ce06687770f5612f45b887ad16e24654743884f0eae1d043a98e9b0efe092c52d82f708b21c54389864f0da642245938b790a1a0d1c03987af13f101ce18885ed21f60614114900107b20f3c7a281e506d201cc01047af868e01ac92f808f1ea6404c8c6932901c22bc435390ea8f5b02b45af806d0872033a3d5c4bd16d614d45b880ad0f6646547458a5b0ea63a6c3698ef515e2088c59344bd897a2ab23bbcb7f017a2dc23add0451e8e20123a7c5671ae10cae1958b4c8887110c955474d887a111c5d2473f9f62143a0dac451088e2eca057c43d015d033606681b50e032df40ad8b1525121e3c7489195178506d60da87010e0b15448b187fc8e03033438081b50a5e1c145bf84511162155c52d87f103be1cfa382c2130e0a296c0ef873f0fe221b439b8b6a8e071ddc381473f9d224a2c7a88311164d1c1633789350b2210f45b844eb827e0bdc3f887f31d0a3a6c27587148b2304fc17b852f0aae3cfc3f887f31d223a1474d919509d71c4c98787050d2a16e42c8860d100106d60668701170206d4541873f05da13ac58c87f11d22088c7a88b508e7f077c45c8b5106224a2c82441b597020bbc45c91d116a21e3c3ca87971d223a143b887d70282050c3898715266203e405286cb0c9e2f3c87d883b1f6228a40bc8b1900d60b040da47018e0214bc39f8aad235e3a443f888b516e11cfe178932d244e2b32380cb8115be46bc748878f0fe24744541922709d70bb458c87371f622ed496f8baf088e154a25ec7fb16e1033606684bd061e2f540ad8b1509d6077c94588370e6e4abc5d844eb94fe056c58a82fd227e2d349318431144912f62758ada895702b45e340cd819a12ac39044ad9d0a1c4c3658e910282)) (q (ReplayFast.packedGroup 6 0x23840f74441851a1102388c3d707a2168441c432d8176153c47b832c8bef15cc388432d865a019c8da808f1aa610f42268835156d07be13781ee888312ac0f7432d8a9e097c96280a108b9083688c8a9883df4cb44e641bf845e0bec0cf81ef064a0b9c48283770176242438d85ed12161a3c3448457041a1f2c104832d07920ed40df850308810cb60eb822f05f60c9496e842b061a153c471850911f60cb42fb48e3975e410c2ab83d50fe2139c74891af11c5242e11782fb0e6e0c9418688ed1aa5242611782fb03de0c9418682e705ca153c390920326da02ec39b866911da329c6c588cd0cae195454887851531241611781ef05f60c9417389050a9e242c4848d5292171cdc3bb49098d1e460422e49058a9e23c623188f091fb1b6415044a788da129c47e80769207207c65c870e894f00dc01984a691fb014c02b90a28c4311cc31048fb87aa117247ccf1511f1214e082885291f34cfc3d646218dae18823d6c1d70f5a073a477c1d7039e168c6dd41ef8a9e0ce4477850903de23de39b845c91eb3d8c6c348f18d8e354a477c33909ce08bc16682cb0a9e144c0f7842b11de1c6c22b8baf11c2238a477c1ef0a9e4db2476c447087a44fc59d41ef845e0b34476871b0e6e0b2c6a9843d088e2cec5d581ef160523b639b854f105e4672439c0ab10e506a66f28e090352371a475c11917d523a60ef82fb215e1cea473ccf319e204940918bec91c715643f88e911ea22a2454d88651545238648a91ae886711b421948dd8042056404648db8a5e14b456447cf88a2111c563455381ce13e43e7855291b30e7c1c98c5c914f02b445348d5879e00dc1eb48c78a3a45ea04cc107020a0262460c5d10b8a0f5a45ec46d09b601847e148bba6622e8a45bc54f0e4d22d62a2857e914f02ac55447ad8b4617ba363c43d089a11445c9469d8d8e1a7426d40998f5a0264010435b87ae0f442d0835a91471a446df489d85a221bc6b1489b80b23c4a44cc307026d225605580ad159522367a390450265222e315903f0f4d21f604483e890df0b0c15a886e90eb041c082802090e702b4569486f857e2b8a436c2b513d119b618382eb23e6077c336486b89c2219c02e886982b239d2433c51d203d211e2b785c506b60f5231fc239054918b631f862d02991eb63d68020905f114421e84471751205602e84e08bcb0d942f283ce900344043a293591c651f9e2ac910b01a11f6625c85268f5b1d944234777889a10f42238b8482cb077c0b245a79e2a413437b454d806602fa28cc0f70042025405f4517802e11d4835449581ee02fa0b2c30702c910de3659242874b41d45914335a0ea2d2211ac2ed2512489c3c791fd1581056604a8158845f1cdc11782351f62145c9968fb10e6e0cd421b4235846a14b439b854f0a2e140c8888b0305da0ae489f9227074a2cec24a8ac08a2f14b42958583174508d6996854f0a2e0b0c2818235074a0b6417682d105ae02ac94c8a908a2f4cb439b84370fe21fcc3fe8e911d0a3a6c3cc91af0e264a2443386d315222c34573850f83be0c448b08431847e4a8a117c737045e3ec42818ac305b244440559119086108be39b822f0a5a13de281911116cd08be117932d0a9e140c577911905b20afc59180ab074a2aa424ad29905ad08be99687370a0608bc16c87f10fea02ac742874b15de140c5b78aa901ce187483a89f525322c8a21bc8550aaa13dc5d14433860e147423a8e75026e026c07b44319646088c55443ef80ae4a4a1d2c3070a8604dc6b187270e4a126c31b87a686570fa42c085790db908be42a855509f22da210bc43d088e2d9a0eec05d004106d605584f705b101fe01580910e361254015809105fe1c7403f81b5144a29fc0ad8431162906d601585490122202c047871d00fe125410b81dd05fe08bc0da8451012e2a04513832b08622c5a117c09100561524405808f0e3a01fc10b81dd224e0bfc117809706560c3c04783a5095a143c7c685a6874b1cf43f880d10aae01ac1a1432b861e15241a28239058e14540c790d307de4012117c49500fe02440158dbd0a92202c047871d042e077418780e105fe470c99180830fe21fcc3fb82eb0a2a3a143bf8741103a08cc0688815222e289c4f085170e260afc179843704a5085e36f832b1abe1f54228882f0749077604784330eee114456e8a2700d620d203fc09100561c7424a91271b7a152440582ff21fa1b7c1958d5f0faa11446a9850f1e8201fc8d087a709264a0203fc09100561c7403f90fd06561b7c6af87d508a2406418784950a92202c17f91c301061f9a03fc09100561c7424a85491016023c3bb807f012e085c18682cb045e14642288a81162e2b7417981dc8a3320c43d68adc845f0b2c18683450a2a062c0f490050b0215e436d42178dbe357c28c87d508a220c203fc09100561c743bb84950a92202c047912705fe470c10b807f01060c341658515045e06d499187f10fe620c42818e911d0a1eec56e8a3d158a1f6488681410e2614b430a8f3d0d9e1b3469f80a901f601f4328813e892b21a401580910e6e449c6de854910160bfc38e81b508660c3c76881df1002419c27685ff05d608a406b91610c623e5402e84610a9a3bb4820849f092a40dc41c83d113e22a7c501443388661dda10bc217065521a601580910e6e43f4400c71d036a) (ReplayFast.packedGroup 6 0x1ccc3fb881d21521774162860909b50fc63f8802d00460fc428dc54f0e410fc674287150c9e0c3c42f428590aa111c1f8852d050a146a2a6c3111edd0a1601687f11d223d44011854d0fe23a448ca802d050a2c8a2a6c6eb061615248e180830f85146e2a7872507e31c6c01187f11d221fcc74d802d0a9e46542a6851b0a060fc228dc30f2516079474287130d963a440a180a5028203e41dd82fd24c6063c90d91c304be147428d88670f1a13922a6c30f2516079417e802d0a86470a28ac7670c61136e46287a689070614416905e83db0c2c188823905d6079438585490322063c2bf81ed02ee15dc317887688d719442b64441858a21121fad28b21610cfe8368ef4866736f417e830d067e1d9c8b0404989f224f2011c0490046140c8888ac08047012401180af246e2ea2011c023009213ec29780af0e362eaa14fcbd11ebd01f61998b3a8093111c2818049005a01f4011852d0aae1fc43f98e9b053e024c74290751e962a8c45090fd13a90a7e7429075147e28c487a830d053e28ba1f8c52d07ea435c1f843f5a2322d221f8d119149d04fe1f883e88093111c024407d8a5a12aa024c02d0a5a008c2a7871b0cd2118428185550fe21fcc7488e850ee61eec8d7807d0092362a03ec8cd0285012632a86510ca605040a18713014e28e402480fb0d9a024c30a81f5027e01f21f8c60505d50f76020890284d31d9446e40bf8a4a02fa12dc26904b50f1e274932e867f0c3428a4235805a01fa117c3af113d085e0288c8081cb077c82f40bf8a3e21e2058c3090c6e1c3a011c0bf01ca02c40118705175502fe072802301620b0c98088bb087608d45814019817e0062011c43d004503f60a787a681cb111c01140b1842e008e1e380230162236c2ab87fd0f3208bc37a85b3147d02c601183c7016214b4411843b0a06161c54740b180460f1c2ab87fd0f324a24058833905de08bc51740b180460f1c11780b10b6628da058c3c7004610ec11780b1067202fe1778a3881633cec2ab87f307ba1dec34b87f11d22050407d92d300921f443dd8f3f0b72140c19c82ef147621ec05f4023878e2a9c0118ab30c2e08bc5194023878e2a9c29685570fe23a440a080fb01fa1fd43a587f31e763cfc2dc92d3115612c428186cd07e22a2c15f8aa90fa21eec29683dd0162196405f877b08d61cac39687b501ca0cfc09780230fd10fc61e38aa70a5a3cec36685030aae1fcc3dd87d10fe23a440a080fb01fa3cfc2dc92d3115610ec5558aa9017f14b40588659077a42ec3f48609011e1e9c05f86a701c212221e4ce7315510f1e08784ab0a5a1fec5b343bd867a0cec34a41e3829e1a043d341e183c2078c1f443398a060b0c98d432d8cae2dd2142c7a1149e1b4c79d428384de22420bbc577017d00fe0bb803f007602fa137c0310a99012e0ef804a84cb171c26d42459e4a45bc10441f187e217ba0f7d15b03be06f40c38f27229e0564947827a8353077c2ff419b86960f4a0cbc8e10be1027e65b8ccd034a32fa04cc30d1e61000e05480a70005012e0c7809905d500b6117802d061e077c17d854f009606a439d8209013e3b4483382cb24d64a6c92880430e421a240cd9271106a065a04fc04b045e00b42a781a90e76077c17d8209061e3b44935809f0d12066c112830f2479066e7b4859704bd027e0d4873b03be0c3c935809f05f608243908eed232605d40de8f691e8a07bc951404b845e00b418781df05f607c476890670596012c0ae92c311d20a1c425926b1abe18cc34486850412187c02192710eee23d20aecf69050606fa025c1f1045e00b476882cb20ce09d418781df04260bec0f5854f0e42118441792a30bfe066c1438285047e08546a492c31abe34047768839009616fc0c188e902ea47143b582091b5a1d7c6de886b02ba1e8c6b7420b832223f20f8c22f005a0c3c0ef82fb0a9e3b44476820b048a069c8d8917303e23c9a122ced1061e0bec1698245037a08543448d52848b077c793914f0d0249aa105ced1061e077c39084612546066c7a281ef0eda36f20f7c30f03be0bec16982451dde085493592a4838b1c34315906a837f0c3c0ef83f483373e2c0cd825e835318e47c741979da2077c17d8287050a13b42ff9125209a085204cc2410322120a016c0bb065a09bc04c8457045e1c6c2158377037e0bec0e28197061a419c19281a9205a3fcc1478d5f09c2139c28483c9077a15645d786c50fea1d2c614806b0c3a3044607802d183906a621581ee832f06fc137842b045e026438d832d038a1a3c1059221032e466c273850925aa4b142ac81a90fea0c8416988cb0e9636dc070861c841706fc137842b045e026438d832d03df0ce40e2c50303dd026605d826f0a9e1184215832d037e08bc17d83c7061a419c19286690e42110427886411d9a4a6c1748099041640b47f981c509c2139c1e492c5011e099497d87e684170a9436b86d91fca05342d68f5e8133041c04c809f258a4b0410543c784de10ac19681bf08820f1c910919b09ce4b1404788a0878f110419cc33907920f1c97b4441868611020d4c5030d22228c1e4919b0351228e34888a321ee065c96a806b058a315462c86e518ad09be05d826e91c7046469748e186ca1714270426f9aa646d412f843d088e023c033873704dd20d628d8fc684df20d456041ef84de))))) (q (q (q (ReplayFast.packedGroup 6 0x4b8413c4345858644fc52882ef06363b4c19c8481168107b611b821f048e06d41818fb10836131c2958b7b164a2de4617828d03da0c4411c86b704ce0d1448d44c7883603ac8f68247036a06cc16c915701f20294365925d0042131c264c311031e18fa263d32d164508de2819067098e091c0da852f22320c3c11b932d149d08de29785550fe23a1438986cd0fe63a6c88c82f7261e1cc4355860d1d0a3a4494581410e2a1c4c0ed80fb0b724d8c11b8786898f087c833871b0a0644fc8888b48843f087c2df43458db23cba146c56f0ae21f0a13ece710cc508f67a292be843f153c10f857d20ce089410f854f0e421f9c478421f8a9e1c9c833821f044b186c03f421f848e06d410f9019048e06d48f68f45044a0c3c17c82c725b2161c2a64225848e06d4187823d043a08949358e76847b47b42b5854f0e42091c0da92651cee164c2518db1228208f467d8a9f01fe1144013423d851a354a10fc247036a40642a787210a8a091c0da830f05f2197c440863b047a42d416382eb03ca47b41a28e770b2605cc201821f0456064c91c825e843f153c41c821f1ebe140c6aa85130992131c1bb9139051a35e46af8d0104fa352232fc54f0e421c246d8854f048e06d4187934e87db4bb432f8d830f060fb2414c3851ca1209628e90bc806b00d46d14811822a23aa39fc85f0e49186e258807c83cf079c11645f99a5e12ec723457d8afa1c922c9ce77081236c2296c5930bf2204430d40f588da03d20dac1b50962153c39f44ab99d2300a193c6d11d8506d603f81b5041a0c9c106852d00461c6c8d78e910fe212ac29785010ff62e540799254895746bc74887f10ea63a6c011871b005a12ac9868883089a139c079846d24aa20945ca88c914c114b6106871b0a3720a427d43278a36008c2a780bb064e1f9c36384630156329a193c4fb0a5648dc19341b5836a0242223c52d088d06d60da8022888f111c25541b5836a0242414c7fb04f1208e1778a78836b06d41068fb1005a140c986852b244e44441778a7087f3020401041b5841a208c7d883f916f606d2411c54f0afa0fe429581b487f31fec5b743278ff62efa13cc52f0a562f02106c503041a4444548420d87f209e441185510fe20c9c41185030a5e4cb410648238a061c6c8888ad28dd314bc2958ad884f33ec42818279266215642288ad684f31fc47488f5104f214ac1938a9a84f31fc42818e911ea209e416386e884f33a447a882790dd3208c5504279861a09e2301c6030dd1208e05e820c87f316fc1fc88b68d7f208c13543f98e6e140c7d883f91052225c98f86be905320a42df43f98b7e140c1fc4897887a2aa21fcc54f0afa20a405d8c9f112e229c17783f9087a228e2958aca9053153c6aa8d5308ae144a0fec1fd03f61052413c57b1bd51be622886f88cb7113421e8af8865b196c19647dba16608d23eac6d10fa91afe35f8ad28df310f458546bf887a043a2bec3050d7e3eda280c5010af912fe35786f9104e20a43ed8e9b097d228615f8252913f06ac65a487990f2224644888d90de922461c683990736318243dcc711ba60e1c6324879a62231ba43bc04106ad21ae030810a80374b4400d8ce302362fb20f0c1e10a4d219e28485f48d7b18f435d87a684170c1461786b70d7a18d4136820b0dda22d2022c6d10089218e0a78c2e90ab1a14115484b8cb23c823dcc6cf0f711c5e7488e850286050405280f921f61c5c241432f858e08e497385f12196171419748458dbe274c6af482f8cae4a12416c18502a51fa61f1814e8fcf1afc90f475983ce1d623e1c63b1169120e188848286533f7c152403f8616152486d803e847b0ba411e8a1e832f065c2fa414b85d20ca20a4c14902961e1a2b1c56321651d463a891ae8b2f165c12847b78a0e4b223dac2e303ca470a3d0d2c326551a5634a836c8f1b1724115477b9f1649ac96188e88eef41dc944409983be0bfc21880990322063c0ac860f0e75143e111850e8e57080c42e470f89ba13842398eeb24191c16184863d0b3e1c3a37ace3d1cbe0e54638469785ae153416a469592c61962218c1df062210c232fd2ed1b0626c232cc5cd1e2a08aa31bc3d90b8e0f42315c1591e1d11c68b3815108e2008230bd2ff1e0a042a069c5030586034a2dfc0230b67307c03f458783ca00822bbc57702750656164819482ef001c002809b02ed13de0de90ac89d707942a641e3830a417c115856d03ce078a11bc2370f69109e0c28230850b008c03f852d04d503f68938f931b7901f636f88ac8047140c07e8285084e008c161802d00fa0bbc27b8a4d087613ac88c407d86360ce43c78e8520ea10f459d40238a9e01f4011872681fb01f4208402380460c4403e802d0822152418586eb23864bfc0f28f310a9a45842c386610cbe086407e44f785de0bb452144eb8a5629b2213c07d050a13da03ec28509d6008c41785b300fa16fc89f93230fe21fdc7428ea3084e2cea2dfc02d017a29aa03ec28509d616cc417802d004639cc2ab807d14d61fdc0dd9263141516ce2c18ba889d71c6c0118285005a16cc337821309d50d861b087f289d710f427545b3850a00b438d866f0046084c2758863264513ae5d5896514d614bc27585508b2f119c3db45878622217a2b6c66124610fc63848d8c850b2154142854f0e4e0a141f844db8fea) (q (ReplayFast.packedGroup 6 0x2bc297826b265a01fc52288df05ee1644215865b0a12197438140af8a0600b400a80d322222bbc38d8b0c8093160c069801500922c1400c85bf005a092c00a80d326621ff43cc91d11489012600c85bf005a092c00a80d3009214bc9968b05090a2912024c02d002a034c064871b162614ac216402d805a14bc00a80d304d64cb411a8b0b11622912016c01501a6012445b850301a6005437c802d0ab1012658f80bd161900b63f88e8501a6005437c801920ea1fc4748919515ce2c2c93184db13b90056024802d003216fc00a82ed056e4794052925d06361e3c715831500fe3b4c3278411061630bc6de86ed09360544057836b066102be18588628093005415b82ed06361e5c3eb933123ca22e40578015056e0bb418d878f1da6193c8f280a5062a034c2df80190a9e01243758724815f02b45a04049a1f60b5c256402d802a0c5445b401586c202bc00a802d0a061c6c88881af0da62d22016c015005a16fc05782fd183e01fc00c871b0496151c0699263025a18343f885010a06444453c8a1b172a05540a2402d815e005438d802d0b062d240248bc0805b00642df8015015e0bf438d824b0a8e034c931860d0d8a160c53c8bc10f7e286a00ac3610a060054016810fa27e009a016c10f015e00542d985bf05fa0064931812d22221d1c3f88a190c3a140407092551725005600a84510ab21fc4742810f01a6089401680bd029600fc19a414b805a11442ac87f11d0a3a442a780bd028605047a887150e26293c48080a9014e03ec32986510d9a055c6d68463028b14246d74015821e005400c85bf015e0bf422885590fe204b67428e910a8e050c0a087150e26029407c864f0d964974380815110a6082a00ac451002a01fa087c503015e0064888810f046a04b45df80e700924cc401387f524c61d2c4698a18825b444405784510ab21fc43f987f71d223a143bf814302823d4438a87130152029c07d86530ca204b4179814905e600640a59263028a2d020a5c451029606ec509414b85e6051607382bf0d9a1ac40ab8254825b00645388a4f0912498c4e0410f80321b54135801522b2040429584510eaa2d2c3a59263025a2882057c361015e140c8888b76815f032400c85bf116e092c33780d3098e0c2c31a8c2f007e166435a826d0a0636f424d847b084635046c980af1b29032645b80c9021e1fc474285bf0a06034c43782d10a9e227428983a508ae10f46b040c98a9e1c94064810f8a064cc42ac843d16dd03260699161047e140c3f88e91019246545b740c980320c44069852b266206cc3f881850ddd012e0ef83111e6209b4188804b0ded008e5588655155100660118019041a0d842c18ad280330c9c03f91af1d221fc405d8023003215448d78e910fe2140405585870a121f72011c019028a032460f807f0046081438d850322222aa455b844d021d032618586fd003211ec0a2866f235e111c0558e87109e1c540da87db007e0c9c03f85bf040a18d461780bb195a32746de8cb9194602be017852c8033006405786e9265a2b2c106886515a502be28d80198296051431a871b0f4e1a9c0c680af041a00642958acb1556032451d4019a65a006455440af8e3646bc0578e910a061e3c3f8932f083647445b7418d846a473407083c7064e08347158aaa8297008c03f83270d7d05160da81450296160c568414b828a02f41558235029606342978ad2831b11449698873116228e20a5c3c909f2114405e8145050a0c2c2cc8669116e44fc991850315321fc426d830d06860b2c830814b11520904819818c879311442ab87f11d22050479f86510ca64b4c05380a90fee051410686b31e7613e41558235017a153c03f803f147222cc1e48f5101f62a6436682bf0376140c0ab89cd1b5a0b2c23185091b6913e615580bd028a228c22880bd041a155c96986b30fe21fcc3bf8235041a229c51c8acb09f21224073893d05e6273454c82cb061a418411986b11141051619391af1d0e213c91b84fb015e02ac3318e910fe2140c2ac80bb028a1b1c2848ca8850b1aac3e78023050a005456246b385da21c2355c0230156111c91b8e8b0da22eca274c30702b23b52234c60f229d0f1e29583c708d213a44d346638a562efa32fc1df0ef5197677c855086c30d842a8461b83e6115c20b460d9f5a418c09d45fb80a6042a0d7c1af1691164e7d69063026912a636887c487bb150425483dd0949161e55f857d8ff62e521a2c5330689155618890a0865f0be4197455389ce22422a2c20d152906d612381b4898f0fac14244ad862212b2244c52b0aa507be18381ee89031744423442da65a2c32210c5c908490f862fd865d07c2206220dd33114e10d1635990991eca122219cc7150c9e215a16cc22d032214a2140ce911d0a10b213ccd311cc612d47274237a16601fa10fc5290c0d082e04e813a80b3016492541d5830e07520f6cdcf189206ac70840d381a60c0412381b503be08d42a6861a81a7034c2df41b39e7a455c16c880f0365034e2818237048e06d489f80d30a5e154498f81b305b2455c3f980f9014a1b2c74d91ed1f62106c92e80eb004213245248b250d5a0a02069d13f183e087c12381b503da0b0c1818fb10836038409580f901a614ac1a2831104f229f46178267041629ea13cc23905860bbc18d8ed306723a543c7842120c2) (ReplayFast.packedGroup 6 0x11c659787fb152e465405e8e91166e1e3c8e8824b1495113689f8b2083cf0fa430081e6885b0d5c999835488431b7c5998d5e879301d403d8057079d09562b68254874302b4199c43d07920554289432381760a1e0578c9e8117022c1754127824e44fc2a980c90aea4a243c78e91232a111a093c10f0e3644fc2a8410f821e032419681270a5a1f0422641278e420bfc18683250e4e0b1c1658721064612146de80e1050e049c2cc83a0850f1c7438d913f004e0a1c2429263085a1fec22642878e3a1c6c89f8027061a1a9c0cf80c9065a11348ca80ad0ff61d4c746842d0efe193c875865f0a01049e38e871b00d6032416282ff0f4e1c344058137012a1a7c0ff80e1148e307c093802700fe03e41868f3106661084143860f08e217fc1b58f5f10ce138232cc65906e11c0638585168df31be438187010e62319a3e1ce170ce6381a3dfc573266d1d66113875904551eb634287208f57176c87747979c1a19cc707432986220ca223fc78308fd1e1e5c5861514d11e0e33280411d391dee1708ba10ff2299a3bbc7770ef6343408d8c228ef704740928bf88eef343c6da8119184d1d963b28d291c46046463347658eca347408d8c4e8ecb04740928bfe8eab3874710837f18a10a5e2838211052e428a3a4c2ad056e15d23a3c3430d5e0f1a369c6d30aad18a631d86288e8b0b2486446378be218dc2fa41b19a3e314408d8e2681672e4c0598abc834b06945f18cc1034632ea0d2c1b117be06945ee41b18362227a0d5c1ab1bae068c6dc41ab836206ac6d247398c02105a398c703070631d2397cdad1bb24af461947038df21c041cc838118d11c061ce839b10511be643d8dd3073e0e2472446f79b2a306c08d8d068deb0b0c43644878c7e121a139c27304720b52377cfb510fe0d62361c6c31c491bb61e085f48dd312cc25a8d368a3f147c40087451b891b566828c19022633ba367c1251a0519ae2d5885c8a3f200428f839106f231a228fcc61070a38da208c51f1ad50b86170913f167d0b861708b6d061a3a041708b6d082219ac38e8bba8cd719ac1708b6d082203e40808bb3065a41ec82c80390d8e038435782bf0d9e2e24282922b21c61d243658e9b112642645d646cf882203e40808bb30a96142c26f8437175119ae19682e116da104415f907b01c244fc7ab8127167e01ac508926326950b86170915f17650b86170846d0822141c2a582c31a2e44fc1288ac7167e1e3c8bb91d114224a6453742e1975a0b0c1578b3f1d922eec17086d506590b8627e82c301ce0bb494486b121020b8445f899f0f261b3c03580690e6619ac37d46d588220c2c68b8ac70a7a13ac11191c289570afc25546c788da11d407b46bf86221ce2359c03d1db91aae7cd856889ab1b443d5432b89aa0cac29344bf8d96193c9394019937e10d40c28a4105da0062255c6d109ea12fa217c0bd079110862178c090842350a217cdbd0d561cbc0d0842f0541048e2b79214823f216c5fb811f19c1048609084ab024a048c5f4412197fa34840908ce484fb3c5c13e46ab84de40aa336c03300623f82331c2630b2519766b38c19023e33ba32dc4570e41191616182bf019214aa319c1c3205518363d3830b1f821baa00ac015105d182e00a88448b7f005432245b5802a16d22ccc0152575164600a8b0e8b0f00545dc4583802a2e9a2bac01515d1156600a8b3c8aaf005459a4553802a2ca22a8c01516a9153e00a8b968a5f00545b0452d802a2e0a295c01515e514a600a8a528a3700545434513802a29d2281c01514b9140600a8a8489f7005451244f9802a278a26dc015138d131e00a89fa895b00545164489802a283a242c015145511ee00a8a0488a700542294451802a2f2a226c0151791111e00a8b44887b005450b442d802a2b82211c015159d106e00a8aae882300545db43c9802a2c221e3c015173d0e9600a8b9086c300545c34343802a2bf219ac01515750cc600a8a64865b0cb460f8b16865b0cb400a8b1b0a7a416483d82fd0e3a00e489f8aeb066210ac2b383350686433c4f24343802a2c6c2a5846d04a21cf482c808f222d0cd658f8b110d8a13f49b04331802a2c7c58d8fb510fe2c4442086c515fe01dc356806d18390cb657a82c3131a2c2a155c06100a60f4a142c3d7065a0f4a135c285252e0aac183826a85570a1494b831122b60aac13682410cd90cb62869042855718cc950428581ca020418382ab050a22240254327983e00aa155c30724fa1c8a142c633009509ae0ef929f1da9095613682358a5208b2112c5a3227908363d685f48417005430542058a7a45d20fac05d1dc106d668585751abd06ce8ff91d0835f0214051414b802a2bf43bb8b34828b052c0a2418d90f2154c0c686f5072239020c6c39d25e9031e61c8de3018e32220bec01502f9056e0ad8a230d5e277a0adc6ad0d62279a0abc3070eca0564103415396b62a942218b588297483c0964145802a2082096c015232a46bc56740d3812618540fa40c9802a056a057c0152359012600a8b72805b3c7c7dd4023865a008a00cc2b702a5005602480190b7e00b4125866f002a034c10980af019214bc8b2921304d64cb4353807f243e196c52288df0b21032628180490b7e00b400a80d322222c341858c2f1b7a126c6aa40af809200642df802d049619bc00a80d30426))) (q (q (ReplayFast.packedGroup 6 0x52c0a9817f0cde406450485f50f5601ec0358c1682ff0c3c83d853502fe435c37f86ad003a2bec1a88a6282ff14d42249059011e0bf441b883f0f7a20741fb90a91d0a41d4238927d1401054e05e8b848297052c91b8ab48297112480b8abf0a6a007455c86ad0dfe20dc41f8e85103a41d48548471219e272a079c0190ffd02fe00c871d16b201cc05f9017154902fe38e801916b2007429e830b026e113460f831116be152c05f916101ae1c0205fc66f003210d44f985f5240102ce27592a880e701cc38e801916b2185452b81530032113400e850e80e718240398307016641ec0798611246e02fc55a40f3860e48dc55f80bf861e077c7688767247a13a43b690e4816700645ac861116c901ce3c386110c26297a00cc01900e61c4c7458851015a1e648e88a60803302fc365814b01e601cc7608019245205fc8be8f2b03661e3c3c88ab71d223a1405988b90286050438a854b08e2029405380f90c9e16e441d83e111263c545c684e508ce1f820bfc14b245203cc0398ec114c228d48ca88b91d223a1c238878f109e45dc19c89be829703cc0398ec1063a1e3c74883dc80e701cc079814b160205fc55f822304fd05fe079857d00e71cdc178814b06ba234457b922700e5052e07992890f1e3a441ee817f25121e3c74882ed017e0bd4944878f1d0a0adc18a8e2b0e26052c4c340f381e602fc17682ef003244fc26884710e32299c1968223157903ce00c831501e60ae45c481d5227e489c5cc8471157a0b0c27e831b130e43e4769878f0f2603e4365864f1d221d2c0a180a524e6281c876861c85731c6405f40f3803202fc38c873714ce00640d98b92803300640cf807b1dcd006607982b9003227fa15cc0f3140239f439b89be81e703cc39b80bd14c247443c78e851d2239f491b8f51028605043898715156e0ae42384313817a2e5215cc0a501f212fa079d13f08e203cc91b8019156903ce94c8311086a061415c80f30f1e3a44742927f02821c4c174922285730a9c15c8313148102fe2df92890f1e3a4405f43bb866a1fec1d2435d848e16fc17882c306361e3c7648e91062a053c17ac143015a2e3215ec2b5210503ce18d928905de2902059d19522b22e3a00ec01d03aa1c74059401d83aa02cc38f80b3003a46bc743884f21660eec283802a803b0754059801d07d603cc51a8a6914ce192430882bd24c626fc03d91d881e7075405983eb01e62af45d0830f03be14d41fa82bd04460cb2079c1d5016614dc1f58429057a0d742a5846d0a0e094440d883701e60ff417a8b9481e70bec1f580f287fb11245808a8d0c22498c85489da877702cc0ea83eb057a0d742a5846d04a21c7441b8537246e2e843bd85351dea0cb417d80f3858e3de4079900a86bb307c17fc71d00550af621084851f6907560ea827fa27e11c20eac1d507d6084c268815283ab02cc00e814f0f1e07545528a35251245dc54689cb01e61d120eac0b3003a053c3c781d504fe2bb41118a5684ff0fac00c91770aa210d411189be83ab02cc00e814f0f1e4a2452b80b3029e1e3c94481df253227cc18382bd0d2e188a0a7ce911d0a050438990b3029703e43658893012102ce00e83310b7e091c059852f25120bb40a592270f1e3c7419a40b38b7e02cc1e385351dea20dc7488e85028646bc38a80a50f8e0cd2059c3eb0e3615b4087401d829e21243a98791016616fc1799289235e14bc19a830f003a15040ea926304fe11c20eac2ff0b7e091c0f5847b21ba1dba00ed1af066a024c2df824703aa1d1c83a883d107e0eec23887810eea061400e847a8167053c3a9814101f21e4442483eb06ba155c2cc80b30efa456403f854b0f6d0d762b1871307fa01fa0a7c1eb07d63a6c86b814f1d221e3c2cc835d07d61fac1d2845d237a46da1aec3eb1d36435c0a78e910f1e166438e814f1d221e3c8e88e87109e42cc389807f0d96224c10880f906ba25745ad459983d60f1c2a18fb116024a245b282fd20b241ec8e180e1010a0afc9658b9d0a963ca20a7c14f1d36435c1eed195172907561e385bf0c323d6a0a7c5990efe0fac05980bfa32a0e92059c30b028203e40a180a50a8607ac7d8803f22b23d4403f84710a9611b428388930db2149c1ee84a7214602fc35386bb029e038438c832d21d61bcc300860501663c84503905103a9166674d90d70aae213440e85990c2a112433c45998aae21443cc91d1028602942a181eb07d6193c32b85990bb22afc5b287b520fd176632a871d16b5166633783eb0adb11942248d528aaf050407c8ea30e2642cc36583a511262e3a2a8c343065a2a344ed8a410e3209aa296c85b1022047a158c2b115c5140628082c1057614aa280c4c7056e13e20fbc0ff088d006633783150e460b0c18f878f1d22050428082c3063e1e3c74881410286029491b919506162adc0cf80ff08e203940fb80188a031124161831f0f2a20742ec87410f1e3a1474880fb0a0201ac034886102861c4c38a86510d9a000c3dc45018892468a0fbc44905de18548e883131d2e3b5c3c880a50c9e1dcc82881db03ed121638f845e88e311c459b80bd165d11c62388b210e3e155a238c4710909086e283821a890b121459c8315165a20ac29a82f11d920c6c59887911f623a6c77a8ae4890b155c38c8b37090a0c7c3c78e851d462cba242c3151055) (ReplayFast.packedGroup 6 0x7da244cf17034d0af627e82bc88bb0f8c452420783be0c441118978834f0c3c0ef82fb1f16085493592c31daa081c0d384f687c33ec416843a798820dfc6f9437d87c20e9c1be83931bf1115e16f8fd088a3033422e41458c8a3532066c5010a1e10ac22d8457028a1404064871b091201ac28984510b0e033428d4513819e0e8405685831f4e144a280c14508b60aa6064850112d90516297845b0c8a05140648ec4828b1a2429782a908ae116c0a283110e7d051622d852f0c8a0512297d0fd0552116c22b866f024e44fc22385590f6614a228fcfe91fc10aa6154850f8a3e1a24287451f88b60c8a154c45b01920c8c1548689252d0aa676287490aa60aa429541b3859606140d9448989b612b424487b30879143e18781df24d61a3c39d4505815a3a3227dcc4b018a381a279c31103be3e5213cc2790bf212dc2598d2689d313a427984b70976335a279cc99192d13a666d8cdf096a326a15dc8c325c50ac615889e905522762158c2bb056112fe0aa8d4c890b02f4289447b9b0e0e5c6b74471981e305c1be8c1086130c24384861e817f14dc23690a3017e149a237c6d100fd11962328c3f071237da232c381073630f2229cf3511cd113e2a591f0889b10742da444b883a0002202c405080e04d2224c00506b111162de84451c4612ec7184445896a1b0a1f6c8bd1e41054e0a98c0c85ff0fb417f43c987920472221c50b087301ec60544298c4218a2210d02d20e2466c07a43fda3ba13ea1fbc6890ad10fb61f68d351cdd0fd629b90b887e3323c64184b519150fb625a84b31a710f866fa8dfb06f638221d3cdf3070e37ba1bbc3770bc100661d38018872b0e5400c4397872e00621c9c39300310f76222801887b310e400c43d7889e00621c8c39100310e3e1c7801887370e6c00c43a589e600621c5c38b00310e261c48018870f0e1c00c4385870a00621c1c38300310e061c0801886ff0dfc00c437d86fa00621bdc37b00310de61bc8018873f0e7c00c439d873a00621ccc39900310d8e2ef801885eb0e941b141dd9e3e0772000c38300010b060ef87b4852f152c14b42b78a820bd2112c5c90449086e10d857e853f067c14f41c58c820712156c2c1056e0ab44eb43d38a7a20140198eb2878f168443b438d999648b464a427f871a00620d8c27f03610eee6f18de90cee379a1d2c6e91a6612ec73641b5836a49da17fce5d1caa34b427084b705fe02421b1cd2b1ca212dc72d413f827e149a1b0c3d502961154803435f815602b44e6435d8caa284a036c06d00310d4631086d71b36440c1f28874868706f42b443399a4638bc08d8c54863b19c418e8796866b3e143774331987e310c33a8c46863b19c433a86771c2506f62ea80630a960dd2090d015037a04846a641539bca046c68941219e2a0ea42ea836304be3c541d58121024a3552090c1211e2a0ea42ea83631b91048678a83ab202a06f42ea836311ce22140058bf6823f006422082d700f6054a08ac121022a047a18ac5db00310c4e0aa82230881007600e8d5685ef4454790412182421d8c08b811b17dd0bd635a846e857318dc08e427f84fe0494471418d82a6006208ec18d07b2006208ac115023a04645f9427f98de04746004237903e19ac1ab421b8a7603220ffd3070031077677f8fdd044d07561af801883670c447c1400188a616d43e480010f3d05fe3688dec82ab0b1437a41538eaa43fc62683851c3501be037801882970f5c37c801881eb0f4c28f801881e70fb400c40bf8112077204cc3030aed01ce2828018803b354c33a8d5a8033007400c80990e3e1c741898ba0803b006404c871f017e007439b8073017a03cc5334073803a1cdc53082f7017e09fc00c82fd219e01ca079c0bd232a2e64225875280e72e345008073172502fe04c801d0b66152c10d4099877609fc00c9263003a11ec035807b019216fc2a387370b26301c0aa8330803300645ad91951d0e213c11b8019003a026400c852f0a962d6c00e80f316c61c6405f8b5d0a0e47c41f2844d015a3a2c3658211220622f443a8f210f0603d441340bf803214bc0798b630e322d945ad90a723fa20da04cc73714ad007600c80bf16b200745ad801908862a9200ec0bf0132006400e8b6316b22d6c0a58a570e322d9429a91950ea63a6c00c8b651dea11341118aec8297006405f8b5b013200745b18b59232a1d4c3dd918b0e322d9205fc0990e3e026417e853d003a2e2405f81eb238646e47568abd061e447c38e864f13562e8205fc01d1712026483d8a67017e2af4187871d03be3b445d085350eda0fd457f40bf803a2e248d787570e6a4aac5c94099803214bc04c8335061e0d842df80bf0a6a052c19881df07e9052e0648619012614d437e87470e0e20fc3de9189074902fe00c852f003a02fc0874099803a043c04c8360817f1c6c1e34099803214bc2df871b078e14d43a84073858a470200ec073003a091c2df401d80e60d0c03983610132007441f881d106e3a1400c852f089242a491b871308f60cd493186d28133006429786110c2a0f1c1988785246e11c419a830d013248f200ec07306c219bc7ad83c708ca112400e854f0d620fc46c4407381e6416483d803905fa02fc039866f02960c3c0a9801d02fe1b144438d9d0c9207fc1018ed10ece48f4872815682ff01cc05f80f305fa)) (q (ReplayFast.packedGroup 6 0x35c00a820a81131424036406785fa0224867806b00ce029404480d7002a032427c84ad0d5e35743628e8b0b121b2c0838814812f017477b40678112035c033906721fa02bc12f408981ae0054044806700da0ac404b810f01763b440d38dc91eee0d9c3d6814a821f01b41588c8c812f01b415880671b924bfc7828109021d022617e80971f0204940448f1300c2035c033801500da0d1c32d83d0824b035c064409781ae03247c08e7701ae005404b410f9aaa046c67d4097812e043c36281511aaa04941b38072824b1a6c270410f9aba164490f806c81af14f403681b70a162394321854b021e01ac82c907b007200540df80d702323bcc7898f93061e35547828669024a35a40b184fd06b906fe6aa811b19f63c4c007832b1179035e03681b70a1614f42a5832111ca043c82c907b0072019c17e80d704ce09640df8d5510b235720dfc4810dba1a8404540d781ee1b1c06b808a836f043c00a807d0055043e036806b20b241ec01c801505fa0c34087850d0a1600ac19282cb058e1b140ad8f9302023422087d0df058e0b2c036853d00d6416483d803900ce005417e81b7037e21fc2a586430d8e043c6ae815b094a0ea48518293042106de83d905908aa025c12f80b7108201740db41bf805613d46aa411980ce054c08c86ce821f00e43628493021e3d04293410f83c21eba057c0af0366043c0d9936c821f043c00a84ad09f21abc26d861324c104b627081b500fd02be0d9810f0bba01ac6ab85f50796302a00ac015066602bc0ef81bf0e3a084c0968641061e1c6c6de86eb1de6035c0ac8461034e12247ca805d0b86140a057c0150a920bf48dc871d0666084c09687090e36043c06480af23420f5c7a2921f22c10cce05d8014816305940c38020815f1c6c38e80b10c15005638e871b021e032400a8213061e04b42fe80af043200fc3238d3d07420ccc89f9263088d0e8617e91a484333e2c89d8f68815f0c3c38e8213025a1c6c31e863b1dda217a00ac71d0e36043c057801521d102c6064810f0a92202c34f80b1193e449c370830b219e34f48d0843f066502c618580c9219e0e82041c0830c6a04b4109832281070c2c37e866f024e1bac2a487eb2386020c1918213025a18bc1888f31043209b493c404b8dd6152418580950e4e02c4025832281133e043cd8f92810302240408efa819f01b4067450f88ea476a271c39f073230fa1cdcc431c020e6c70444299f8a10a21aec35d1441134614891f888e30e6c1c0827f18b511462fa81cd0de5105e20b8825082a440c1f1858b23b506ce38f816f82de0ba40d9416f88a24ab42688471019a10ac0b744d1819a01b20d9c0cd00da11c4066842b09c605be0b78689036613420b7c0c900f6033c0b783a1874234f2271c42b037e134605780ce88fb46547a8844688e30334036842b019e02b489f844685f3077c2d38226859b2214629401988fa0062024c0c905f21c946de92a9059a04b43fd804885f31c946de92a9059a134409642cd8616152431a8e68827f37cc27f8df88117022c09f416385f20b347418163260a138c7c341719912378c0618cc282df404482d817102de1e2423844f780f601b460642b1819a1182156c2ad05610f7627b83dc893f0fec020849f25c5140e07a87a30295118e343845e883317d40e685ee85c30f5c170437186e237c21cacf771dee10621bfc37f1c7631741c48e3286ff118c1ca837f1c8d118e632837b18dd0f761ee8e3e839b07346a984630bd601cc6aa44638bd217ac2b38462874f01cc1d38df88a03135c84943dd9c960dfc639437198260dfc6bc433f8d5e0cfa0e6c5e90bd614040e682e187ba0b820e6c1cd0b42353a13bcc0f070a35b2126c391183107362f58379072216742d0842b0bd214041ec84150b46167c2b7824d039a34f2126c39106e2302a0e6cdfd187a07340e380311eba37846e18d15049a09dc1968b47260a0652280c5eb07ad13de27b8379070a318a27bce39072231aa179c2f31756185453c44d590ee127c0edc56f03b6003c790448589fa2dba139c27305ad11ee607838f182d0e5e1cb847b07220e3c62a43979c3a31441cb8e2888f731341ce8e1e886f0e446b9442f98ee0e1472944238dbe13546af441b9cca0e4463d4393871e0e5c639434f869e0e4c1c3838b18ed0e4e635839f1ca50d3e63d8e6b07123962184c30918ee318c1c98c7a86130c24721839f1c890c261cb83951cd50bce309861114d509761708bcd0c3229da045c08b0a4d094e1298c6b18ee0dec631425384a6390c1c48e3884a70e541bf8e5283ef0e2c60941db8ae20d3c1f441ad88f6304a0bec073182904b6064830b0f4e1a9c0968323035a1c6c37e866f024e1bac8938dbd01c219144b6817d030a0c44322852b0a060bcc38b8c1f0efa0244129823305d6020c43a82a5086e01220bec0c902fa1bf433781270c8a20b44b641ad8e4e043c191812d019210bc08781ad03b6032401f876f017a498c21e41db890a043a0d6c7a7061e043c064830b0dd636f4047825d05d6076c0d681f70f0a14a20fbc2f32332439c22341ada27e15d2096c7a70616032437e81f70cde1c6c09386450dd60254025854508360bb418d878f1d2204b2025c1ad0b5a012a0fbc727021e07dc05e842283ef043c18781df0e761e9c935864f01920c247ab80bd2532) (ReplayFast.packedGroup 6 0x159c349409b88ee090c352906501bd01c60c286de804b00340c3818502ca02c418381df10de0b4401280710a4a0bac110826908ea01f2038c03f016200340c28189030e059403886df0bee026c8a485070a160d6403b84190ace03d204dc03f001a0c1c0c280b102ca061c03886df0a9614f404d926909b9026e01f800d030a1b7c2a580b105a221bc0b284d90d560fbc0a94071807e0b4443783070a7a49a401f807d0a96137c272850b00ee23e2012c00d030e059418381df05ca145404a400d832e003405882d110de026c0388307004a054c7df814511ce00340868fbf049601c444d8f13212a1b1c0b34025816200920cbc00d01620b4403881d7032e17b4012c0250e45065e00680b105a201c4437809b012a23bc115889b02a5062e85b803e82cf00fc29e806504560434820854b0a4d047e36384de82131a5407940af80da02ba04dc00d016221bc168809b00f902be0808bfc813700fc00680b105a221bc183853d0272026c09b85070a1621040df4071807e0c1c29e8071015e01ec28687e5026d02be01f80710212142c00680ae821300fc0b28071060e077c29e932b00ee08ac1138137007e0b940088165004a003405880f70a0e123424d82d10dbe1a9408481cd04da2022084c1d102ce09b47504071807e01c4183853d027248cc1158109023e1cdc012800d016205fc8a781c901c905fe34092a6823f0c1c038800d01620b3c90d805701c9042602b8ee081cb21bc0814071807e0034038853d0a96025401986c709ba137c1f7887f20dd025601f8307216d01c601f83070a7a12746494025801a0094057809500e2324c06a8dbc812b00fc13785070a16025403b4071807e26dc05781090a9609bc038828326561c3a038c03f04de01c40729327075e0d940c540e5807e152c29e80e4821300fc137807b245e01d428580570866476a057c0b105a221bc03ec09100a31b7c0bf4025801a02c4012807d0121009601f8051004a02c44db85070a160c640578567023d02be01f80510a16141c00680b105a21c64183853d03ae073c10691150e5604e2028c03f004a003405882d110de26dc183853d0206152c02880af0e0a05940e78197033a084423685c50dba3fbc15b87ef10ba042400781c4833b00fc2a583071f264c8410187a724ea1a720cbc03f0a96143c08a90a301ed040e048810d0dbe1112057c03f0e3214f40288705033a065c10880fc80a300fc2a5853d01e60c6410893270656003c7554025807e003405882d1136e1c640f5853d00a202bc18c8fd707560d341d481d7008605ec43f82d110de024408686df0952009419c85b71ba902be01f8051001a02c4168886f060e07ac29e80af0b6215bc2e385d10b9a0d940eb8091021a00941d8813924e208aa012c1150f9a0ce43bb86d10b1e349462c8dd5020600920c5c03f0a7a152c1b3818b01cb222c28b8518815f00fc0578051001a02c4168886f136e14f4072854b06ce062c445851722c1062e01f854b0a7a1af423682b72246149c0a683e702a103960868152815f00fc028850d0a160dd404ac01122c1014601f800d01620b4443789b70e32014405781f1012902be01f805105a221bc38c85c7012b117c1cb4051807e0c1c18c9167046d00360578431001a03942519161007e10c40b280e5252e26dc183871903be0c44798809503ba201c15081c305ba00fc38c83070a7a01448b4818b027204dc22f82030a1a0d843d341c38396170c234418b807e03d41428236801b02bc893800d1b7a02be01f83070a7a02bc09b40f387aa03ca0b7c22903ea089a092c1190249043e08c810e82bb3c3c01f40af815e00fc006809b1e1d05160ef90af1da902fe25e803e812b00fc2a58507017d003605882d7007e0c1c29e8139012a077c1888f310452089c00682a1053608fc103863100ba0a5c7fd40b1807e0c1c0ef907b0e3e3b4439b871d016243f40a292951dda3dac81b8208828b0c1c0ef80b10bfe3b42058ced105a60c3c91e803f20b20254187907b060e077c3b380b0827b06848908dbe824f0474064d011184102262328c41070a37e2041cc3f1bfe0e7c23293191c01012e6e081a3187501268388efd2336052a01fc323009200fc0648f452586147c7bb805100ce302a024c089007e0c3c06482fd1ee601240ae8f6903de0b4a024c089007e032417e8f7302de097c33686330456193c342829f009243f491a847c8093141421e403f81120124064803f05520514168804b00a20c8c0f1872480970aa401f81450386032416880890092012c7bb82870a86115c82f87e3026d012e044803f0092012c03b80cd055205140e18543027246d416f82e3014a02ec91d82288097001c0028031074500fe06486450112012401f82d709ee3034066806b1ac213e426380c505da0c5c1fe878f0a123a4409e8152807f0324322803f00da303416887250112012c041403f83c20324044866f019a17b46e4818b0e4a1bf401f804b024d062e0ec81d305a206140c58e0483c3302c044806d019a097a0dfc06d068106de1cf8dfa834f04d409b8307022102260448726824b0b34601410f97ee12840a940d789ea340a057c73704d5019e03380150056040406b806700d6005401580af0192043a057d0fd015d043e27c84ab095902be06b80670c15022600a872080cf035c06480670112)))) (q (q (q (ReplayFast.packedGroup 6 0xb8689f8b22859b0b0c45342bb82ca3bfa159cbfb00d60d7c64a418190e6060445340c397b20ebc9af83f101860e3210fc1f3043d06be36f86d105f20aca0d5c1ab035d0a6e41a8136850b09b43c6821e84ef0aa4359814a83ef067426e8fff09bd045e08b81f684a71b7c2e586db0d460a6a106c0e5040507be10682e10856005460f81ef00fd0836170842b064e06740b2820c822f045c1c2839d1af906be3c58c24835b06b40d7847a83ef35e40fb8d86849f226405181c8838f071c3d0822a81ff040407f8b4e849b03940e882fd10824ce2078c46d033a03c414388748423469c37384ee82c3493c3bc816080b7016c05b41678a2205760b3806d02b906be0d6839d086d05760b38438828f122c0ae8fe71132149c01e81ae822f305c1c18c1082270dc413b8379072230f2062ccfb022633aa026c03d0599004e02680c500260e146c44013802635fa026c013018a0f7408b8c6b18e60e042178fcf009a065c0e4803d0575013600980c507ba045c6358c73070210bc7e78edd1e6e060c03f86d50cba01341499352822f0314009811718d631cc1c18c7a822f045c1ce83851cb1045e732838b1c950106202810f03121fb424c840707f6010413e40c5823e004c129834f077e072407b849f078d010602080d91d65004e0098337018a0c2408f80c500260e4c20d40c5802603141268d88818b171c014c6910831004e0098e0d0052045c98c8f23000a4b8c12183fb038900a60098e450b8e045c17580131c8a171c7dd8cd30052031471f41179aea13fc0ce83210442001c0028f21097215bc1a9848f042100a60098c6318f616842e38029228a0d5a014c5c70b424c647918fbb000a2f941ac824307f6100463980c317b5004e0368c63002631dc1cc8c73005231fc65c8bf5049e02c41fd82f71c2a051c0ce852709a6045c602424f8b56093c1ab8007000a13fc25c828485ef02c41fd8500828f01fc82a84b7180900a600986f118ed004e17f84cd00261fb436a401385fe060c81e8c2b0b1e133460284cb1c2a13040ce85d7081a2f6c78a8029186e004c0a3876b0ebe057c12386e518fe3f2c17b42ff85fe125c18b8c7e864313547a3431785464d0217fc36f06da15bc22442f985f231b41c38c7c85f30e241cf8e5a85d7054c20c42b585860ad459142dd86221d6215bc2d70c7e0b52044c1db1dba052a041c089010506de0db82b6859f3c5417c41b7859e0e240db42cf987a0e1c62142cd80820722165c5c708310b1e0ce846d04f904fe0ae813f188638241c482c71bf504fe0ae8337027e31041c38c3d058f3c8427f8061033a135c7e1413f82ba0e7c1c5813f1bf2067426b83ec856f3824620838b1bf10ace63c8e6d0716395a125c8330035076e15884ff08da06740ae852703b60d5c43b800504950ac679b8353119e0d542b79145029509fe0ce815d094d07561d281d51c8d020613f8080855b1a2c20a42a986fe11c41bf82a918be0de463342a986fe0e141c88e34843f0534136821e80f300dc02b83af00f10a7e05680ab15810a5e6e581a31889082e2d0820a8497057412580070fb10a1e0588ece84cb067420c845104c90a160ce848e84ff0a141c0827f1bdd0a166fb837b1be102066fc8dff06f237ca01fc081007d0a0e20b803e84fb159401f427b87ee00fa135c443007d099e17f803e84970fd401f4243889e00fa0dec1bd007d08fe472803e846f0f4c01f414f829e00fa110c42d007d084623f803e841b3e2401f420b866a00fa104c411007d0816102803e8407190c01f41f58eb600fa0f8c74f007d07be3ef803e83c7224c01f41e191e600fa0ecc87f007d075e108803e83a73a7401f41d1a0f600fa0e7d335007d073682b803e8397416401f41c9900a00fa0e2cfb5007d070e364803e83833eac01f41bf9df600fa0cec54b007d065e2ae803e8313156c01f41838a0e00fa0b3c50d007d0596285803e82bb14dc01f41598e3200fa0abc71f007d054e22c803e828b115401f41378ad200fa08fc567007d043e2b0803e81ef157c01f40e58a7a00fa06ac53b007d02c629c803e815f00fc2e7853911fe1ce40a6409b9fba3bfc11540958b8e3c547dd822a804b30f4616804f0b82060a006c03f0a72170c13e4009807e14f41838137007e003418381df00120c443b3862a8013009405882d700120ab403e407182b20572006c03f012a21040588025001a063c15682cf00aa017c03180090122040c28680ae801300fc183853d026e00fc0068009000a018c02f88410d8e141c8ed4009807e18ac012800d060e0024008847501da035403882071fb501c601f854b0ba617542724025807e003429e8165030a061c012824b00e2152c04d82b30b02039408785070a2e03da087c03f001a061c0c2802500e2026c15980e51e2611cc0c48fef02ca476c087815701ee0484332410f807e00340c2802500e2026c15985810a96092c29e851681cb00fc2c0854b04960c1c29e93210a2e056204dc03f00e200340c3818502ca0c1c29e809b026e00fc2a58f13023d026e01f8071004a1c64006818702ca0c1c28381450d8a49040ac80f7264101c601f8f0f007e00340128071030a04340c3816501620c1c29e815901360394168810e81cb00fc0c281870c6601dc22d834301c9026e01f8719013605160c4827b229e0704444803f04da) (ReplayFast.packedGroup 6 0xa40ab80b9007602c40cf81bf03820f940f992eb06d204740c3817a823b06fc0a283b9041102e605c803b005205b40b58029017200ec08e816d833e05141d783b900620f22090c0b9007604840b5c1651dfe3082090c0b9007600a408ec1e1037a308206fc0b101bd02e601483ad0b8e0514058819f0172037e0a68e710c4a17c205cc3b7075a05142ce883503c100ee0cf803b005206e4090819f202216bc8e6403b833e00a40dc8121028a05b41b4803b2582047201dc19f0ade0d941b4803b228206fc1f290370baa17340a280b1077202e404c90e08173067c8a081bf07ca14940a280b905ae0b540b58d3b051636ac01040b9842a02e45ec403ba06e05140e0908b118e00ec1f2817502e6008412b88cb01be0a2c086416d833e00a40a281b303720484058814d0b52070441a8201026e05947ee816d1dfe062c0fe8f690d2d062e2d481c1028a067c100818a82db00a40cf80b1028a06e409081b3029a16a40e08835026e05947ee83b9040240b40b6818ba1c2098c0c5416d833e05142d481b302da0b5c0ab914d0cce0c7446641b3816206ca0dcc1450162171c1d685a3029a06ce1f18e712282192a090c19f0242015c9604121836600a40a2811d024236fa0d9c0290772059477f8dbe83130534278817280530624014819f19560d8c0378c42831300a478a819f00f630820c3c09905ad00a60cf85c70be6168c0148fed1e2a2a7c16583d9003d04d609a839a82f3161416b415387a20aa209fc5fb036904d62718c41073a37fa099c0b106ea053400883e32489043e0cb840a8213044c16581ac820b07bc079c0b1026d03be2b9926c81d30bcc12e40cf8da2223a066c4b1084502de0808f54812f0b0c15f8aee803f007c0ab8087983e024200fc077038a007c0ac82c3012e345c043409780ee025c0ac801f01ca0764161913f169202dc066831b1da643e43c787950c9e1b2c74887170ee2050c50d80a500de0d8c41d8179037103360ac82ed05de2c341118a78816f039407c8105020e261c4348822812f007c8df801f00ee071404b8acb05e201dc0e282c306361e543b8878f1d0a3a4489f898702861c4c38a8b4101f20294365864f0e2e039441d8a1303b205e403783630371025e914801e810f2b4c8df8aca803f05640ab807716ee03940438fb1040a0c0c5b780e1039a007c047807f03b201b404b88a701d1025e0ab80871f622dbc0ac8b77040a038400f807f0d5a0af4591807701ca0764036819d026e10d4135408782ae03940ac8077010e307c5b8408796ee2bbc35782bf038a07642428b6f0d8a14cc0738d8d067e0e3c1a24085878e04ca03bc157019e033404280771e2a021c04b822a810f054c0668fcd001e3d0a03bc11f01de01dc0434085823e03bc03b8087010a033c06680e50a4e067434a4085816e047c04280d90a4214740778077019e033413d869101e63c5411592c300ba3ddc75940b7823e03bc03b80cf019a02dc2368691021102de07b827c810f1a440794085810e043c0c4813f00ee033c0a98899049e04d41608205001e005c04286e10a4e02dc29682d720be0b4205bc4c50215021e067807701de061c0d98059039202dc7a28761010e0c44114828f11cd07260c380cf00ee03bc0d98059019a08ac425845301e506ce06686870cc20a74079418780ee006a0a3cf07045a447c17180a3026504fe03b813f003604fc961800501de01dc06788e7225e0334425822b0d0e03ca09fd2c3000e033c0a98189028e04fc7df84c50622079c13e413f827e4b0c03b80cf0a5a061c24181af840a0b5a0c3c20505a1051e09f92c300ee033c066851110660574296848307c104fe961800700ee033c0a980cd027e06240a385110f7e1b7c0ae831104aa079c350827c828f06240a984c3099e14b413e83e91e8616042bc86050dba0c441488230827f4b0c0778077019e054c066813f028e04547df8299102603cc231822a828f4b0c00280ef00ee033c0a382931f7d051e0a980cd03ee14941b9847301e6118c3468285045613442fb413f80ee092a092c1d31f3a075a077c077019e054c066804d03ea03bc1ab80090ae2051c0c38491024a067416381af1e820732092c153019a07d403b80cf01de00240a38187092201341ab8571012204940e6813f035f0b7c0a980e5058209ec293887d045904fe03b80cd02a6051c0268edd06ae15bc0fa8523027d04960668153074a13fc06780ef0012051c0c3804d1dba039416086e102623c147cb812509da06ba0c3c04d0442072430b801a828f054c06681f503121fb40a34077859a1a0c0d98077021e033403d80cf02a6061c95882c10f9600220c3c0cf019a01ec3d08267030e115c0e64267836601dc08780cd04cd0b360d98077021e033c06687a104560154133cff1249204d20d9c0cd00f6033c0a98463038d01de06780cd0f4219640a981b3006e0bdc1ab8077012216ac3df805304ce357c37282f48367033c06687a10cb20df2067c1b302a60334036842b05f2033c18382cd0196023c0e642cd82b219bc05588a710e622cc5608535059a1e3c3c88e851d361c5438992130fa64ada166c8a705e20b3418d40cf85f206cc0a980cd00da10ac78c80cf114e28e4560809301a21d041668795220d0be6066806d13210bde467827f830609fa0edc11d03b6052a175c3cd03c1)) (q (ReplayFast.packedGroup 6 0x40446a1810105660bf41698259061e246c0c9853e8063419c05888d703960364200803080670744008402f833e043402f80db051e3e5c6a190110086005417d91c6804b000400380130692067c6108dbf202240dc8e640118022067c0d7801c8023067c0098011003a0b5416b82390002001c1a487a9206e098461085ff051e3fdc144821d0c061afc30687228023004c1a48165000e067c0ae80010052007c017801102f606ac39782d702b20c0c20f86c104e6069407580bb08f209b40878692802300bc0098165000e067c0ae800100221a4c6a1819705aa0a3c205847901b20092008c013069205940cf815d04da02bc2dd801108f2065c206402f80260d240cf9011005e00cc05080ae806718e40038692805f18e4003869302b205940488007000209b405d81812299004e00380010052045a003c19f000e00cc0178fd90b92007c03b801300020f6454f402f833e001c0198077000200a4089400780d6067c7d485f502ca00bc048801d05ae091c376801300020fac391828d2196001c69e8c471876008c0b082ef0046007415391dc805f067c2fa8165028a1bb4009800100520fac01f832f0dbe3ea401784211e66016403f810100d62fea017ca9f005e01ac625402f8faa01ac6238673005d00fe0cf80150e6e48642fa81450dda067c0ae800101620744420839504bd004e0098225007e011a009c03f033e0004019868b002500fe30485a3033e012c2fa85f1107200fc0a281650b8a11bc3e1404b82ba01dc019903d082a406c0fd9180806701dc1e08032807f168c000819f0dda17d42f88225107207040a281650b8a00fc91f901b065e08543ea80bb00d613ec5f3404780d6067c0ae800100520fac61e8c2d188a013c2d49141008e073c81e9011078219043168c430d8207b402585cb0dca312a025cc43187e311c198844c808f00a4000819f0096011c03b80330225012e07a814503fd011e0cf808d0be900be337842b01ea014c0cf85f51a7a012c2cd924f005e1e743d282971eb216c40238c3d1ee230b2023c1a31b8600d40234053833e19fc41c8c451b96168c0d18d3c807f067c00e82d71b621c8a012c0c51815001e0a28001033e007416b82d5062208e475b802901ea001c20a901b042609d41f58d3d0096493c3ce876900d60092003c19f003a0b5c16a8311000208e40a2802901ea02c42ce867f000e3f8c01f82a500b202640008029017e05140a9819f003a0b5416b8239062203d42ce8fe3054a037405884030063065c293401d80d60b1461c8001833e0484000803100f6007401b8ff900fa27bc2fd801f0052014c1e1834700aa3fec349840f046d014e00e819f02420004018807b006e3fe40ac815700fa27bc2fd866f00520fac0c08cc7192a12ec6668cd11ff6014a03ec0910e3600aa02ac27909d2107c36884f51cad00de090811d006500760cf8001005200dc00e805513de01ec09083cf068e19a411b840f06390156018819f13de17ec00088cd006e01ec0148121003a23548158ff9079e067c6658c95198e027c07f84b50086351c048401d80aa067c01b8121003a00043344055833e00047fc807b078600dc0908029119a19a41f58ccd00a7333c6628cc90896331a01bc19f0bea00dc1e6819f006200a47f189ef027e01fa01bc3cd033e047409080b10b3a0a6a019c5e30bce037a018c031033e059403d4031833a067c09080f2801b00cc1a5803111aa104c13791cd08ba1052003c22b06220b62000c007000200dc0cf8029024201ec81580750ad60f0c1a4822b00a609b40b68091036a0b743714007861e000401b819f005201ec81580750ad60f0c0ab80530eb204b2000c19f0002001c10b81ca800f00040ab8001033e001c8ae84af03a1001e0008015033e04840148001001a05ac1e78165000e08647784007833e27bc2fd830f024202c420a807f006240ac7b4845703a20c943318101016a34f2000c16b0052067c090800d079e05941f58007082a00c410b8c81205608ac15580011ff60ca2000c2d502aa379c6ef8de11986378c1dd841f0001001e0b580b9000d00d66e1841d1b99001e0cf8029001a04840b583cf000e01540ae845700fa0b5411c813d00ea00d42d287090d8104f60cf812102d600a400683cf02ca001c03e82d5045601541558ffb099101f6003816b0052067c090800d079e05940d081f9258213cc0aa807c80ab067c16b813c800f067c09080551902001c0ba82d7088205c20bad1ed2055001e0cf902b000e016a0b5c19f00f50036090811d001904860a2807a823b0f1403d400d801a0474090822b115e172418882348243085c20a864b0a460bac34585f4801b167420a82171902015411588170bce003208ec26d001902e601f8e9880f330f42598c4a807708ac188822905d207947658742805300a401d819f00f20482046c1451b9100ee01480b9033e023408e803b02ea05ac1dc8c2082eb08fc77f416d816207620b5c145041206fa08ec5c7075a3d640e0408d817200a40a2808d075a0ab2046c0b9005204741a4813306ca17540464133816205341f1861a811b00a408e8347069202e40a2808d218a4d34099408d8052055c0cf811d00f200ec0bd82d505ae08e41a3834901720564360834b07fe07cc2e8836902d6005c43582b70e860b9c05d808c82d7067c0bc817a823b) (ReplayFast.packedGroup 6 0x495c0234021804200a2035c0210595002e010800a80cb00840f7406380421062030c02102c5003e007808a80bf008409140238042008a02ec00f0b2d016e01088cc80b3003c1284057801e09c202ac0210c91009e010802680a700841964051801e149a027c0210cd10136007813680970084007842b02090126036807b1826047c0be4037823e00da023c06702520742021c2230011010600781e0806b0d1c0a2921f006a1fa4121403f82ca041c8fb403d80421c8a01dc00f038500e60588282804b0c4401240378042042200fc01f01d100160028424806b05942f24033800a27f2018c01f14ed00be00f8bcc805b00142fa4025830a0c0c0ca82c9047213ac0b4887480430564193807701ca07640368077003e02b41ec8c130f42329a007c19d00fe03dc080819d004a08f412f800f033a0082012c19701ad005e0808cfa801f0674043400d80ee0ecc165400582ae00cc03b80e5001a003c03d8005005a077c0049173048a00bc0b38025059e133400b82e500720dac34b85f3072d0096019800d001e01ec002802d03be09140124017833a130400b884a805f01dc0ed802f1e46054a002c01f001a003c1ec807b00ee0c2c18180050062076c791808103aa0ac41e38125012100c6181830b003e003c1ec807b00ee057416b84410d8a3144716806f02b5001600f800d001e0f6403d803300ee0014017815d02ce0b5c220884106aa06342668a54805b0034072930b005900be002807703b602240a98f1500ba2152016c00f00f6003403b802d03b63c8c0408277010900b6007807b001a00cc03b815d02ce22340e68f77005a3c547e68f2305461334313883b00760b541cb402d801e00340ae888d00f6009603b8112802f3bdc293400f81ca003c101803e801f00cc072800f004a005c1018eff1e063b842aa4025802e003c019806106d2018c1b3809b007e0c441298486802f003c00680e500660b54188801700c60d9c160816e802f0b5416b83030066003c00680e504060c4401280e5047a20cc0858f97051e089c00b813b03be028a007c20d012200340198077001e00dc01a815302960c443428041005e0d6c016818f00ca4a549598030805f4b0c01e80c2805b00cc006820d006e00d41888077001e052c342804102a60d6c0218147022a3d14017802c808700cc0a880ed03ca241c0184041847a20cc02c8f97028d00de106800d01ca00cc0ae803f008600dc4198fa50082002430b404181ca0b040204043801a00cc07282c105ae0c0c34b4037806600fc00680e5058200dc22080418606153201bc037012100fe04882d502aa014201bc10119f9003e1068091001a039401989ef0bf6003c0ae82c1046e069c08881310626040434b8cfc801f2f841068033006a0c440078685045a4574171921a801f083401a8be1001a0394019807711aa40ac03a800f08ae13cc8e1402da31a0b5a006c03300ee021c016807b17c200fc0b28037008200341e7902b0692210a020c07b045e015c1b28c8103e60702016c087041a010c0198087033a039403b8041035a045c01684c1081a04e2021c087006601dc342809502260134105404180ee04d201fc087006601ec4f78be1007e08bc02b809d2436070416f82e30d0208b201fc07b02ca0674239828700ee13740068875245d00ee01982a71f32055201cc033054e434c0aa403585aa055408140338176007c0568c9e806301dc8c682d70882031a016cf1505be0b8c0168456805f00f41fc402988da060c0368073062a09fc1328c7480330b0c18f87950f261ec43a5873309fa01b41eb8315025e006437d402586220dd478181dd05d21d0a010d08703a1007600f8a1880370c4433e4013803e2dd2008c0390166081c8dd400b833e000407785730016004400990110086006c180819f003a088c25f401d83520b52009c0f505760ae2008c00b033e00040778d4305ae0b54148801100261c8c0c786b90b0215ec35b821b08520c149208eff09d6066c01040138022067c00080ef1a8616042bd8199001e1c8c0f483050bfd004600880008017067c00080ef0af615cc6df82d70016059439186b71d9a004c07a8375000a05cc6104013833e0322005c00b0002067c0778dbf05ae00462c0857b0e46190410d400b8002067c0778126800f02c40ce83508003067c0148001000e00440058013028a02fc0a9814b0b421c442f890cb003a230416a80252022469c01d80bb229613f444a402585aa4a5400dc0bb01422f62009c0130017001c0588077026e001c0058029000201dc0ce808280170004003802900ee052c2f181530b4204cc200821f029a07cc1a580bf003e0044058819f03b21b6c34281590c0e06248d982e905ce0b8c00d8273004a0adc8d38a9f0016200c03f8035034601e2012c14b1e6a44b402a807e8037067c60491e7009100460ab802f004a00040038029028a054c1a58011017e054c0cf80150e2246cc018819f02a616842f8857921963f8c00d8d5f006640e410840339abe1bdc00a82a10eca06c408c87d5019e19cc20e8215016e22946024031833e04341978f9303a100be11f80258022067c0ab85f4802740bc008c001000e00a40a58145036d001e0008029000e004408f80f4802300440a2804080230004003801302ca00441a4819f02ba00940178033006201fc326873700b6))) (q (q (ReplayFast.packedGroup 5 0x8cc1868433001d002639b8065000e013c05d80010dfa3ec48338061019a012401581652442467c89f8a98800f000437e81df001200140e881cb061e1cdc92380eb04b645e40bf8906800b000437e803c800300140008a79005e44fc91b8b4900862b4a002c001002a16cc003800d00622964161831f055e3a543c78a4f014a3a44742814f02821c4c38a8a7101f21b2c327801909fa20ec93981650322270400290d8801b010c4db8009087605dc00682b5227e0b845a08b3b063e00642988e950f1e059402e80a51d223a1402c83db02821c4c23a826901f21b2c8fb400d80260abc01340078006001c009805b05b5001e89f923715522a64161831f0f1e3a140a7871315961b2c00c803f02ca016423a8070800700c491b8a38800300ec02085b3000201b4039800305de0b0c876899e800716cc0008013062a0f5c01092370cf60fcc554864f0006047c01b8049038e01d2001c0731b2200b403581c7074d00060b28003001a10ac03282e1002227d4000800b04de001a008c01305c248dc554831102ca00d40128185090a2dbc577809701ce1ac409590e301f21b2c152801b2206138401f824106ca00e2006c23f00060c2c009816501aa2d9c0498615008a0b8484e93691dae2aa405280a70152193c32986510622003402c800f0e7a0ba48a3842713e900361708b67061624a4233846d090a2dbc18c8e3b1922003400883bd01c633e2022c00300262d9c30a8093125203540f5804501f2011c028846708da12145b7831903e214c419e833b10622aa40a08f570ca6194400687530eae1ca43b987d103761d74069829502bd01160b280d5008a01ba023d1271e821baa022cb671252004c233846d090a2dbc18c81f10a6220c4554936920763b5c05380a907be194c00683bd01f6340a006c2e10d521b3434c90e304660a9c162824913e9000e0b282ef23a21e3c3ca8e911d0a1d04023804500b205040a187130e2a0524292847508e603e436585b90d9a13841b2836700720c6402683b5001a000c04980c1174613f460a400381f602a405380d1222e01a408d80030e5a07c46c8880d0b1a11ac1bb404d81aa013201cc165028a015c314809d0071011e02391d080df449c3758f4100a1010601d8b7723a21e3c0a78040808b0594025404180762ddc17791df012201140b281eb178201dc037804100a901de01d8b7705de477c048804502ca07ac020801e80df13f46c94045805e00640108bc0807700ec00a802f07ae01cc037403b807600545e0804509fa35540b2802a807700ec00a81eb003e01546ac4075862a0f5c6c3406f9aaa047c6a94047829e1e3a014c1012256) (ReplayFast.packedGroup 3 0x3d1401f80351eee1252003c001015a3a3400380430045001e3a68000800b000405680670396023c06540039826047c60a4001800e0014000803105fa44fc01390fd20ce00745e8876f00a50006002800300021bf403381cb011e307c004802b0e7a060c02580d080133a147488c1f02821c4c01580f90d96078a001c00500ce07446058003210e005c03f4003800a019c00080071816072c37e80091ab2007c309823f07ae012412690190005002602a805f081208fc0318074800f000437e803d000e0c1c07280010dfa019c0e881cb0e6e038404780650012032c055829f152244fc60f8535057e1abc8558a990056)) (q (ReplayFast.packedGroup 2 0x1e3c01f803d06163aec01180050066486c0054005800202b4107807f1d161b2c746864f086a0614004822a8007000405680bd232a08ec74880270f1e3aec0028007000202b4107807f1d161b2c746864f017a008c1888595006610d40c2803d10be000c41d80f101f9000e004807300da1e840014009a586) (ReplayFast.packedGroup 1 0x100060f640328005009608fc273802900fd00160008003087e01941ec842b015a3a3411d8e8b041e0a0401386cb00fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26274 : (runProg 6 (evenMask 217) (s26274,get4 s26274 0) p26274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h15 h24 h60 h63 h64 h76 h78 h79 h80 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u16 := (R u15 (R u12 (R u8 Z782 8) 12) 15)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s26274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,(R Z5374 u103 103),Z1138,Z1138⟩,⟨Z1957,Z6771,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u31 31),Z5495,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2158,(R (R Z6889 u24 24) u88 88),Z2158,Z2158⟩,(R u128 Z2868 128)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4481 u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1531 93),Z5615,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u12 Z2260 12),(R (R Z7299 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z960,(R Z4628 u103 103),Z960,Z960⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R u113 Z2515 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨Z1987,(R (R Z6794 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2760,Z7697,Z2760,Z2760⟩⟩,⟨⟨(R u78 Z293 78),Z4362,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,Z5528,Z1410,Z1410⟩,⟨Z2181,(R (R Z7071 u16 16) u80 80),Z2181,Z2181⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z580 12),Z4508,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u128 Z1639 128),Z5653,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2318 109),Z7346,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z991,Z4675,Z991,Z991⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨(R u113 Z2551 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z5433,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R (R Z6822 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2780,Z7748,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z354 8),Z4403,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1430 12),(R Z5551 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2217,Z7101,Z2217,Z2217⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4539,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1735,(R Z5680 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2361 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨Z1019,(R Z5319 u103 103),Z1019,Z1019⟩,⟨Z1858,(R Z5821 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4273,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z5465 u103 103),Z1345,Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),Z6842,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2820,Z7799,Z2820,Z2820⟩⟩,⟨⟨Z459,(R Z4439 u103 103),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5577,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,(R (R Z7173 u16 16) u80 80),Z2239,Z2239⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z908,Z4583,Z908,Z908⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨Z2472,(R (R Z7436 u16 16) u80 80),Z2472,Z2472⟩,Z3491⟩,⟨⟨(R u93 Z1076 93),Z5346,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1894,(R (R Z6736 u24 24) u88 88),Z1894,Z1894⟩,⟨Z2651,(R (R Z7634 u24 24) u88 88),Z2651,Z2651⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z5380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,(R (R Z6780 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2734,(R (R Z7667 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1391,Z5509,Z1391,Z1391⟩,⟨Z2162,(R (R Z6971 u24 24) u88 88),Z2162,Z2162⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4486,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),(R Z5627 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,(R (R Z7304 u16 16) u80 80),Z2270,Z2270⟩,(R u128 Z3195 128)⟩,⟨⟨Z969,(R Z4634 u103 103),Z969,Z969⟩,⟨Z1827,Z5757,Z1827,Z1827⟩,⟨(R u113 Z2519 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),Z5406,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2001 u47 47),Z6800,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2768,Z7706,Z2768,Z2768⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4374,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u12 Z1416 12),(R Z5534 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2185,(R (R Z7075 u16 16) u80 80),Z2185,Z2185⟩,(R u60 Z2949 60)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4521 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z7363,Z2329,Z2329⟩,Z3318⟩,⟨⟨Z998,Z4687,Z998,Z998⟩,⟨Z1845,(R Z5792 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2555 113),Z7496,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1316,Z5443,Z1316,Z1316⟩,⟨(R u8 Z2046 8),(R (R Z6826 u24 24) u88 88),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2784,Z7770,Z2784,Z2784⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4414,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1441,Z5557,Z1441,Z1441⟩,⟨Z2222,(R (R Z7110 u24 24) u88 88),Z2222,Z2222⟩,(R Z2998 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4555,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,(R Z5685 u103 103),Z1750,Z1750⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3433⟩,⟨⟨Z1029,Z5323,Z1029,Z1029⟩,⟨Z1862,(R Z5828 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4290,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1350,Z5471,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6850,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7813,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4446,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2243,Z7181,Z2243,Z2243⟩,(R u60 Z3056 60)⟩,⟨⟨Z923,(R Z4592 u103 103),Z923,Z923⟩,⟨Z1801,Z5718,Z1801,Z1801⟩,⟨(R Z2483 u80 80),(R (R Z7440 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3498⟩,⟨⟨Z1091,Z5352,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z6748,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2667,(R (R Z7638 u24 24) u88 88),Z2667,Z2667⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),Z5386,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,(R (R Z6784 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2748,(R (R Z7675 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z260 8),Z4336,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1395,(R Z5513 u103 103),Z1395,Z1395⟩,⟨Z2171,Z7009,Z2171,Z2171⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4494,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z5634,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7320 u24 24) u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z980,(R Z4644 u103 103),Z980,Z980⟩,⟨Z1831,(R Z5763 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z5419,Z1200,Z1200⟩,⟨Z2033,Z6809,Z2033,Z2033⟩,⟨Z2772,Z7716,Z2772,Z2772⟩⟩,⟨⟨(R u15 Z315 15),Z4386,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u12 Z1421 12),Z5538,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2189,(R (R Z7079 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z2962 60)⟩,⟨⟨(R u78 Z714 78),Z4526,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5665,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2334 45),Z7375,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3331⟩,⟨⟨Z1005,Z4696,Z1005,Z1005⟩,⟨Z1849,Z5802,Z1849,Z1849⟩,⟨Z2575,(R (R Z7506 u24 24) u88 88),Z2575,Z2575⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,Z5447,Z1329,Z1329⟩,⟨(R u8 Z2050 8),Z6831,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z2789 63),Z7776,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4429,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5562 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2229,(R (R Z7116 u24 24) u88 88),Z2229,Z2229⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4563,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3460⟩,⟨⟨(R Z1037 u88 88),Z5334,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1866,Z5845,Z1866,Z1866⟩,⟨(R u113 Z2615 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3708⟩⟩,⟨⟨⟨Z177,Z4296,Z177,Z177⟩,⟨Z1356,(R Z5481 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6857,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2841⟩,⟨⟨(R u78 Z503 78),Z4452,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1504 29),Z5602,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2249 12),(R (R Z7227 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u60 Z3066 60)⟩,⟨⟨Z931,Z4603,Z931,Z931⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩,⟨⟨(R Z1116 u24 24),Z5359,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,Z6756,Z1945,Z1945⟩,⟨(R Z2676 u124 124),(R (R Z7644 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5393 u103 103),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1975,(R (R Z6788 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2754,(R (R Z7685 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z283,Z4351,Z283,Z283⟩,⟨Z1406,(R Z5524 u103 103),Z1406,Z1406⟩,⟨Z2177,Z7061,Z2177,Z2177⟩,(R Z2916 u61 61)⟩,⟨⟨(R u12 Z573 12),Z4499,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5641,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z7337 u24 24) u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,(R u128 Z3304 128)⟩,⟨⟨Z985,Z4660,Z985,Z985⟩,⟨Z1835,Z5770,Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),(R Z5423 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2037 8),(R (R Z6818 u24 24) u88 88),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2776,Z7736,Z2776,Z2776⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4392 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 Z1426 60),Z5544,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2203,Z7086,Z2203,Z2203⟩,Z2982⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4534,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨(R u109 Z2357 109),Z7395,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩,⟨⟨(R Z1014 u24 24),Z4714,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1853,Z5809,Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z7533,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4262,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R Z5456 u103 103),Z1336,Z1336⟩,⟨Z2070,Z6837,Z2070,Z2070⟩,⟨(R u63 Z2801 63),Z7782,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4434,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z5570,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z7141,Z2235,Z2235⟩,Z3045⟩,⟨⟨Z901,Z4571,Z901,Z901⟩,⟨Z1762,Z5708,Z1762,Z1762⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3465⟩,⟨⟨(R Z1041 u88 88),Z5341,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1870,(R (R Z6719 u24 24) u88 88),Z1870,Z1870⟩,⟨(R u60 Z2639 60),Z7606,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3715⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4308,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1369,(R Z5486 u103 103),Z1369,Z1369⟩,⟨Z2133,Z6867,Z2133,Z2133⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z512,Z4463,Z512,Z512⟩,⟨(R u93 Z1527 93),(R Z5609 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2255 12),Z7265,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z936,Z4616,Z936,Z936⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩,⟨⟨(R Z1121 u24 24),Z5367,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,Z6765,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5376,Z1140,Z1140⟩,⟨Z1960,Z6772,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4320,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2159,(R (R Z6920 u24 24) u88 88),Z2159,Z2159⟩,Z2869⟩,⟨⟨(R u12 Z522 12),(R Z4482 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5617 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7300 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z962,(R Z4630 u103 103),Z962,Z962⟩,⟨Z1824,Z5743,Z1824,Z1824⟩,⟨(R u113 Z2516 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,Z5401,Z1192,Z1192⟩,⟨Z1996,Z6795,Z1996,Z1996⟩,⟨Z2762,Z7698,Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z4363,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,Z5530,Z1411,Z1411⟩,⟨Z2182,(R (R Z7072 u16 16) u80 80),Z2182,Z2182⟩,(R u113 Z2934 113)⟩,⟨⟨(R u12 Z581 12),Z4515,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u128 Z1645 128),(R Z5655 u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2319 109),Z7347,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z992,Z4678,Z992,Z992⟩,⟨Z1840,(R Z5789 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z7490,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),Z5434,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,(R (R Z6823 u24 24) u88 88),Z2042,Z2042⟩,⟨Z2781,Z7749,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z357 8),Z4404,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5552,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2218,(R (R Z7107 u24 24) u88 88),Z2218,Z2218⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4540,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1736,(R Z5681 u103 103),Z1736,Z1736⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3399⟩,⟨⟨Z1023,Z5320,Z1023,Z1023⟩,⟨Z1859,(R Z5823 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z5466,Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),Z6843,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7801,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4440 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1486 93),Z5587,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,(R (R Z7176 u24 24) u88 88),Z2240,Z2240⟩,(R Z3051 u127 127)⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨Z1789,Z5713,Z1789,Z1789⟩,⟨(R u128 Z2473 128),(R (R Z7437 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3493⟩,⟨⟨(R u93 Z1077 93),Z5347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z6742,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R (R Z7635 u24 24) u88 88),Z2660,Z2660⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),(R Z5382 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1967,Z1967⟩,⟨Z2742,(R (R Z7669 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z239 65),Z4327,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z5510,Z1392,Z1392⟩,⟨Z2164,(R (R Z6973 u24 24) u88 88),Z2164,Z2164⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4488,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5628 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2273,(R (R Z7305 u16 16) u80 80),Z2273,Z2273⟩,(R u128 Z3196 128)⟩,⟨⟨Z970,(R Z4635 u103 103),Z970,Z970⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R u113 Z2521 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),Z5408,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,⟨Z2769,Z7708,Z2769,Z2769⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4377,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u60 Z1417 60),Z5535,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2186,(R (R Z7076 u16 16) u80 80),Z2186,Z2186⟩,(R u60 Z2957 60)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4522 u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5659,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2330 45),Z7364,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩,⟨⟨Z999,Z4688,Z999,Z999⟩,⟨Z1846,(R Z5794 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2556 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z5444,Z1321,Z1321⟩,⟨Z2047,(R (R Z6827 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2785,Z7771,Z2785,Z2785⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4422,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1444,(R Z5559 u103 103),Z1444,Z1444⟩,⟨Z2223,(R (R Z7111 u24 24) u88 88),Z2223,Z2223⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,Z5689,Z1751,Z1751⟩,⟨(R u109 Z2409 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3434⟩,⟨⟨Z1030,Z5330,Z1030,Z1030⟩,⟨Z1863,(R Z5830 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4291,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1353,(R Z5473 u103 103),Z1353,Z1353⟩,⟨Z2107,Z6851,Z2107,Z2107⟩,⟨(R (R Z2838 u103 103) u127 127),Z7818,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),Z4447,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5594,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2245 60),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z926,Z4595,Z926,Z926⟩,⟨Z1811,Z5719,Z1811,Z1811⟩,⟨(R u49 Z2491 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3500⟩,⟨⟨Z1095,(R Z5355 u103 103),Z1095,Z1095⟩,⟨Z1924,(R (R Z6749 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2670,(R (R Z7639 u24 24) u88 88),Z2670,Z2670⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z5390 u103 103),Z1148,Z1148⟩,⟨Z1972,(R (R Z6785 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2749,(R (R Z7678 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z263 8),(R Z4338 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1396,Z5515,Z1396,Z1396⟩,⟨Z2172,(R (R Z7053 u16 16) u80 80),Z2172,Z2172⟩,(R Z2889 u88 88)⟩,⟨⟨(R u12 Z567 12),Z4495,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5636,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7332 u24 24) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z981,Z4651,Z981,Z981⟩,⟨Z1832,(R Z5764 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5420,Z1254,Z1254⟩,⟨(R u8 Z2034 8),Z6810,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2773,Z7733,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z320 15),(R Z4389 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u60 Z1422 60),Z5540,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,(R (R Z7080 u16 16) u80 80),Z2197,Z2197⟩,Z2965⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4527,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5666,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2335 45),Z7377,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨Z1009,Z4702,Z1009,Z1009⟩,⟨Z1850,Z5803,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨Z2051,Z6832,Z2051,Z2051⟩,⟨(R u63 Z2792 63),Z7777,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5564 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2230,Z7132,Z2230,Z2230⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5698,Z1759,Z1759⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3462⟩,⟨⟨(R Z1038 u88 88),Z5335,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,Z5853,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7582,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩⟩,⟨⟨⟨Z183,Z4298,Z183,Z183⟩,⟨Z1358,(R Z5482 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6858,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2843⟩,⟨⟨(R u78 Z504 78),Z4454,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2250 60),(R (R Z7231 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3067 60)⟩,⟨⟨Z932,Z4607,Z932,Z932⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2508 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩,⟨⟨(R Z1117 u24 24),Z5363,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,Z6757,Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R (R Z7645 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5395 u103 103),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1976,(R (R Z6789 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2755,Z7688,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z290 78),Z4352,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1407,Z5525,Z1407,Z1407⟩,⟨Z2178,Z7066,Z2178,Z2178⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z574 12),Z4500,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5643,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3305 128)⟩,⟨⟨Z986,Z4666,Z986,Z986⟩,⟨Z1836,Z5772,Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5424,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,(R (R Z6819 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2777,Z7741,Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4395,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1427 12),Z5546,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2209,Z7089,Z2209,Z2209⟩,Z2989⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4535,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1729,(R Z5672 u103 103),Z1729,Z1729⟩,⟨(R u109 Z2358 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3341⟩,⟨⟨(R Z1015 u24 24),Z4715,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1854,Z5812,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z7535,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4264,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2073,Z6839,Z2073,Z2073⟩,⟨(R u63 Z2807 63),Z7785,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4435,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z7143,Z2236,Z2236⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z905,Z4575,Z905,Z905⟩,⟨Z1763,(R Z5709 u103 103),Z1763,Z1763⟩,⟨Z2466,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2466,Z2466⟩,Z3467⟩,⟨⟨Z1042,Z5342,Z1042,Z1042⟩,⟨Z1871,Z6726,Z1871,Z1871⟩,⟨(R u60 Z2645 60),Z7608,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4313,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1374,Z5488,Z1374,Z1374⟩,⟨Z2136,Z6869,Z2136,Z2136⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4470,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1528 93),Z5610,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2256 60),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z941,(R Z4623 u103 103),Z941,Z941⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨(R u113 Z2512 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3559⟩,⟨⟨Z1127,Z5368,Z1127,Z1127⟩,⟨Z1951,(R (R Z6767 u24 24) u88 88),Z1951,Z1951⟩,⟨(R u49 Z2693 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,Z5377,Z1141,Z1141⟩,⟨Z1961,Z6774,Z1961,Z1961⟩,⟨(R u113 Z2726 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1389,Z5499,Z1389,Z1389⟩,⟨Z2160,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2160,Z2160⟩,(R u128 Z2871 128)⟩,⟨⟨Z554,(R Z4483 u103 103),Z554,Z554⟩,⟨(R u93 Z1533 93),(R Z5625 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z7302 u16 16) u80 80),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z967,(R Z4631 u103 103),Z967,Z967⟩,⟨Z1825,(R Z5753 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2517 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5403,Z1193,Z1193⟩,⟨(R Z1998 u47 47),Z6797,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2763,Z7703,Z2763,Z2763⟩⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨Z1412,Z5532,Z1412,Z1412⟩,⟨Z2183,(R (R Z7073 u16 16) u80 80),Z2183,Z2183⟩,(R Z2942 u125 125)⟩,⟨⟨(R u12 Z585 12),Z4519,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5656,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2322 109),Z7351,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z993,Z4679,Z993,Z993⟩,⟨Z1842,(R Z5790 u103 103),Z1842,Z1842⟩,⟨(R u113 Z2553 113),Z7492,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R Z5435 u103 103),Z1304,Z1304⟩,⟨(R u8 Z2043 8),(R (R Z6824 u24 24) u88 88),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2782,Z7754,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z360 8),Z4406,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5553,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2219,(R (R Z7108 u24 24) u88 88),Z2219,Z2219⟩,(R Z2995 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R Z5682 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2363 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3417⟩,⟨⟨Z1024,Z5321,Z1024,Z1024⟩,⟨Z1860,(R Z5824 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3688⟩⟩,⟨⟨⟨Z139,Z4278,Z139,Z139⟩,⟨Z1348,Z5468,Z1348,Z1348⟩,⟨(R Z2082 u72 72),Z6848,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2835 u127 127),Z7803,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z473 12),Z4442,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1489 93),Z5588,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z7177,Z2241,Z2241⟩,(R u60 Z3054 60)⟩,⟨⟨Z921,(R Z4589 u103 103),Z921,Z921⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u128 Z2475 128),(R (R Z7438 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3495⟩,⟨⟨(R u93 Z1082 93),Z5348,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6743,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,(R (R Z7636 u24 24) u88 88),Z2664,Z2664⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z5384,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R (R Z6782 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2743,(R (R Z7673 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z244 u77 77),Z4331,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨Z2166,(R (R Z6974 u24 24) u88 88),Z2166,Z2166⟩,Z2878⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4491,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),(R Z5630 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,Z7309,Z2279,Z2279⟩,(R u128 Z3198 128)⟩,⟨⟨Z971,(R Z4636 u103 103),Z971,Z971⟩,⟨Z1829,(R Z5761 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),Z5410,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,(R (R Z6806 u24 24) u88 88),Z2031,Z2031⟩,⟨Z2770,Z7709,Z2770,Z2770⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4378,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u12 Z1419 12),Z5536,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2187,(R (R Z7077 u16 16) u80 80),Z2187,Z2187⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4523 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5663,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2331 45),Z7367,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩,⟨⟨Z1003,Z4694,Z1003,Z1003⟩,⟨Z1847,Z5798,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z5445,Z1322,Z1322⟩,⟨(R u8 Z2048 8),Z6829,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2786,Z7772,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4426,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1450,(R Z5560 u103 103),Z1450,Z1450⟩,⟨Z2224,(R (R Z7112 u24 24) u88 88),Z2224,Z2224⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4559 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,Z3437⟩,⟨⟨Z1035,(R Z5332 u103 103),Z1035,Z1035⟩,⟨Z1864,(R Z5833 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4294,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1354,Z5474,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6854,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7821,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4450,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1501 29),Z5598,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2246 12),(R (R Z7191 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u60 Z3061 60)⟩,⟨⟨Z927,Z4596,Z927,Z927⟩,⟨(R Z1812 u103 103),Z5721,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z1102,Z5357,Z1102,Z1102⟩,⟨Z1936,(R (R Z6752 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2673,(R (R Z7641 u24 24) u88 88),Z2673,Z2673⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R Z5391 u103 103),Z1167,Z1167⟩,⟨Z1973,(R (R Z6786 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2750,(R (R Z7680 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z281 78),(R Z4339 u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,Z5516,Z1400,Z1400⟩,⟨Z2175,(R (R Z7056 u24 24) u88 88),Z2175,Z2175⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z568 12),Z4496,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R u45 Z2298 45),(R (R Z7334 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z983,Z4655,Z983,Z983⟩,⟨Z1833,(R Z5766 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z5421,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,Z6812,Z2035,Z2035⟩,⟨Z2774,Z7734,Z2774,Z2774⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4390 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5542,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2198,Z7082,Z2198,Z2198⟩,Z2978⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4529,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2337 45),Z7380,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3335⟩,⟨⟨(R Z1010 u24 24),Z4703,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1851,Z5805,Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z7515,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4254,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1333,Z5450,Z1333,Z1333⟩,⟨Z2067,Z6833,Z2067,Z2067⟩,⟨(R u63 Z2795 63),Z7779,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4431,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5566,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2231,Z7133,Z2231,Z2231⟩,(R u63 Z3018 63)⟩,⟨⟨Z894,Z4567,Z894,Z894⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3463⟩,⟨⟨Z1039,Z5338,Z1039,Z1039⟩,⟨Z1868,Z5855,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z7586,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4299,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1360,(R Z5483 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6863,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2846⟩,⟨⟨Z505,Z4455,Z505,Z505⟩,⟨(R u29 Z1507 29),Z5604,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7240,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u60 Z3068 60)⟩,⟨⟨Z933,Z4608,Z933,Z933⟩,⟨(R Z1817 u103 103),(R Z5728 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3531⟩,⟨⟨(R Z1118 u24 24),(R Z5365 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1947,Z6759,Z1947,Z1947⟩,⟨(R Z2679 u124 124),(R (R Z7646 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z5397,Z1186,Z1186⟩,⟨Z1983,(R (R Z6790 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2756,Z7689,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z291 78),Z4355,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨Z2179,(R (R Z7068 u16 16) u80 80),Z2179,Z2179⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z575 12),Z4506,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5645,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u109 Z2314 109),Z7344,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3306 128)⟩,⟨⟨Z988,Z4667,Z988,Z988⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z5425,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2039 8),(R (R Z6820 u24 24) u88 88),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2778,Z7742,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4398,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u60 Z1428 60),Z5547,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2210 u47 47),Z7091,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z2990⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z4536,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1730,Z5675,Z1730,Z1730⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3392⟩,⟨⟨Z1017,Z4716,Z1017,Z1017⟩,⟨Z1855,(R Z5817 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2589 49),Z7552,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z6840,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2810,Z7794,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5573,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2237,Z7148,Z2237,Z2237⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z906,Z4576,Z906,Z906⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3488⟩,⟨⟨(R u29 Z1044 29),(R Z5344 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6734,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2646 60),Z7618,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4314,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1380,Z5492,Z1380,Z1380⟩,⟨Z2156,Z6872,Z2156,Z2156⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4476,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5612,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z7296 u16 16) u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3158⟩,⟨⟨Z958,(R Z4625 u103 103),Z958,Z958⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩,⟨⟨Z1128,Z5369,Z1128,Z1128⟩,⟨Z1954,Z6768,Z1954,Z1954⟩,⟨(R u113 Z2708 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z5378,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,(R (R Z6779 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2731 u125 125),(R (R Z7665 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z4324,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨Z2161,(R (R Z6939 u16 16) u80 80),Z2161,Z2161⟩,Z2872⟩,⟨⟨Z558,(R Z4484 u103 103),Z558,Z558⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5626 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2269,(R (R Z7303 u16 16) u80 80),Z2269,Z2269⟩,(R Z3183 u61 61)⟩,⟨⟨Z968,(R Z4632 u103 103),Z968,Z968⟩,⟨Z1826,Z5756,Z1826,Z1826⟩,⟨(R u113 Z2518 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z5404,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1999 u47 47),Z6799,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2764,Z7705,Z2764,Z2764⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4370,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1413,Z5533,Z1413,Z1413⟩,⟨Z2184,(R (R Z7074 u16 16) u80 80),Z2184,Z2184⟩,Z2946⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4520,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5657,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7362,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z997,Z4680,Z997,Z997⟩,⟨Z1844,(R Z5791 u103 103),Z1844,Z1844⟩,⟨(R u113 Z2554 113),Z7495,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R (R Z6825 u24 24) u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2783,Z7769,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z366 8),Z4407,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1440,Z5555,Z1440,Z1440⟩,⟨Z2220,(R (R Z7109 u24 24) u88 88),Z2220,Z2220⟩,(R Z2996 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z5683 u103 103),Z1749,Z1749⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3432⟩,⟨⟨Z1025,Z5322,Z1025,Z1025⟩,⟨Z1861,(R Z5826 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2604 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3689⟩⟩,⟨⟨⟨Z141,Z4286,Z141,Z141⟩,⟨Z1349,Z5469,Z1349,Z1349⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨(R Z2836 u103 103),Z7808,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4443,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),(R Z5590 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z7180,Z2242,Z2242⟩,(R u60 Z3055 60)⟩,⟨⟨Z922,(R Z4591 u103 103),Z922,Z922⟩,⟨Z1800,(R Z5717 u103 103),Z1800,Z1800⟩,⟨(R u128 Z2478 128),(R (R Z7439 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3496⟩,⟨⟨(R u93 Z1083 93),Z5350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6746,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2666,(R (R Z7637 u24 24) u88 88),Z2666,Z2666⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨Z1969,(R (R Z6783 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2746,(R (R Z7674 u24 24) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1394,Z5512,Z1394,Z1394⟩,⟨Z2170,(R (R Z6975 u24 24) u88 88),Z2170,Z2170⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z562 u76 76),Z4492,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7313,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3209 u125 125)⟩,⟨⟨Z979,(R Z4643 u103 103),Z979,Z979⟩,⟨Z1830,(R Z5762 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z5418,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z6807,Z2032,Z2032⟩,⟨Z2771,Z7712,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z310 8),Z4384,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u60 Z1420 60),Z5537,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,(R (R Z7078 u16 16) u80 80),Z2188,Z2188⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4524 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5664 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2332 45),Z7370,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩,⟨⟨Z1004,Z4695,Z1004,Z1004⟩,⟨Z1848,Z5800,Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z5446 u103 103),Z1327,Z1327⟩,⟨(R u8 Z2049 8),Z6830,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2787,Z7774,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4428,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R Z1460 u76 76),(R Z5561 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2225,(R (R Z7114 u24 24) u88 88),Z2225,Z2225⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5694,Z1755,Z1755⟩,⟨Z2435,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3439⟩,⟨⟨(R Z1036 u88 88),Z5333,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1865,Z5841,Z1865,Z1865⟩,⟨(R u113 Z2614 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4295,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1355,Z5477,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6856,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7830,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z502 78),Z4451,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1502 29),(R Z5600 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2248 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3062 60)⟩,⟨⟨Z930,Z4599,Z930,Z930⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨Z1114,Z5358,Z1114,Z1114⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,⟨(R Z2675 u124 124),(R (R Z7643 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z5392 u103 103),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1974,(R (R Z6787 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2751,(R (R Z7683 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z282 78),Z4344,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1402,Z5522,Z1402,Z1402⟩,⟨Z2176,Z7059,Z2176,Z2176⟩,(R u49 Z2907 49)⟩,⟨⟨(R u12 Z569 12),Z4498,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5639,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u45 Z2299 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩,⟨⟨Z984,Z4659,Z984,Z984⟩,⟨Z1834,Z5769,Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1278,Z5422,Z1278,Z1278⟩,⟨Z2036,Z6813,Z2036,Z2036⟩,⟨Z2775,Z7735,Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4391 u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1425 12),(R Z5543 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2199,(R (R Z7083 u24 24) u88 88),Z2199,Z2199⟩,Z2979⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4531,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨(R u109 Z2356 109),Z7386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨(R Z1011 u24 24),Z4704,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1852,Z5807,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z7516,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,Z5454,Z1335,Z1335⟩,⟨Z2068,Z6836,Z2068,Z2068⟩,⟨(R u63 Z2796 63),Z7780,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5568,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2232,Z7138,Z2232,Z2232⟩,Z3041⟩,⟨⟨Z900,Z4568,Z900,Z900⟩,⟨Z1761,Z5703,Z1761,Z1761⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3464⟩,⟨⟨(R Z1040 u88 88),Z5340,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1869,Z5858,Z1869,Z1869⟩,⟨Z2628,Z7599,Z2628,Z2628⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4306,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1368,(R Z5484 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6864,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2852⟩,⟨⟨(R Z509 u76 76),Z4462,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2254 60),Z7241,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3072 60)⟩,⟨⟨Z934,Z4615,Z934,Z934⟩,⟨Z1818,(R Z5730 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2510 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩,⟨⟨(R Z1119 u24 24),Z5366,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,(R (R Z6764 u16 16) u80 80),Z1948,Z1948⟩,⟨(R Z2680 u124 124),(R (R Z7652 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,Z5398,Z1187,Z1187⟩,⟨Z1984,Z6793,Z1984,Z1984⟩,⟨Z2758,Z7691,Z2758,Z2758⟩⟩,⟨⟨Z292,Z4356,Z292,Z292⟩,⟨Z1409,Z5527,Z1409,Z1409⟩,⟨Z2180,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2180,Z2180⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z579 12),Z4507,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5648,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u109 Z2315 109),Z7345,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z989,Z4668,Z989,Z989⟩,⟨Z1838,Z5781,Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z5429,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2040 8),(R (R Z6821 u24 24) u88 88),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2779,Z7743,Z2779,Z2779⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4399,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5549,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2212 u47 47),(R (R Z7095 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z2991⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4538,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1731,Z5676,Z1731,Z1731⟩,⟨(R u109 Z2360 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3394⟩,⟨⟨Z1018,Z5317,Z1018,Z1018⟩,⟨Z1856,(R Z5819 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4270,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,Z5464,Z1344,Z1344⟩,⟨(R (R Z2079 u72 72) u103 103),Z6841,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2817,Z7797,Z2817,Z2817⟩⟩,⟨⟨(R Z455 u77 77),(R Z4437 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1484 93),Z5575,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z7156,Z2238,Z2238⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z907,Z4582,Z907,Z907⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨(R u128 Z2469 128),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3489⟩,⟨⟨(R u93 Z1070 93),Z5345,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z6735,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2648 60),(R (R Z7633 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3719⟩⟩,⟨⟨⟨Z194,Z4316,Z194,Z194⟩,⟨(R Z1382 u31 31),Z5494,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2157,Z6875,Z2157,Z2157⟩,Z2867⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4480,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1530 93),Z5613,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2259 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z959,(R Z4627 u103 103),Z959,Z959⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩,⟨⟨Z1131,Z5373,Z1131,Z1131⟩,⟨Z1956,Z6770,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26274 ok26274)
