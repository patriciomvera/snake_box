import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 16845537300) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1062924286098604040) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8781532981377116962864) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143287027277828) (lf 98966515908636) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154485291) (lf 16846225512) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 1153003977911222292) (lf 1663115) (lf 1663115)) (node (lf 16577781943) (lf 1153035867104346182) (lf 16577781943) (lf 16577781943))) (node (node (lf 96217938911367) (lf 116559775957036) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 1071953478740197424) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164759) (lf 1153029266813255702) (lf 135804116164759) (lf 135804116164759)) (lf 3195173)) (node (node (lf 117110136348821) (lf 891797947497889800) (lf 117110136348821) (lf 117110136348821)) (node (lf 499755) (lf 17181139032) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 129755660517446) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408241))) (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 137998642118676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1468229559387750471) (lf 108861046964236) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1941613) (lf 1098975073886994480) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 137999715598372) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074081079438) (lf 747678907909849108) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 208914994790460) (lf 1153055658985029712) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10035389090457605750796) (lf 1425454) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 138005084799032) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 114360215797796) (lf 53332287332377) (lf 53332287332377)) (lf 3277107)) (node (node (lf 100615582834835) (lf 747682759690207244) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 81372987424776) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 2097240) (lf 1925349) (lf 1925349)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 7084360455804573614104) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 1130512368188047382) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 96766553096206) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944113) (lf 1062963868517138488) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321394720907) (lf 105563719991326) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 140748495478820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 1062930883168370708) (lf 16309199059) (lf 16309199059)) (lf 3482023)) (node (node (lf 936845489248239752) (lf 109963377180726) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 1130538759554515012) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 17181229094) (lf 2056415) (lf 2056415)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 1098963530625744908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 9127526408) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 1153029267752779812) (lf 6778560549) (lf 6778560549)) (lf 6420169578360718196752))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (node (lf 11879637157) (lf 16845684774) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 936826793187803150) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007157) (lf 9002947964452679057476) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 98967589650476) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 1071947981182058534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 7305658333195195957270) (lf 134705007206597) (lf 134705007206597)) (lf 3178773)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 138002668650576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101304989) (lf 15570108472) (lf 15101304989) (lf 15101304989)) (lf 3277145)) (node (node (lf 10330573028832560988180) (lf 85221681070094) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819226783) (lf 7305793433487435923464) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1153029267886997542) (lf 7449927751) (lf 7449927751)) (lf 6641602564839673528336)))) (node (node (node (node (lf 1161938600137375748) (lf 7084369458605781860368) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 990878240020267148) (lf 792714901499109396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459221260487139332) (lf 9003074032256896827400) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638241481) (lf 7674737344151785357360) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370119) (lf 7822284264148849655836) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 16846274670) (lf 15772000427) (lf 15772000427)) (node (lf 14027415695) (lf 9932570644) (lf 14027415695) (lf 14027415695)) (node (lf 17249001717) (lf 8707908146763358076998) (lf 17249001717) (lf 17249001717))) (node (node (lf 6420178585566483398790) (lf 98967723868206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783057) (lf 107762541953080) (lf 106114751783057) (lf 106114751783057)) (node (lf 999917328870719638) (lf 8560226081394077073430) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326245)) (node (node (lf 7822230218758660702340) (lf 137997836812296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 1099005862830047336) (lf 1548467) (lf 1548467)) (node (lf 141302345474257) (lf 13959364688) (lf 141302345474257) (lf 141302345474257)) (lf 3195253))) (node (node (node (lf 2483200005) (lf 6641530511643681980440) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1130534358286712852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 134149814779916) (lf 14430052551) (lf 14430052551)) (node (lf 130307833233580) (lf 8781695110963702595632) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 94568603549726) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1130512369127571492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 7305703368091958116372) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 140753058463832) (lf 17248821441) (lf 17248821441))) (node (node (lf 97316511015053) (lf 105565196386356) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 936856485035114564) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 134151425392676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178809)) (node (node (lf 118208171548823) (lf 137998104985612) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 6124994647185017716744) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 135255768875116) (lf 1990891) (lf 1990891)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 7822284261949826400280) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 1044920335768289302) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 114358739402766) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315529777) (lf 17180590136) (lf 7315529777) (lf 7315529777))) (node (node (lf 95117487743109) (lf 7822320294045380313118) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 137999849816102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309182611) (lf 10066788374) (lf 16309182611) (lf 16309182611)) (lf 3211529)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 846776247694688404) (lf 108862053744710) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728667) (lf 114361021104176) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 7896026205551422750854) (lf 140747891376140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 135249057988616) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 1062939679261392932) (lf 15638241445) (lf 15638241445)) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 7084324429206577840156) (lf 13355901063) (lf 13355901063)) (node (lf 15637815463) (lf 458779) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147913) (lf 891790797451083790) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662549) (lf 1062957271447437380) (lf 16443662549) (lf 16443662549))) (node (node (lf 87420906365067) (lf 7896026213243641315372) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 138000520904752) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 7305703369191469744150) (lf 990909030104334484) (lf 990909030104334484)) (lf 3424537)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 1071971070926241872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 2097208) (lf 6510338079) (lf 6510338079)) (lf 3408225)) (node (node (lf 10268885140) (lf 891797947900542990) (lf 10268885140) (lf 10268885140)) (node (lf 11806208975238779568176) (lf 8707745983091911983112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 140748629147686) (lf 6912794663) (lf 6912794663)) (lf 94567664025616)))) (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 137998641856532) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 8707529812508821061644) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449976939) (lf 9076689893756261417008) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 7822320292945868685340) (lf 10268778629) (lf 10268778629)) (node (lf 1053937981860438154) (lf 16846340214) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845521) (lf 9932832788) (lf 16040845521) (lf 16040845521)) (node (lf 140753999134952) (lf 1153055658313941062) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 44531361898509) (lf 7896026214343152943150) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460881) (lf 114359611818040) (lf 12953460881) (lf 12953460881)) (node (lf 9076798001593970114710) (lf 8707908120375079010326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 30238650343447) (lf 1130537656016338952) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 1130534364192292972) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 134154378182736) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277175))) (node (node (node (lf 10000343173) (lf 86871619387416) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069726666756) (lf 738675561106538518) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1035945575462789254) (lf 792710506137124876) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1648378493627318318) (lf 936856480001851448) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 15944059559947) (lf 95668115193886) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577765) (lf 1062939682415673380) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223377) (lf 936830091722686484) (lf 6510223377) (lf 6510223377)) (node (lf 3195139) (lf 1099009158747635800) (lf 3195139) (lf 3195139))) (node (node (lf 114910844559503) (lf 109963242962996) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412517) (lf 1044942876092203076) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765570287955020955674) (lf 11140530214) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391803)) (node (node (lf 100615985488019) (lf 936833944040112140) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 8707538817509052563464) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 135256305746036) (lf 7852597349) (lf 7852597349)) (lf 6641512492847125954576))) (node (node (node (lf 4764852231) (lf 6346391615862070296604) (lf 4764852231) (lf 4764852231)) (node (lf 1324114369164140550) (lf 1130534358420930582) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933166948361) (lf 130851414065166) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 7674737355146901635140) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 1294366) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026184060943) (lf 1130512369261789222) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 10067050518) (lf 64327403610181) (lf 64327403610181)) (lf 3178765)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1130533262130511942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 130853695766576) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 48929945346069) (lf 1130485979371716622) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 7305658325498614562824) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 7305703377987562766374) (lf 16443547845) (lf 16443547845)) (lf 6420178585559972954128))) (node (node (node (lf 13745036271623) (lf 6641611578635998052380) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637717129) (lf 16845930564) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 1062927584633487374) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443416757) (lf 9076843027138708570180) (lf 16443416757) (lf 16443416757))) (node (node (lf 96216999387271) (lf 105564659515436) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622097) (lf 1130512369932877872) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653250196) (lf 882787994900561942) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 86321931657349) (lf 1130485978969063432) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 1130538760359821392) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375)) (lf 3195235)) (node (node (lf 237595) (lf 1044920335231418382) (lf 237595) (lf 237595)) (node (lf 1441187618913452080) (lf 8560181037701221892104) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257831) (lf 936845484885475376) (lf 15638257831) (lf 15638257831)) (lf 6715398548333900709904)))) (node (node (node (node (lf 1089541) (lf 7896107262643771342864) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 1130512368053829652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276696404100) (lf 90169349013516) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906726059) (lf 9002947953457562779696) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187435657) (lf 1277980) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 1130494776941264932) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 135249863294996) (lf 14966907023) (lf 14966907023)) (node (lf 17181868264) (lf 1107999865461997648) (lf 17181868264) (lf 17181868264))) (node (node (lf 26939175837705) (lf 105564793733166) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158069854226) (lf 138004279394360) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287348809) (lf 96768029491236) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 47830836371475) (lf 1130484879725854732) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 1130538762373087342) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 15838576728) (lf 942181) (lf 942181)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 6715398552731947221016) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 792718756635082774) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 82472901722126) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976937) (lf 1107993268392067128) (lf 7449976937) (lf 7449976937))) (node (node (lf 24740957921293) (lf 98966650126366) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 1098968479434702884) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085524113) (lf 9076680871163843870740) (lf 123709085524113) (lf 123709085524113)) (node (lf 3285391) (lf 9003074085033454960744) (lf 3285391) (lf 3285391))) (node (node (lf 792713258540826760) (lf 117659824472116) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 1130534361507938372) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 11140792358) (lf 2056413) (lf 2056413)) (lf 3408193)) (node (node (lf 118208171532423) (lf 1130531059214909452) (lf 118208171532423) (lf 118208171532423)) (node (lf 499757) (lf 9127264264) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 1153018272636338212) (lf 7315693637) (lf 7315693637)) (lf 7822104113566684741648))) (node (node (node (lf 9597689991) (lf 7379409283991684235292) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 140754333909014) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 1153011674090078222) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880275) (lf 1153030369411907652) (lf 16577880275) (lf 16577880275))) (node (node (lf 774704907479523460) (lf 95669054717996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221927) (lf 137999850078246) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632852) (lf 135249997512726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244303)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 1130537660177088582) (lf 65424767508519) (lf 65424767508519)) (node (lf 761941) (lf 13153894456) (lf 761941) (lf 761941)) (lf 3424585)) (node (node (lf 31337759285257) (lf 1130493675953225742) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 936823494652919816) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 7305793449980110340134) (lf 7449944167) (lf 7449944167)) (lf 7822131135164449013776))) (node (node (node (lf 79791760533807327459983364) (lf 95667980976156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881714614408) (lf 16846028880) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249747592) (lf 8707908115977032499214) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13798700558169410289718) (lf 1153055658179723332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745239183) (lf 117659287601196) (lf 11745239183) (lf 11745239183)) (node (lf 4362477613) (lf 138000521166896) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254295) (lf 140747555143702) (lf 65426915254295) (lf 65426915254295)) (lf 3440927)) (node (node (lf 117108257235077) (lf 1130500272620437512) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405154423445291032) (lf 130852286480472) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843297) (lf 17181474884) (lf 1843297) (lf 1843297)) (lf 3260777)) (node (node (lf 1269907) (lf 1098963530759962638) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 8560226073697495678984) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 7674728336952530599984) (lf 16577781959) (lf 16577781959)) (lf 7822203192758487072784))))) (node (node (node (node (node (lf 155653) (lf 7822230214356251344912) (lf 155653) (lf 155653)) (node (lf 103914386137229) (lf 738675560972320788) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221260487163973) (lf 140746615881736) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1621353597059760200) (lf 9002893910262034235440) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736874783114616842) (lf 15838961772) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15772246155) (lf 90169885884436) (lf 15772246155) (lf 15772246155)) (node (lf 16577650871) (lf 1044943972181147718) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671480967) (lf 117659287601196) (lf 10671480967) (lf 10671480967)) (node (lf 97318524526737) (lf 1130534360165761072) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804653068487) (lf 891795195497594902) (lf 135804653068487) (lf 135804653068487)) (lf 3227941)) (node (node (lf 6641530511650192507012) (lf 1130512367248523272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516139) (lf 1130533264412213352) (lf 516139) (lf 516139)) (node (lf 1585320401457315920) (lf 134153707094086) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3441009))) (node (node (node (lf 1409392645) (lf 8265096187314162008080) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 1044920335634071572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1468220762355195910) (lf 114358605185036) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 892973) (lf 1107982273275953200) (lf 892973) (lf 892973))) (node (node (lf 1006739467) (lf 6420241643651337650206) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 882795697320525860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978771065159822) (lf 9002758786880050085908) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 208914994659388) (lf 1062977062656868440) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10035389090457605750792) (lf 116559910174766) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 138005219033144) (lf 16308953267) (lf 16308953267)) (node (lf 48933972287513) (lf 11006574628) (lf 48933972287513) (lf 48933972287513)) (lf 3424565)) (node (node (lf 118207768879251) (lf 1130494775330652172) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056347) (lf 8707529810309797806088) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 135255500439656) (lf 1990885) (lf 1990885)) (lf 3473789))) (node (node (node (lf 1105927) (lf 7379508360984463310872) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 936833944711200790) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 9529917454) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449747505) (lf 1071971067906097208) (lf 7449747505) (lf 7449747505))) (node (node (lf 95117487743115) (lf 7896071241543333707806) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 140754334023716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 140747421188116) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 1543675923) (lf 1490998) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 140750642962500) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 11811618864) (lf 1826971) (lf 1826971)) (lf 3178821)) (node (node (lf 7896026205551489900690) (lf 1130537656284774412) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058221) (lf 127552476479496) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 8560181053094384680996) (lf 15906709733) (lf 15906709733)) (lf 6641530507245635469328))) (node (node (node (lf 11208351879) (lf 6420241642551826022428) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 11811553307) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 78071231610894) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679253) (lf 9076734940747651481668) (lf 7852679253) (lf 7852679253))) (node (node (lf 25840603750411) (lf 7822230229749414133804) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651726) (lf 1130534359494672422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330671253) (lf 747680007421476886) (lf 121510330671253) (lf 121510330671253)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 1736788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 1044949473161969744) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 15838576696) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 84122774184073) (lf 137998239203342) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 7674728314962298044424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 936839987864404006) (lf 7449927719) (lf 7449927719)) (lf 6715389541134645952528)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 990895282651873428) (lf 792718756500865044) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377215173) (lf 1153055654153191432) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 891809489148756016) (lf 1908965) (lf 1908965))) (node (node (lf 13490004103) (lf 7896071240443822080028) (lf 13490004103) (lf 13490004103)) (node (lf 11745452171) (lf 16846323828) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 107762072190996) (lf 14966988999) (lf 14966988999)) (node (lf 16577896681) (lf 1153049061244076102) (lf 16577896681) (lf 16577896681))) (node (node (lf 1187857) (lf 7379517380278345973806) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 138001863180344) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 1153035863883120662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 7822230220957683957892) (lf 1130531058946473992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 1130537662458789992) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942032) (lf 127557308317776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 7084252369413516525592) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1130537656821645332) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 135249326424076) (lf 13490512007) (lf 13490512007)) (node (lf 15906717868) (lf 9076843016143592292400) (lf 15906717868) (lf 15906717868))) (node (node (lf 13624270987) (lf 8264916051025648255006) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 90170356072484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223433) (lf 7674638249566820237332) (lf 6510223433) (lf 6510223433)) (node (lf 17248813248) (lf 1071986461069115480) (lf 17248813248) (lf 17248813248))) (node (node (lf 114908697059469) (lf 109963242962996) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 1130517868833275972) (lf 31339638579237) (lf 31339638579237)) (node (lf 778333) (lf 135250937036836) (lf 778333) (lf 778333)) (lf 3211577)) (node (node (lf 100615582834823) (lf 882790748511567884) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 7305586267904576503816) (lf 4362575917) (lf 4362575917)) (node (lf 133056612319460) (lf 17181802604) (lf 133056612319460) (lf 133056612319460)) (lf 5756068777307456864272))) (node (node (node (lf 4764803079) (lf 7822320290746845429784) (lf 4764803079) (lf 4764803079)) (node (lf 1324087980348203014) (lf 1130531059885998102) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729796874309) (lf 9530179598) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047094321) (lf 1062977062656868408) (lf 7047094321) (lf 7047094321))) (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 882796796832153638) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 107762206408726) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3260681)) (node (node (lf 12013723795) (lf 109964048269376) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 138001997561926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 11811881008) (lf 2056395) (lf 2056395)) (lf 3342661)) (node (node (lf 1253401) (lf 698139315632504846) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 17180983304) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 140748494929956) (lf 16443613413) (lf 16443613413)) (lf 7822122127965194256400))) (node (node (node (lf 13356032135) (lf 94568469331996) (lf 13356032135) (lf 13356032135)) (node (lf 15637733513) (lf 1269816) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 936826793724870670) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662517) (lf 1107993268392230980) (lf 16443662517) (lf 16443662517))) (node (node (lf 96216999387275) (lf 100067101294636) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622125) (lf 882802294390292528) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 792716003695263766) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375389)) (node (node (lf 99516339626131) (lf 698134917183275016) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 1130534362313244752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376054815) (lf 108864805060676) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 84122707067016) (lf 936833944174329870) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 1153029265873731592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 8707908129171172032550) (lf 16040927463) (lf 16040927463)) (lf 8264916043329066860560)))) (node (node (node (node (lf 1204359) (lf 8265006115321614434320) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 882790749048438804) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125358554284229) (lf 1153002877862707212) (lf 125358554284229) (lf 125358554284229)) (node (lf 7315742763) (lf 1153030368069730352) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 109961632350236) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 2097307) (lf 1417261) (lf 1417261)) (node (lf 14966988943) (lf 127553281785876) (lf 14966988943) (lf 14966988943)) (node (lf 17181884660) (lf 1044949469739286608) (lf 17181884660) (lf 17181884660))) (node (node (lf 26939175854089) (lf 100067235512366) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446912544912) (lf 138002668585016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 1153049058022850582) (lf 53332287348821) (lf 53332287348821)) (lf 3309863)) (node (node (lf 47830836387863) (lf 1130538755527983112) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564843) (lf 1130537662727225452) (lf 1564843) (lf 1564843)) (node (lf 140752589668560) (lf 135253889826896) (lf 140752589668560) (lf 140752589668560)) (lf 3342711))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (node (lf 1315106070263537668) (lf 1130493676490096662) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1646665) (lf 1062926485121597452) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 107758045659192) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 8264925058224903012382) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915728511117) (lf 1130533259848810532) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206729) (lf 7674728321559367811092) (lf 15101206729) (lf 15101206729)) (node (lf 3219847) (lf 140753461166168) (lf 3219847) (lf 3219847))) (node (node (lf 114908697043081) (lf 116560312827956) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 1130531062973005892) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 107763280150566) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 118208171532435) (lf 85221547114508) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 1153003977105915912) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 17181868148) (lf 7047258181) (lf 7047258181)) (lf 7084234350616960499728))) (node (node (node (lf 2617434119) (lf 6420178592157042720796) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912193109417990) (lf 1130537656955863062) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259970569) (lf 135249460641806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 891820484265033796) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 116558836432926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 936839992360697894) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 127553416003606) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 15944596496403) (lf 1572928) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675319459988) (lf 1071965573368102982) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321749) (lf 134152230699056) (lf 6510321749) (lf 6510321749)) (lf 3260743)) (node (node (lf 31337759301641) (lf 10403037198) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309023) (lf 8707610875103090622472) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 792724799788285990) (lf 16443547813) (lf 16443547813)) (lf 6715326490739862650896))) (node (node (node (lf 40133315338247) (lf 6715398554930970476572) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637815433) (lf 13288824902) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249747652) (lf 1098956382189322254) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1103514964915290292) (lf 1153049061109858372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731956871) (lf 109962706092076) (lf 9731956871) (lf 9731956871)) (node (lf 4362477615) (lf 936845489918836784) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 936831191234314262) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 99516339658901) (lf 10402988040) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 127553751547992) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 129755526299716) (lf 1827031) (lf 1827031)) (lf 3342691)) (node (node (lf 253979) (lf 1130531059349127182) (lf 253979) (lf 253979)) (node (lf 141300197744817) (lf 8707754990291166740488) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577847527) (lf 96762929283120) (lf 16577847527) (lf 16577847527)) (lf 7084333429808762830864)))) (node (node (node (node (lf 872488965) (lf 109960827043856) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 936833944576983060) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125358554259588) (lf 96766418878476) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 1044931877553242160) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490069641) (lf 7896161312436369653788) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 792723704772952100) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040648847) (lf 17181081620) (lf 16040648847) (lf 16040648847)) (node (lf 2056435) (lf 140751447720016) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 109962840309806) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 138004547862584) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 11006312484) (lf 53332287348761) (lf 53332287348761)) (lf 3391789)) (node (node (lf 47832447049751) (lf 698140415009931276) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 1130538762775740532) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 15972810840) (lf 942183) (lf 942183)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 7084333434206809341976) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 1130500273559961622) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 675618015336906766) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976913) (lf 140750642249784) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957888517) (lf 98966650126366) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739076749) (lf 1130537657895387172) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329702032) (lf 8560226080294565445652) (lf 123159329702032) (lf 123159329702032)) (lf 3293443)) (node (node (lf 936828446616682632) (lf 105565330604086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 1098986071620747332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 129753513033766) (lf 1810587) (lf 1810587)) (lf 3473729)) (node (node (lf 118209782210711) (lf 1062934733606715404) (lf 118209782210711) (lf 118209782210711)) (node (lf 499741) (lf 107761266884616) (lf 499741) (lf 499741)) (node (lf 7315693605) (lf 7305793448880598712356) (lf 7315693605) (lf 7315693605)) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 11007123492) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 7674593210272011567118) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880243) (lf 936856480538820676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 95669054717996) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1044926383417786406) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 17181098006) (lf 134704470319301) (lf 134704470319301)) (lf 3408145)) (node (node (lf 46732801155093) (lf 123158724870216) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 1130538759688732742) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 13288128568) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 48929945329673) (lf 747682759824424974) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575583) (lf 74772696727560) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 7674728331454972461094) (lf 7986815079) (lf 7986815079)) (lf 8264852992934283558928))) (node (node (node (lf 9740205138888510980100) (lf 7084360458003596869660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127554490237064) (lf 1269848) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044949476249731208) (lf 1153055654555844622) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880279) (lf 936857580050448454) (lf 16577880279) (lf 16577880279))) (node (node (lf 96217938911371) (lf 123156845821996) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288702993) (lf 1044931880975925296) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 7674728322658879438870) (lf 65426780905495) (lf 65426780905495)) (lf 3473695)) (node (node (lf 117110136316053) (lf 137997836550152) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405158271937331224) (lf 138004682096728) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12986944728738600517712) (lf 114362497499206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309929)) (node (node (lf 1269899) (lf 1130537656418992142) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 8707800026287440527368) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 882802289893998640) (lf 16577781927) (lf 16577781927)) (lf 7895990169053459496976))))) (node (node (node (node (node (lf 90119) (lf 8264952072126085890064) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 1130493676355878932) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259681832964) (lf 8707908112678497615880) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638257865) (lf 9076680886557006659632) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731907719) (lf 100066027552796) (lf 9731907719) (lf 9731907719)) (node (lf 11745468587) (lf 16846258284) (lf 11745468587) (lf 11745468587)) (node (lf 14027415751) (lf 91269397528596) (lf 14027415751) (lf 14027415751)) (node (lf 135805189939383) (lf 1062958370959065158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745222791) (lf 98967723868206) (lf 11745222791) (lf 11745222791)) (node (lf 12953460911) (lf 1130537658700693552) (lf 12953460911) (lf 12953460911)) (node (lf 135804116066455) (lf 1153030366324899862) (lf 135804116066455) (lf 135804116066455)) (lf 3260709)) (node (node (lf 7822122132367603810436) (lf 936833943771676680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455200006170) (lf 1071984265065775208) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401323098192) (lf 135253218738246) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457393))) (node (node (node (lf 2483134469) (lf 116557896908816) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 1130533258775068692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229558448218118) (lf 9395961868) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15906717924) (lf 140749300236336) (lf 15906717924) (lf 15906717924))) (node (node (lf 9597722763) (lf 6641602572536254922782) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1130511269615927332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065127054) (lf 792714902036152340) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 208914457788476) (lf 1071984262045827160) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10035389090457605734408) (lf 105565196386356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 891820488761327684) (lf 16308920467) (lf 16308920467)) (node (lf 53332287234073) (lf 127554355527716) (lf 53332287234073) (lf 53332287234073)) (lf 3359031)) (node (node (lf 87421443301511) (lf 792718755963994124) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1153002877594271752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 17181769832) (lf 1925351) (lf 1925351)) (lf 3506557))) (node (node (node (lf 1006706695) (lf 98966247473176) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 85222218203158) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 107761669537806) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726417) (lf 127550328864824) (lf 7315726417) (lf 7315726417))) (node (node (lf 95118293049483) (lf 105563719991326) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 792724804284579878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309215443) (lf 8707908119275567382548) (lf 16309215443) (lf 16309215443)) (lf 3547567)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 936857584546742342) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 107763951239216) (lf 1728715) (lf 1728715)) (lf 3195205)) (node (node (lf 7896026202252887867526) (lf 1107970729880502284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 129751499767816) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 1153030367264423972) (lf 16443580645) (lf 16443580645)) (lf 7084252365015470014480))) (node (node (node (lf 13355835527) (lf 6641602571436743295004) (lf 13355835527) (lf 13355835527)) (node (lf 15637733541) (lf 11812429872) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035271) (lf 882783598196326414) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852433461) (lf 1153035866970128452) (lf 7852433461) (lf 7852433461))) (node (node (lf 81604190059559036492267526) (lf 98967589650476) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 1130537658029604902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 792716001547780118) (lf 134704470204565) (lf 134704470204565)) (lf 3162391)) (node (node (lf 86321931657363) (lf 1753174) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 1130531063778312272) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135106716) (lf 15972810808) (lf 123160135106716) (lf 123160135106716)) (lf 3318163)) (node (node (lf 84122707067016) (lf 882790748645785614) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 882780299661443080) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1044926379995103270) (lf 7986798663) (lf 7986798663)) (lf 7084324422609508073488)))) (node (node (node (node (lf 1138821) (lf 8264961079325340647440) (lf 1138821) (lf 1138821)) (node (lf 990895282651873420) (lf 1130500273425743892) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853765) (lf 78074720927756) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908937) (lf 8560181059691454447664) (lf 1908937) (lf 1908937))) (node (node (lf 84122371432581) (lf 105563585773596) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 16509747227) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 108861583835156) (lf 16040730823) (lf 16040730823)) (node (lf 17249001705) (lf 1153051260267364422) (lf 17249001705) (lf 17249001705))) (node (node (lf 9346855575561) (lf 100067235512366) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 108862053597240) (lf 11879686289) (lf 11879686289)) (node (lf 1108003719927611542) (lf 1098960780235833366) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211559)) (node (node (lf 7822230220957885309060) (lf 1130533257969762312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548443) (lf 1108013062084804712) (lf 1548443) (lf 1548443)) (node (lf 123709958095056) (lf 129756331606096) (lf 123709958095056) (lf 123709958095056)) (lf 3162487))) (node (node (node (lf 4630814725) (lf 7379400274593406222360) (lf 4630814725) (lf 4630814725)) (node (lf 1315079681447600132) (lf 1130538756333289492) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 15503909063) (lf 17181016076) (lf 15503909063) (lf 15503909063)) (node (lf 130307833233580) (lf 1153055656837546032) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7453250302387237781643) (lf 94568603549726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 137999715860516) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 792714904183635988) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 1099008059235991640) (lf 3162371) (lf 3162371))) (node (node (lf 97316511015049) (lf 7822320306140008218676) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864371) (lf 107762542116932) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 17181212708) (lf 761883) (lf 761883)) (lf 3277113)) (node (node (lf 118207768879239) (lf 1130511268005314572) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 7674521149379438624776) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 135255903092846) (lf 1876069) (lf 1876069)) (lf 5829855753602429288464))) (node (node (node (lf 1543626759) (lf 1245208) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164197927) (lf 1130533258909286422) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535120437257) (lf 127552879132686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657385143260282928) (lf 1071984262045827128) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95118293049477) (lf 116558836432926) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 1130511269750145062) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 108861718052886) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 1044943975603830854) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1663131) (lf 127555160834096) (lf 1663131) (lf 1663131)) (lf 3162439)) (node (node (lf 13745439023113) (lf 1130484879860072462) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 8707601867903835865096) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 8707908128071660404772) (lf 15906676933) (lf 15906676933)) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 7822194192156302082076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879620745) (lf 2056248) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 9002947934765865107470) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547861) (lf 140750642413636) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956875) (lf 105564659515436) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 1130511270421233712) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098995421161226388) (lf 9076590800270807924758) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391773)) (node (node (lf 117108525670547) (lf 698136016694919176) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 1098992668690514000) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431)) (lf 3514795)) (node (node (lf 10268885128) (lf 85221681332238) (lf 10268885128) (lf 10268885128)) (node (lf 1441187619047702576) (lf 7674737322161552801800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 882802288551723056) (lf 16577798375) (lf 16577798375)) (lf 94567664025616)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 1130511268542185492) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 116561655931012) (lf 675616915825278988) (lf 116561655931012) (lf 116561655931012)) (node (lf 16040960235) (lf 936845485422542896) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 2097403) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730767) (lf 129752305074196) (lf 16040730767) (lf 16040730767)) (node (lf 16510779624) (lf 1062963868517204048) (lf 16510779624) (lf 16510779624))) (node (node (lf 44531361898505) (lf 105564793733166) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 10402594872) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1153055655092715542) (lf 48934106603593) (lf 48934106603593)) (lf 3326247)) (node (node (lf 47832447000599) (lf 698136016963354636) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564827) (lf 1099009161364930670) (lf 1564827) (lf 1564827)) (node (lf 140752589652176) (lf 17181573200) (lf 140752589652176) (lf 140752589652176)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608644) (lf 747682760361295894) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453701) (lf 1062926485121859596) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 1044942872669356088) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 95668115193886) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812916909) (lf 1071946881670430756) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399313) (lf 882786896731209748) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 140753863868504) (lf 3227907) (lf 3227907))) (node (node (lf 114910844559501) (lf 117659824472116) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 1130533261996294212) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 108862791794726) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 118209782145171) (lf 137998105247756) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 90169080578056) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 17181884534) (lf 7047258149) (lf 7047258149)) (lf 7379382255796850196496))) (node (node (node (lf 4764917767) (lf 6641539521041959993372) (lf 4764917767) (lf 4764917767)) (node (lf 12282355879) (lf 1130538756467507222) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 17181032462) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662547) (lf 8707755023276515573828) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523466) (lf 117658348077086) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943850287122169870) (lf 1130517866820010022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 129752439291926) (lf 64327403610133) (lf 64327403610133)) (lf 3244301)) (node (node (lf 29139004465171) (lf 7896161332227578953792) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1130534361642156102) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 135251742343216) (lf 794717) (lf 794717)) (lf 3293511)) (node (node (lf 48929945346057) (lf 16845488142) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 1153012773199069192) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 8560081975002093977638) (lf 15369543845) (lf 15369543845)) (lf 7379409277394614468624))) (node (node (node (lf 40133852274697) (lf 7084333436405832597532) (lf 40133852274697) (lf 40133852274697)) (node (lf 96768164659336) (lf 16845946950) (lf 96768164659336) (lf 96768164659336)) (node (lf 936859236700815496) (lf 1107963581578280974) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 1153051260133146692) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 109962706092076) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 1130517867491098672) (lf 3288719377) (lf 3288719377)) (node (lf 65426915254343) (lf 82469278122006) (lf 65426915254343) (lf 65426915254343)) (lf 3359007)) (node (node (lf 117108525703317) (lf 1130493675550572552) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 138004279394392) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038111) (lf 134153572876356) (lf 14967038111) (lf 14967038111)) (lf 3178857)) (node (node (lf 1286299) (lf 1071941932995690510) (lf 1286299) (lf 1286299)) (node (lf 106115624304816) (lf 1153030365385375752) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911047) (lf 1044931877552980016) (lf 16040911047) (lf 16040911047)) (lf 7379481334988652527632)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 1130517865612050452) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9395699724) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1062946276331159600) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 116558702215196) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416781) (lf 1130500274499485732) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978771065159878) (lf 7231862348601457147924) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056427) (lf 8707908152260916215888) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398541) (lf 116559910174766) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 130852286480440) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 107763145932836) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 10403020812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371)) (node (lf 1594336947366314084) (lf 16375513176) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 95667712540696) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 137998776074262) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 1153003977508569102) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976881) (lf 114355115524152) (lf 7449976881) (lf 7449976881))) (node (node (lf 80999653353768227677749252) (lf 7084369466302363254814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1107975678689460260) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 1153035863748902932) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 7822284278442500816950) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337364) (lf 1130537660042870852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 130853024677926) (lf 1827027) (lf 1827027)) (lf 3506497)) (node (node (lf 118209782145159) (lf 1130533258238197772) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 108860778528776) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 882795692824231972) (lf 7852564549) (lf 7852564549)) (lf 5829873768000938803216))) (node (node (node (lf 11208302727) (lf 7822131141761518780444) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 16845668388) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754491495030974873608) (lf 747675609374965774) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16309182643) (lf 8560226106682844512324) (lf 16309182643) (lf 16309182643))) (node (node (lf 17043571204107) (lf 7084360466799689891884) (lf 17043571204107) (lf 17043571204107)) (node (lf 7010555477762724118670) (lf 1130531060959739942) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 738672808166719510) (lf 117112149942421) (lf 117112149942421)) (lf 3457297)) (node (node (lf 29139004465157) (lf 1638472) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 140754334302278) (lf 65424633159703) (lf 65424633159703)) (node (lf 761885) (lf 13959299128) (lf 761885) (lf 761885)) (lf 3539285)) (node (node (lf 48932092846101) (lf 1130494775464869902) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292335) (lf 1062924286098341896) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 882796792335859750) (lf 7047274567) (lf 7047274567)) (lf 86871082516496))) (node (node (node (lf 9740205143286557491204) (lf 7379508363183486566428) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555161342088) (lf 2056280) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663051) (lf 82473304375316) (lf 1663051) (lf 1663051)) (node (lf 16577880247) (lf 8560226107782356140102) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671480971) (lf 1409068) (lf 10671480971) (lf 10671480971)) (node (lf 4362477585) (lf 1130531061630828592) (lf 4362477585) (lf 4362477585)) (node (lf 135804116164807) (lf 882787996242837526) (lf 135804116164807) (lf 135804116164807)) (lf 3522847)) (node (node (lf 99516339626117) (lf 882790748243132424) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 138005084799064) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12986944728738600517712) (lf 13288276038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244399)) (node (node (lf 10478164980977407000588) (lf 1130538755930636302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441922736) (lf 1153035862943596552) (lf 140750441922736) (lf 140750441922736)) (node (lf 15503777959) (lf 8560172052492199690288) (lf 15503777959) (lf 15503777959)) (lf 95667175669776))))) (node (node (node (node (node (lf 155659) (lf 98965710602256) (lf 155659) (lf 155659)) (node (lf 846763051944411276) (lf 1130494775867523092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565910847266820) (lf 1153049057083326472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908967) (lf 1153029268558086192) (lf 1908967) (lf 1908967))) (node (node (lf 10268778631) (lf 105563585773596) (lf 10268778631) (lf 10268778631)) (node (lf 11611234443) (lf 15973179502) (lf 11611234443) (lf 11611234443)) (node (lf 16040730827) (lf 96766955749396) (lf 16040730827) (lf 16040730827)) (node (lf 1112522164304265398) (lf 140750776631366) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745353871) (lf 7822230230848925761582) (lf 11745353871) (lf 11745353871)) (node (lf 11879702673) (lf 1130538758212337712) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568553951430) (lf 936831191771381782) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309861)) (node (node (lf 7822230220957885309074) (lf 1130517864806744072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564861) (lf 1130534363923857512) (lf 1564861) (lf 1564861)) (node (lf 141302345490641) (lf 17181491270) (lf 141302345490641) (lf 141302345490641)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459918) (lf 1071941933398343700) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504451858438) (lf 129751768203276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307833233580) (lf 8707908134668730171440) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13624254603) (lf 7084324430306089467934) (lf 13624254603) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 891802896575283236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978770662473870) (lf 7231916391796985692180) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1711431637323710524) (lf 1108013059601662040) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 79724190736521) (lf 7822284277342989189172) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177462849682) (lf 1130512371275055172) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12691760790363645214744) (lf 129753378816036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424567)) (node (node (lf 100615985504407) (lf 85221546852364) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 82472499068936) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 134156257230956) (lf 1990887) (lf 1990887)) (lf 3539325))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631049348) (lf 137998776336406) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 108861181181966) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726385) (lf 129749620555832) (lf 7315726385) (lf 7315726385))) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 1130500274633703462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 90170020102166) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1130517868967493702) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 108863462883376) (lf 2056403) (lf 2056403)) (lf 3227973)) (node (node (lf 7896026205551489900678) (lf 1130538755796418572) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 134149546344456) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 1044925280483475492) (lf 15638241477) (lf 15638241477)) (lf 7379400270195359711248))) (node (node (node (lf 11208417415) (lf 6715389547731715719196) (lf 11208417415) (lf 11208417415)) (node (lf 11879637129) (lf 16845766704) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614601) (lf 1153029266276384782) (lf 114912455614601) (lf 114912455614601)) (node (lf 13724904574675183108148) (lf 1044942872669519940) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9961448974183116652550) (lf 100067101294636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 1130538757541249062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 7231916392896497319958) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277079)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1130533262801600592) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 16509747256) (lf 6510338135) (lf 6510338135)) (lf 3375457)) (node (node (lf 84122707067016) (lf 1130511268139532302) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568176) (lf 8560172030501967134728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 1062940778773020710) (lf 7986798631) (lf 7986798631)) (lf 7379472327789397770256)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 85222083723284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 81373255860236) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 8707755012281399296048) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 109961632350236) (lf 9731907717) (lf 9731907717)) (node (lf 15771984011) (lf 16510050422) (lf 15771984011) (lf 15771984011)) (node (lf 14027382927) (lf 114359142055956) (lf 14027382927) (lf 14027382927)) (node (lf 17248985321) (lf 1153052359779008582) (lf 17248985321) (lf 17248985321))) (node (node (lf 26939175854093) (lf 7822239238048180518958) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751766673) (lf 138001997414456) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553853078) (lf 140747555405846) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227943)) (node (node (lf 1237015) (lf 1130534357481406472) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1130538761970434152) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 130855843250256) (lf 140752589668572) (lf 140752589668572)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 6420178589958019465240) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263595045) (lf 16845553686) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 14430036103) (lf 738667310608580620) (lf 14430036103) (lf 14430036103)) (node (lf 15906668716) (lf 891820483057057848) (lf 15906668716) (lf 15906668716))) (node (node (lf 1155085) (lf 6641611579735509680158) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1044925283906158628) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 882786895388934164) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 140753326932056) (lf 3187075) (lf 3187075))) (node (node (lf 114908697059465) (lf 7896107282434980642868) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 138001863344196) (lf 29140480991253) (lf 29140480991253)) (node (lf 778323) (lf 96768163708966) (lf 778323) (lf 778323)) (lf 3359035)) (node (node (lf 118209782161559) (lf 891797947766325260) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 675614716802023432) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 17181818990) (lf 7315726437) (lf 7315726437)) (lf 6420151563962208682000))) (node (node (node (lf 2617368583) (lf 116558433779736) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368627269638) (lf 1071941933532561430) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745221) (lf 129751902421006) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657384043480219696) (lf 1071986461069115448) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6346382602072256233604) (lf 117658348077086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 891803996086911014) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369429) (lf 114359276273686) (lf 48933972369429) (lf 48933972369429)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1130531063107223622) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956932425629850) (lf 129754184122416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211591)) (node (node (lf 31337759301653) (lf 698140415144149006) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592287) (lf 1153011673687425032) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 7231916401692590342182) (lf 15906676901) (lf 15906676901)) (lf 6346391609265000529936))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 13154607172) (lf 15637815461) (lf 15637815461)) (node (lf 128106595131529) (lf 9076734911060837531662) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547829) (lf 8707908145663846449220) (lf 16443547829) (lf 16443547829))) (node (node (lf 87420906365063) (lf 7896071249239915102252) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288719405) (lf 891809493645049904) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 1153018271696814102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 117110136283283) (lf 1130481580922486792) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1130537660848177232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 13154058308) (lf 1843423) (lf 1843423)) (lf 3539297)) (node (node (lf 10268868744) (lf 137998239465486) (lf 10268868744) (lf 10268868744)) (node (lf 1441187619047669808) (lf 891787498916200456) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257863) (lf 891809487940681776) (lf 15638257863) (lf 15638257863)) (lf 6641611572038928285712)))) (node (node (node (node (lf 80273610948740) (lf 109960827043856) (lf 80273610948740) (lf 80273610948740)) (node (lf 10551960982613777399830) (lf 891797948303196180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125357748953220) (lf 8707538819708075819020) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726091) (lf 8560226095687728234544) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268844169) (lf 117658213859356) (lf 10268844169) (lf 10268844169)) (node (lf 59926403964941) (lf 747687708499165220) (lf 59926403964941) (lf 59926403964941)) (node (lf 13624729743) (lf 134150351650836) (lf 13624729743) (lf 13624729743)) (node (lf 17181884648) (lf 1098992666073038928) (lf 17181884648) (lf 17181884648))) (node (node (lf 44533509398543) (lf 7822284274044454305838) (lf 44533509398543) (lf 44533509398543)) (node (lf 3691421747) (lf 16845045816) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 91270471270436) (lf 48934106603545) (lf 48934106603545)) (lf 3309867)) (node (node (lf 30238650327059) (lf 698139315498287116) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 1130537662861443182) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 15570108504) (lf 843877) (lf 843877)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 6641611576436974796824) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 1130494776001740822) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 8707908114877520871436) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344877742) (lf 1062957271447273528) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740152582149) (lf 7084360459103108497438) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577741) (lf 1130534359360454692) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206673) (lf 8560172037099036901396) (lf 15101206673) (lf 15101206673)) (node (lf 3260675) (lf 8781713156148537688168) (lf 3260675) (lf 3260675))) (node (node (lf 114910844559497) (lf 1474612) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 1071964473856475204) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 114360350015526) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 100615985488007) (lf 1044920335097200652) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 96766150443016) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 792723700276658212) (lf 7852630117) (lf 7852630117)) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 7084261378811794538524) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 140747891458070) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852041) (lf 738668410120208398) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662515) (lf 9076689904751377694788) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907278172292) (lf 7084333445201925619756) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524477583) (lf 91269867700262) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 134150485868566) (lf 64327135043605) (lf 64327135043605)) (lf 3162383)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 1098987171132375110) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 17181311024) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 48932092846103) (lf 738675560569667598) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575607) (lf 882780298319167496) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 882796790993584166) (lf 1892455) (lf 1892455)) (lf 86871082516496))) (node (node (node (lf 9739988966106397196292) (lf 7822203199355556839452) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 13959913552) (lf 127555161342116) (lf 127555161342116)) (node (lf 1044945627757707400) (lf 140747018534926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1684411689229664342) (lf 1153052359644790852) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10671497359) (lf 116559775957036) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605713) (lf 96767425839152) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1062931982679736342) (lf 48934106488855) (lf 48934106488855)) (lf 3408159)) (node (node (lf 99516071190661) (lf 1130494775062216712) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 138004547862616) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826975) (lf 135253084520516) (lf 1826975) (lf 1826975)) (lf 3211625)) (node (node (lf 1302683) (lf 1130534357884059662) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 936823495189987336) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 7305793455477668479024) (lf 16040911015) (lf 16040911015)) (lf 95667175669776)))) (node (node (node (node (lf 2483101701) (lf 117657408552976) (lf 2483101701) (lf 2483101701)) (node (lf 122606218043535) (lf 85222083985428) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687899719) (lf 107761535320076) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 1071953475720118320) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 90170355810340) (lf 59927477723173) (lf 59927477723173)) (node (lf 999913480043151502) (lf 7231871355800711905300) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 208914994790492) (lf 1153051260938453072) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 44533509398537) (lf 123156980039726) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 138004682096696) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332425) (lf 108862657576996) (lf 53332287332425) (lf 53332287332425)) (lf 3457327)) (node (node (lf 87421443301523) (lf 738675560435449868) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 78074452492296) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 16509747288) (lf 1892581) (lf 1892581)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 95667712540696) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 1130511268676403222) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 91268994875406) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944145) (lf 1044949469739221048) (lf 7449944145) (lf 7449944145))) (node (node (lf 9887652990688889487364) (lf 100066161770526) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 1130538757407031332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 1044916484390453268) (lf 14430150867) (lf 14430150867)) (lf 3416479)) (node (node (lf 936845489248256136) (lf 105565330604086) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 99517816152213) (lf 1107993270875504708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 135251071254566) (lf 1827019) (lf 1827019)) (lf 3522881)) (node (node (lf 6715326495144419672198) (lf 1071941932861472780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 114358336749576) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 8560172045895129923620) (lf 7852564517) (lf 7852564517)) (lf 6346382602065745772560))) (node (node (node (lf 13355786375) (lf 7895918118056491204636) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 11141341222) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 8560081961807954444302) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224480056519836713138) (lf 8707800059272789360708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17043571204103) (lf 7379508371979579588652) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715651750) (lf 1130533259983028262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319253) (lf 1153011674626949142) (lf 134704470319253) (lf 134704470319253)) (lf 3522833)) (node (node (lf 46731190509573) (lf 7896161336625625464904) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 114359611883600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 720952) (lf 15101305045) (lf 15101305045)) (lf 3211609)) (node (node (lf 48932092846089) (lf 792718756098211854) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819292319) (lf 140746615619592) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 8560172046994641551398) (lf 7047274535) (lf 7047274535)) (lf 6420241635954756255760))) (node (node (node (lf 9740205143287027277830) (lf 98966515908636) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555161325704) (lf 15570526312) (lf 127555161325704) (lf 127555161325704)) (node (lf 1925323) (lf 6493929535256949604372) (lf 1925323) (lf 1925323)) (node (lf 16577781975) (lf 8707800060372300988486) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 7896161321232462676012) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 1130533260654116912) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 8560172038198548529174) (lf 118211661586583) (lf 118211661586583)) (lf 3178789)) (node (node (lf 117108525670533) (lf 1130511267736879112) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 138005219033176) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 127556637229126) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 10403086356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441906352) (lf 1044909887320686600) (lf 140750441906352) (lf 140750441906352)) (node (lf 9076870068535266164902) (lf 8707746005082144538672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 7379508356586416799760))))))
set_option maxRecDepth 524288 in
private def p26815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168431b4fc98d52164a721ce3f1c8618e47204fc78b9a3c427e2c5df00ae3f0e30186af8d5e1dd27e0c025054208c27dfc14503113ef605281089f7715cc2a74fb1814a034a0b6c16d1f613ee62fd825e9f6b14cc7da4fb78ade16347dac53709393ece2af841a8b2b0c2c1fe45938b2a14cc2c947278f2a1c9a7d8c56307dd3ebe16082c9050e0342792c3e11e4908360fa820c9f5b15c42c64fab814a03427d4c1fb03ea03427d3c4c10cbd1e263cc87889f4b0a1c00b4f8780963e1a7d1c35904a13e8636386af8d5e1d342124f9f8bd210927cec057084d3e6e382878b8efe1e2a7ccc31b07493e5e1c6839f057d3e562fb85aa9f273b843634f9180b23c827c7c07b0e031c047c6c7990d913e2e77087749f1304746144f87884a3e1603d8f838e9a1e5c3634f8196420cd45154f7f8f421d6e3ca875a9efb00d420c46598b561a6c32c854e8f3b0f341f446bf8f3a1afc3b4857e9ef70ebc3504f798dfe3dde3cb874c9eeb016c04f4f73876a1a8232ac69b0ca93dc62d9844b08093dbe36a87029ed715bc2c646558caa153a7aec3350b6a00a41194f558b66113c3014f2b86f21c2c3cb87289e430a1405481089dcf3b9c08e810f18913b9e6068117184503660a2818481ab035400680d8999f0f7c77347798ef215fa627c1f307a6064410b4c4d879a3d72623c3af0aaa159c61cc5810ef30fb41ffc76b0eda1cf2112c1f7044906360f8857f09aa07fa0c3c187001e06321fec3ff070e0ff2396c03f08291ace263848f0a111ac600486b30d611ba605380d28d730c0478442d78f2a1ba2039c5c7082501c6023804900960114085807300e204646278779188e33346a38d3505ae1ae42eb872c93ab16d4118472d84d235fc00082611a3e1cb46ad46b9808609a46bf800104be356c13083651a3e36142da85db0d711de608d8047008a1de4667848f18711de608d804b008a1de44ea8c491e56363a4eac779008a123c2468c508ef3313c08c811b00e201cc0858049008a00044ea8d49189234dc16b82691b1609842ec8d5d1a421cb62da86b98c061ddc3bc86b30d721c04396823106f60a4c1f2831293ab01240228f5513aa3c9c134848f18992756627807100e601240228f6f1e4e176430080430bfa3c8c1b2848f13aa274c6218c531e4210c4242848b09e613fc7b5854e9edf3d54627807100e601240228f2705ae274c4ea85fd0bb218040218c431e4210c4242848b09e6141427f854f18a63dae7b5837b07ca1a5c2c486aa9e43117c7908c449edb0dac285831b097e062a270c4db09c2153a7b5c7290e5a1abc35c878d0ef219e42cc86029e7f000479f4f6986460e927b3c6710d293d962328f638bde10c27b0c31b06d13d7e01f81889ebb0ebc1f64f5b9e861caa7acc7970ee91d8635c87610a4d3d5e0a281c49e771dfc3964c4f989e0d5408c80730092012c02280430002311c6a38d3505ae097c2cf85a50bae17c41308d7f1a3e16d430187770d661c041188293054218a46c04c4f823601240228c4f1a6e3c9e2478c3e989f0d5408c811b008a010c7918c4f1a920b5c6244c4f80860d5479181190236012402580451eae3cec793848f091a09a417f8c51189a18e462785cd0c5d3d5e1aa80431e4601cc0228f5505b20b5c1348c511e4231327aac1190236012c0228f269ea7010400b4f518b3e106a7a7c4cd0a4d3d362e6841a9e8f3d1c3014f4b890a122c27f854e9e9327dc4fa854e9e8f3d0c3bb4f458baa010420b4f438f321c027a0c4d310951c2601e834703111af635e8708815b07ec0564f3f8b66180c78984069e7b1dfc3b04f338472005a37ec48f091a0b8a362c6fd0b021b143b746f59e661bd279dcc451a8a0b5c6994f39829606fa79bc145037d1bc62b086f09e6b0f1c1054f338f521d9a798c17f02da005a797c16902f2005a105c56304153cb60b880169e57125424d8d7a9e533c6c2c04f279a9231042478d469e4b15dc0fb8107044d3c8e2fe825e8e8f1d1c36ac78f0da93c862ec8f149e3307d478c46e38efe1b8a78fc7990e893c7637687688e371e7c38d4f1b9da21da278cc3c104191d263a487650e0d3c5e306847a9e2b00042d984050c063c4e3a287990eed3c4630a86269e1f0c141fa4f0d8e461e543d04f0b8d861e92783c0af0c423c1a3c2c79d0c461afc3c0864e8d831b043c24ef7876e3bda784c3bf07e90b9e1cc82e69e0f0a141624f05835e079a781cef107d53c0639c86ed8f3e1bb277fcef107d13bf611b83c3057d3b4e769864e9df70bf41f64ef98c460aa277bc55d0c461a9277ac31b050a0f0c1d24ef383e215740ff4ef19da21ce2777c3c502e60fba776c20d04120f140c44eeb8aba1a8a774c17b03dd3b9e0fb81a704493b962e884189dc71bfc770c7970e151cfe362873e9dbf021c76ec1ab03d91c7e3c3871e9db7051400b4ed983ee089a76bc4bf09d53b5611e827a8c9b19343528ed38f023b463cf879c9d9f07cc17e83cf07da0864766c7371d971ea437a4ec9815e0b12763c38906d13b161de83f49d870f0c16046f1878e083236dc3cd075a07c417583ed01721cf410086c38d861bc21f8c6ed0f3e1b6a105c1f502ea082a1f7c1f504150dfe1f8837f07dd3b060f88557075a07fa75fc1f30ad20f3c10b4585813a07ba2c1c5850a56160a75ec61f073e153a75dc47f0939) (ReplayFast.packedGroup 6 0x15e4355440389a2100a86ecf771f3d436e2d98602a1b3185480650d78b6642aa86ac5b10c05434e2de84068d6b1ad407350d1806a43227fcc2cd1ff1433e1ed8220a19b0d5c3c950cb863a053a864c5c7082d1ad636c86b4a18f14fc2c650c5882e10542e884eaa18715c41114cc79a3e348c27b8cc69dcb139477250c180be3d8a554caa71552153a85fc4e50d2942f62bb8222a177016c77c50b99d96085a838c04f20e142de2ef824ea16b17d42184ec79d8e0fda329c6990ca61a5a801c051200540ae8158f9ea12f173420b508d828a3be2840c53d0a8a127a836c0c1002d416e35483fca0a715c476c50498ac20f1410650218ac208227fcc0e71ff2093a801cf9f0bd20b348154ffb9ed615bc8534f598dc6002277cc1c1038a0f7c776c5771db13af62fe84308f533dac2b78f58831b155c0c6479f80c23fea3ccc44720051e5e0fa8eec8f2b177c84b47918bc242023c3c0490f1d1dfe02b90208ee71a7475e476d87723be23b5c44320d91d9602290708ec70124816475980a6414a3aac05720911d0602b905a83ff07c40ff421383e6084a10cc1f3043108060f8820083fb07c40fe421b83e6086a10bc1f3042d08560f982148e6b113c84646f38e821bca36fc7410dbd1cce3b6876a8d9f1cd436746bb8eca1aea398c7650ea91b763c386dc8e4b1e543ac47238f2a1c8a35bc79f0d6d14c63d485308e431ea439243198efe0c6238bc77f0f211b4e3cc86d28d5b1e5c356459d8ee61672298c7630a610e1639983848d6f1cc41c243198e420c62141c7170505002635b80088d6b1ad400446ad8d5a002235dc6bb001141660fa9058a083014482050b38ac23eb2817c057205d40f6222903c9f4f1a6c7d34fc18b763f027cfc0571f3d1ae61ec86b88de307d4378414f83f2053a32fc69b0cbd081e0fa8206841307d4104420f83ea083a30fc69d0c3d088e0fb8222845307dc114422183ee0882775c3bb1dd541962fc90649e4701ac79150b187320e4c1b450198bba406421050af897e141a856c19f002d42662279098a157177c84a8250a1530d041d242c98902153a161c2c307160b22853c53709454296341850aa11b00ac84650a38bb6425480350a18a663d6629b849e8e1717743858f591fb5427e2e6904a9deb0f7477a509d865206223a6c5350a0d1c2e385874d04a2109c1aa84f303893aee30a8ebaa1371774357509980563d54789908ca12f020484acf8b0c05424e2d985dd1f8542462a28510a11f15cc285508d8b66402a845cf0107cd422632a854f210f053426544e38292153a26ec4e309b94216169824ea107177c8285081a0820b4c815507f8bba3e8283ec10d00f541ee03383651f7141e62ee8424a0ef00740ed807ca0eb03fc00b507389ee109a838c5df205941be053854ea0db16c47ed506b8c2a1892834cf8d00f9410e7c980768a07140c82150678932153a832c0690a0a10c27f8c0531fe1418e3c8877f0e220202252c03f082d1286250853f09491e3e1ac8f2b01011b5e3cb86d68efb1e3c3be472f8f521cbc1c250618c1616aa82fc14303a2134c0158162a04313dc810505d8b863c42810c5e92042416e1ab902ea04f00c404f479380ae409c81747158cf21e4c38a44f18d060db2276c4ed0a6a13c2814c0572051409e8138714a0434084213475181ce1b643a850598ac6082282bc5450a7e141a82ac38b05b91b963cb86e4a0a7165c828c35704a1413e24f904d8a8a141a825c03b082d40a6812902101011d7e0258745a05201f2294c74509a61e643af8528a0930d74802902f204340843aa50478b8600ec822c461082d410e27e854ea0831784212503f835e07b281ec04b20491e4e39a87928ee31e643b8859c8f1b1e5c3c64003800606727d1c0490103179c7d1407f80fe0004040503b8042101a81cc5e91f0d40de37686f6a06b0a341d24f8d9f1a1d12819c021202540c62f3835d04a140be2f48250a05b0b34127502b8eaa408412750298d9e409e39a87571f3d40962f284f5084d408e01f81ea9fe71dec30142b39e563fca156c2b3055a0e92810c7650e25407e2d48636a03b0adc069501b8b5e180a80cc603202f3ddc3ba5015859e093a809c5bd09a2101a808c60d08f1143e2318f7c8a1b143429e850ea01f12fc285500d8ca617442d5500b89a6101a804c047033a000c03e500786ba3fca802c5e509f6109a801cfdb00961dec800c07d0d9b1d943664fff8bf20dbe02f843086db0db41c8836e9ffb00bc0938fb09ff707140e1800f01ee027a7fcc70f0db31e3c36c4ff7801e002c0df4ff5801607027f9c5df00a609427f8c143039e0d5c128819d0e221b9e3bf86e686a712dc7b5434f86a60e241a74fef8ae610a42834fed8abe3fae2b6858c9fd306a42ba850a9fcf05d42b184ea8b2315bc2c841c7838e32240ed8d5e838f07640ef8c908387071c00981c29fcb36cc696833b19353f8e1e785690ef13f867f08c911abe073c6684fe19fc232240eb8c7c9fc307740e88cc88c5f05140c1462b8abe16322d0c62f0b4218aa7efc7a30e3b1e1c38e4fdd894a127405581089fb717743014fd98baa091a7ebc36504ed137626e854e9fab185431b464d8962155432640cf814a033a113c38d070e15c41134fd381fa005a7e8c3df07c2097a326c6230c993f3e1ee83669f9b05140e04fcb8b3e)) (q (ReplayFast.packedGroup 6 0x7e40fd86d3246e3d4c01e823d03ea21ac470853b0a9248ec0b084e911ed48ee509860d11e6114450f523780de09d2917c4051f1a01ea369d237243a046414e921f0032099491d89d701461b4c917523b892a1924690522f803248bc8c446d38d921b4c05f523995821a3c55c523784ca2a7a91ac4d70676238a919c48f16d148c62b49208a45f077c555522d8092405290ec63d150d2ac64e2868b138126ee558921d13752ac614c829d156148ae91582d1059a2b82915c54d0a8614ec2a489db059e3d22914c6491361489e7c9807aa44b0f3c1f552238bba3e1a910c9bf0c82269290fc1f903f6005a90ec29b133d486e0bd81ea8c371a7430d854ea433155c8d45217836606e400b5215868e0b92171c28b05c5484e1ef857503760892908c3df034e0882907c5750352088a906c5750352089236fc5571efe3c742c041218b06048436f876ea417151429f850aa4130864155c6f50afd0a9e1558381054d42462b99091094d3dfe1db80b904011a9e2ac86650d4e3dfc9025207860e04fa902c4bd0a2e1362901c5a90ce50b962e9824685c30b941c982e0a40315cc0d1850aa3ff05d482c51ed878a47b28fec25506d947ee0ba84e8a3f306b40f651f78ac23bba8fac30702560b8a787c3d91e1d47ce35491a0a3e30f641e086a907f1477e8ef87a0a3df1204056430987b20c241fa51ed82e6081a8dcc15123713b161ec8ec4a03f169c80f51eb8ac20d4a8b4c28122d147a61de83f8a3cf1cbc38c82a4a3cb0f641fc51e38abe4682762c3091d89478614082ef05513c3618b86651e193cb604b81ed027207bc0a2806101d63cb28efc75b09b1475624091d4a3bb096c7e751db87ae0fd28ecc3b50cca1a8a8ebc0c90186005a8eac0ed0159474e04b81eea3a30c6c1a651cf8b9a10628e6c3e923973bc435251c98ac21bc41f78037018a059400b4f0d876a3c3435151c78ba2105a8ccc3c72331130e261814e8ebb1bcc3ae51998ac24662769c08703d91a7e769869ea38b06b412f51c3877615748e0c6210d4946fe11b834a87f70efc18083faa37b12fc28451bb885a16aa8dcc661069946de25b8592a36b05ec1a651b38abe0d4a8d8c4cb040946462d19190a35f1584354856f0b1d46b61fa83931df915ee3d287330af546ae2b88ccea33f0f848cf51a982ae07fa786cf0d0679469e1cc82c0830306041f743fb87b20fea8d2c6a92339468e18b872ea34315b42c7519f81ea414a8cec55f0b1d466e18883fca333032c1065197857e46561448624a32700fc84b51918b521892670c25505b92f462b0820c97570f5c1fc4ba999c22eac02b805517512eae6708bd100a62eaa670c0470092012c6704f83809211142f4807d1f06109a8c7c5c1224946360f18fcca18311a4860518ba26a0cdc8975189808a044c03b518783b2448c380807ea30b00b489a87492025081601b818b03ea08142a751838b8e129276dc0611db5460608f807ea2ff17a4127517da24a04647c7517b8d9a01fa30ec61d074943d603190f4a2eb16d400f86c90d8e3d0c77089d5046642dc1d8828122e945e600f81191f1e45528bbc575044901c603e807100fd45d62ef8049216e094418b83d1070b0b5438f8384a0d300840ef90692025434e26b90d2a2e700843cc51718bbe180a8b7c5df1ea945b6051824b22d70394358c1970d6145a639787190551459e00e845120154596397879b0d41458e22990daa2c30cd4116514b8baa452a8afc701046542762e0909ca2bb15d476c515b827e035232bc657064d1b2e3658f3b06f1456601d8414a2af044c7c351558b6a44928a9c5d50082106a8a8c01b1f0d187630e8290a29f008403e514d8292132a83ec01b008a41f28a5c04108311b8e37182329fe71b347f9514985a642da8a3c45f209545160e6807ca287170480551418b8208c41498fb0a27f171c235904a9dcb00fc772513d8b7e449289dc5c72089419e24b9066a02b178c80a51398bc61d8a89ac337226944a62f1801b021a44a289bc7a70d4d44d62df8232a2671704202513186360daa897cf5b06f11b8e3718162a217134c885512d8bc6093a895c5e300920454894c2d300f63e4c1275127808a41047c180788da31ab436880bea23f013c88f5125804a0a6411851238056448619a8232a0a3014c828511f8146043c7fc4fc380ae177c2d984391f85444e0168439222608ca880d1010eed447618d83dd06d5446e299850aa233068c0a7511787b23b1288ad02d1f163d52889cf430eee3f6a7ddc4bf1f75423e25f908ea22314f42c6474b805a170480583350e961af4119510fa1ba1bfa886c0330585442e2e082310e92101a3eac8190f6a064c3ea510987260b123b0d07309ee1d843a951078bbe44167ae85b51e8d417e01581431eb2417a881c5730a0d44067a18232a1ff15dc11246e38dc61c1287ec35721ad43ee2ef90daa13b00b42038233099a427287cc04920ed43de2f48057059e40aa87ac2db21e717dc12f50f183ae0dea871d0e3084141ce02a907287ef0f5c1fb475180a241041688750a1df0c6c1a450ed8ce219bc20d50eb8a86153424f50e98b8641aa873c4e508351d1e2d28624804f16e40518027053a02fc3a38404a1cb139c0c44eed87b63bb2871cf3d0ea516468508590a107014c84145298a521cd2851c5b3214543862af84e8a1bf) (ReplayFast.packedGroup 6 0x2692524c0e515de192c5a24751a4762d8c2238b4484b30394002804313a62a0c12c85cf0ea22d3457789e9135e028c4ce907d0d8e1b5c07382d113e341ac5a9499d8866114c7a28b248ea3001402189d30ea2111c2ee91510bba111c4ca8fa11339267e2f487628ea32a0c57d89f1136e2dcc3a88b8504b2173c835425981ca001402189d31506267c7cb807b0d923d0c12c8a48955f095c16e4a49969a2bbc92289d5154d09664e9899f150603947cb9223000a01bc13c825900ce274c021899f150603947cb807b0d8e3ddc3648f4315f62abc4db89f11492463c8be8751200a2cc42df8b85171a43645c44f979f2e49545b98b4d08a62c947e38a2296e7111c2228b72a257275c8208ab4960349545778afb160217647c340e5800a01bc03580e504f144a622f909693eb2bec2298aea93bf178c80a824f05a6277a072c00500ca01ac02180e5091a494c4fa8b0115d62b144ef8afb134a114c89449f5a25644e44fa864113e144e64ce86c71dc2490c3b291391709494e22f8f44a25710cc7a2925314872cc42288b7281cb00144e9912b01ca290c22c845b16bd290e5b1845716e50396032806900d6010c07289b7149227c456d924124cd0396021806b00d2019432589eb148626c4569899d0036028c16680e4933b41f44ce512b872a0014032839f00d60b745418ac513be2bec4d28af3003611648958b0124d318542fa86369e533ca43524f4f95a60b344f549ab93562b1215bc2b701a928c62e68aab08b615340fc85430a7615240fd803f24ba005c55480670bba28c40ea84f720e61d4c79e8f4f083541de0d781e89f1b3e3483b46e38b7e0cec3715267803641f405180e581ca1b1a932c3572315498e16681d306ae46247c9824aa4c33b8c118525f8876109292ec1f903f601ac00b4f8f8b8200b47c782308d5b074c03f40e58dae3b8412580e5032e1ab23fbc2cd0fed48ee220923aa4b72bcc5b4901515a549662ae83bb0d49495e76683eaa4ab2bec2238aeea4a7114c22d8b2ca4a31c7439d524f8a3a064c5224f599eb2058a926c4450efd492e0ea84f71f05274e0028a65133a043c08c89d300b225ca202c02d0b8210148c75247a496491c21c844f1691492e5928b3108862cb2923d247169949262e6803508da105a923c43716e510163a48404a08706bc82146a782b61a9a922c54d0a8614ec2a489af05322aa2921cadb0c822b82920c9f1059a2b6a54bca97059a275a91fca9720e22aba91ac5cf0c4926ee20e89ba817b02f48b05229a4522cb42268b5ea453114422b8b28a43b2c240ef8b2ca0871a0c1b54b95866a210a5abc07b1f264052558c049208640524d5c9a115c22b3c3a889da800b07ec0fc838d073e001479982be8fe726ac4d789b32066409455847e5803600844d547df8fbe0bcc17787e48fbf1f7c17c87f293f32d5c5ca904113f13fe62f08f86967f269c5868b09153e012c2e0917c957b271459f918f15793dbe0278ff8800b168400240bf9ede02fa90ad215088a10ec5965215964a11445a4499f803e006c4cf4f85807a48524c0c04b1f0a40f24bec48d12fa114c223899692fb260421c897c930b26142298459165126164c2844b12f93d4e9118a22970319045bc4b6d808a27b2511c64116a5272632589b09383190453249bb8a9a150c24e47518146043c3a84997891a2c924b6c04b084d25ae30a8f948e0716cc2da8aeb00822a6a36ac5db0c051b4e02584ef83be01f20a9c5a50c5902f63808076804f2e047e0400594ca2a0c90f838d073e0b1490e8005017a02542a4853b006a00c42748027053a13bc47988f70da6287c0a98449142e123450d46d389a629ea277c03514dd054e21b88f2817b487c90e8005071a0e7c1628027017a0a7424a896d021e04e43f440bd853a0e341cf82c5130a0474369402792d600d401980311376191c4db80270d1e2722013c997133e26ac1c6853b073615244e0835109de48d2002d21d000a009c4d7848d2451009e002921d243e009c4ca80bd088a26ca05ec0190226012c03d86c91e3e3d0c0a9899f0b7602f20a9c1f903f63d4c01e89ab132e16e48b389b2804f00640138647136e12544d88441009601ec7c386c90b2e17a47a189a104ca02f64dd8231133d009e08f84951361001690e921f000a2db491f80270c8e12544f840278096046414e80190146191c0138b31008200fc5578a231f821bfc38187070d5a1b5436680bd02a601da013c1190876009a91fc48d0c8e2d3291ec453080948ee22c849b16992e0638386cd00e12db608c829d00de0e341cf82c50da705043f44005853a487490f8019071a0e7c162839b0da608ac2dd8b81247a0014025917d087611045948b6d007e0d4450d833b11c100165c08119053a01bc00c838d073e0b1400287e9027a126c91d40058b76449438186d502320a748be8005017d48f636985bb224a1c1c366921d243e0064246923d22fa41f4025849513d148f65c085bb224a1c1c3668119003248ec025843b088a01dc596803f143e076458a523b871a0a741cf82c516ae08ac1c6853b073615245a48451164a00fc1a88a1709d60cec26a88e2970316ec89287070d9a1c0c36a8119053a006405f8005014645f403b868f170211140ef8b0d0936278291bd237168a115c5a45237888211145af46d3853a487c1c6839f058a))) (q (q (ReplayFast.packedGroup 6 0x4ac00d86cb0fe600144e989b11366269c0ef807f0d8e3ddc81289c50bda190c3d889be8fe704ac00f8a5b150609e40fa81fb04b11b2e00f802103ea07ec38187e504b22a8a095c04b04f2039454181f503f61fcc36589850e063ea409580d702160a4c15d807b0d8e3ddc8958f8f13ca410459b49858d9626ea4c0c11f136d25f65378f8f14b520de051916a8fe7001420e80e515061cd44dd8a8301ca107400287350096274c03d86c71dc2299413c8703106e25f4025807b0d8e3ddc132912b0d923d0c78f841d167e44d44fc868b0fe62af48c78981165925f620e89ab245645fa41bc04b13a601ec3638ee1000a018c543901514bd1cd61cf83950c2a17ac31b8735092a2aba39ac54d0a861cd431b47b18a9a150c7ea8735820a127a381c46b212d09e6532800b000a00e401b803b003209e436587030e6a1ec4025897d130a07644cb807d106e1b1c7bb912a932f2cdc4f28113224d26160058005006e006451389a51ff125f658e89e10bc2455a41bc76503b2400438347b1964a285c55389e9161a170408991868e6b07d40058005007600dc13c86cb0e061cd406a82930072006453d89ff14b6442c53747358a9a150c095849c8e07002c002803b24291b2e54190e901c90e362f4902a84f301bc13c82490d9509e6072800b000a00e401b803b073e0e342a183950a760e6c2a4827914be1c0c2328f65091e1bf479186830692142c27481af0f621cd45518b09243a2e523d8c00b000a00dc4ff47358e6a1ec408989ec8e6b076c7a0470384f2002c0028039006e00ec39a811f0e051cd6072800b000a00e413c803b00321cd43d881db00fe1b2478f8f43106e2c248a18a9e906f002c002803b0072006441b8aa321a648e241bc765226a2cec3478b428f632cb45558b150f5717048c347658b82448a3a8c7510f6205643e1475182c2056c3d547358016001413c8037143e283c0058005007200dc501803b1426170450d801901ca2a0c0ef807f0d923d0c118829320ba190c51347039652286c6908b110e962d7a365c00b000a00e413a427984f2114456b845101ca002c2198f63000a00e401b803b073e0e341ca839b2452123424786fd1e461a0c1a4836b13da2aac50f8b79162a06bc168833503b220da13cc00b000a00dc01d8a13159609e40ed8b2c84f3002c002803900762a8c01b8a1300320e7c1ca9229091e1bf458489e51e460cd48c483550d9503960378a8301ca09e4219909f13ea1c0c229898512fa1d42381c27901ca2a0c219909f148518a601c801684f329fc037862904f2006492e827c84f31c0c31480e504f21cd44e0841d24ba00ec4cb8b288e6b039431482790e6a497401d8aeb0ea3190459b473581ca18a4381827915061cd43b28b690c822bca39acaeb15961d440248aeb13ca044c39a807a8ecb17348a3473595d648ac4ce42798e0618a40728a8303ea07ec39a82790016010c0328765091a3ea406b810b05260aec03d8f8f15362a5c4ce476595e61d9456949c1891a2b4c02489c1091a126c3b2c9eb0226489c3b242798e6a0394037921f007209e24e4c11300f526763638ee1216e490a3a8c0db0c821d4239ac7030c521cd453289c9022626724e4c49b091a2bcc4dbc11313d52696505811313951cd6072862924ba00dc38187351416286c320848d144d1cd6314925d01ca00e4381806f03ea26943648f1f1e861cd44db849b091a34844ea829322b527062468af2936f2e0457b49a580f601fc02281db16da126c4cec9c10ea315342a1853b0a9248cc7a447038c962992314c0e500de2a0c4ce87030c520064010801f003a27243a884a903ea07ec06b82bb154611e484f4751950607d40fd89a501ae0aec5518a030b9a106c2728aab14622ae491f8f8b0ed518a60fa81fb0c521d4408580d08ea3192c3149223150607d40fd8b451f5204ac06b89e905260aec0228aa700f61c044ea462995061854314803900160a4c06487511e86275452d47518ea21d3c83c8a728ea307ec0fb804b0092011456789e905b60422314c039006e00ec0fa80d5021618a4364807b00962c9450b8aa70b66461c586462995063d0c3a88a13154616d411986290676172c59d47519e3e488c50b873516911c0e54181f503f62bbc02589b70ea201ec36486cd1e861dec51180d70e063f6a511ca8305260aec4ea8a9a8ea307d40fd8750936f012c0fa81fb021626dc00c80d0936f042c0fa81fb01a2042c4db499d81ca26740858a2315de012c7d48019136f17740fa80391536035414989b69447042c0fa8a23009617743208fa901aa006401c8293156a26de4ea8f7908492676072899d136e3d4a4ebc29301ad26960fa81fb134a034406b812b057634824dbca830032007c32089b6939315340fa85430a7615240fd8259155126de0fa81fb04b22ad24d2c1f503f609644eb499d81ca2a0c0fa81fb16021d4600c801f1536096615d80d681cb001412c80630ea203949218ac481cb001412c80630ea22a0c072899d134a26dc00d9220936f177c002804313a601ec3638ee1216e26dc1678f8715dd26de2ef89d31f0e2d4a4d2c0050086274c57d89b715b62e1400d8b56933b3e5c4ce8b7316992676223899c8ea3096424a800504b2018c07289d30ea226945a689b715b6006c81c49a581ca09643a889d3149217747c3801b1392) (ReplayFast.packedGroup 6 0x14cc29b84a69f53016c0df4fa19e423ef41624f9787320afa5c6c237078600c40178b8c9f1f00bc04f45458ae615127c5c15106913de600681089ee7132c2a74f6589aa265a7accd991b3618e46cb433f867e0e9255cc28915713d4e0a881ea96bf15dc1128b5f1db13d3e306827a848b091440c4f49801e071270fce1f1c3618e470e4f4180ba3ee2773c05d21e53b36018834e9d7b13543514ce1819a0afa5cac68303760daa1afc19106bd2e3677e839906912dce840850896530c6c5948ef50d362dca5c4c3cb06ea0faa5c2cf9b0ccd2e0618e814506912de61d786a296e70c6c77a83dd0d3a09725b6c1a903d12da62b989ba96c719c40bd834e949f0f0c527834896bf067c58a4b578cde08fc1a7428d851a2ae22a2c5450a112d4e2148474969b0e4c1634b4980b201840f34b45885212825a1c73907d91f960d487e4967f3b448e04b3b9e16202a567c1510cc22b3a59bc5511ddd2cb634e828907492ca61e182450cde0d2a592c1a521592c76311828105492c560818fd2962312fc7f34b0d87aa0862580ced10d490406082907481f7040407d4a8781c20f545434afb8aca153a57bc16b02fa005a579cf0107d92bbe76683ec95d73b3410c4ae1879a0f3c4594adba0f607b256bc0af10152b4e17e8290959f08dc1a74acb87320e2c1a540fb81f6005a562c167002d2af618f865e91f7188c47d4ab988fe187a2a2c54509392ad61f7820d006e034a558c20d07de00dc7d84aaf9dce306c6a4811118812aae08d8c1a86a3293c1a84aa7a4ae313a1f3cecd07cd2a8e00a81c485230c4c6ab40a981520a4254fc2f1189926ce2b189b295370f2c7814a978e7e0faa543c56b043106061e2818094cb066c2b5821694bf05ec2764a5b9dee15747858f7e84bb16ac33e825d06d1293e1cc82c68d03183434c467d8cfa1a042d54a49878a0fba522c5730945290e214850c9473177c88a47d588721f5251ac04924c513be02484ee8da711143694027804a009a518c5c1222514a62278528944f113c86b4a238872424a50fc5d10825286e2d886d48a8716fc2a14a178096497a353c3b50d4d284e2639200941f12fc8fd4a0b876646a2038c01b00e1280e1e191be93ff116c87c49f9805245824fac049229100ae015900a93e300ec80e49ed809e40b2405c3bb10150ade09a82b693d700b489949e98be63f524f2c05722fd27862ac91d893bf114481949db8056434a4ebc05b231906062b18180939f015480249cb87b6414a4e2ceff1ee527061e0820a8fcb15dc4d543418b9e1f920a3c341028d1c0e2e88702937f11bc86849bb80d63af24dbc0411fb126d61ed920c93670fbc10680a51e6126c61dd855d0dda3b440ff91b91dd526be12a8fce93570f840838228934f0f1c8e449a58ace155c2bf49a1936a26cc2a7499d894614dc2c5499b878a082a4cbc0a300463d624cac56b0326085a4c2c0f7027526062bb897d81ee3b6241bc3dd19c120661e191a7237d202e2ae82008ff7018c7dc47f5807e13748e747f3877608023f2c0390576091a3eac0210b661e642ee85b31fb600843bb87751e3e3ddc203851712d91ec67e882248caf007c2da8798828f051c32b4791809242da39acf1f1e864272381c03f21cd1b2e23490d08d63016c0a281e3038918a60fc81fb0c51150e19d8232873f0d5c855427980c20722095c88f017223ca072c0e512e604ac35881f903f6021400b412b8d6204ac7d480048257022c541839f0a860e542a486cb000a274c02f805d00b2016c16e850902561c0c39a8afb15de28e457b827909ee206239ac6cb000a274c1ca805d073e016416e87030256017c2a1854900b6142454181f7248209e439a80870fa91cd651a82cd139d09e6923924904f210fc22a8b488e07017c2a1854900b614240fb87f50ff61f44043924f0f5d04ae365800500be2a0c39a805f02551b2e7d486b1801600bc002438d80ae0e322a6c0570f2109e67a78af284b300b42e08230825715342a18059094d039654180e504f204ac12c92150e0648da12cc27901ca2a0c2a6839f0a860e5492e8259000a019416e87e5094609e492e8a8301ca04ac38186b11596114456b46b181ca2994095827924ba09644e9800500d201945418395073e0b743f287030d961ac402187b108a22cdc90e8ab08f6329149318b148d63279422889ec84b32a0c13c925d00de07d40fd80d7057609d2095ca6504f22a0c07281f903ea07ec12c87030d9604ac92e8465091e123400b804300d21ac47d480d702160a4c15d897c8d630e541cf82dd24560e6c4e9807b0d921b1c77086d70d62277c4d089db146a20dc1b3890a8d6315342a1853b0a9226fc5708f4922da293a12cc259025704ac539425984f2487c35880e51506411c13c925d14ca0e7c0fa839503f6010c03282dd0fca09643d847e58bde3f523d8c9810f62190c594925b0042489a3d8c1f503f62ad459b89d71f1d1ac63588a65025600144e98043150603942e189af003601ec3638ee121d6018c567901513e11ac613c8a65000a274c0218a8301ca170c037839f072a49740348065208a0b7409e87e500f61b2435889a11336265493189a68d630e6c1ca836703ee1ec451a89db01461f5c358880a8f631fcc3d887f7139d1fce3fb89e08f630e541cd835706ce202a095ca6504f20394541841d0096)) (q (ReplayFast.packedGroup 6 0x12ac2588816a2b7004c8ad4bdf97be077c2288e3a97bf2fac5ef843703ae2fd48328bb28e9310ec0e98e8720ca343a204c74908114b4e1de92a507f137166e284371b8127161d482f90c4627120c8c19107a60aaa107c561041d4b462af8ed686a30f0c11b8350a06f401481b8216a59f12cc7b552cd85f20b5a8dac31b236948661d782f90c46472c16b43e986e20fa28efc9e10cca477a1bfc73f06fd1b4e00f86d28a8700a42a1513787664862264c0ff226d0c9619284c8851b18cc14652bf803e3482385c0570e15450601691409e5315547944897912e144c44a45c5875a4afa122c5c504894b2e1e683cb12254b265f2844b17fd4b1e7728348a58b0ee435152c3876e0802960cc4d1169090e0bb824306912c061d78b00a57f4344100431d82ce0c7295ec5690ace235295dc5550afd4ae62e8841aa56f038493852b58ad21f724cac3cf13293b264d8880b07323b22586c0e116194ace2b98508a5631c0c56552af80d210c237ac6f50b014ab62fe85aaa51315a437586ed1d961da410c81170b0131066209289173e047c62452ab851e187a954c59f08614a9e1db81fe91b70bc417b88daa54b0e441c3834aa54705cc0f7504da09a129a950c015001e034a0a4c14903094a7e27a9018893b15042a5849ca53b114c72d529b95ee0fba94cc3ad04014a5e8328694a52b012c5115115a22a3ec218ec4c706390bb6176886905e2218a176c2f705da21d2949cf4508261cb42e8834e8833171c20c5291847a00fc1a743d987ae0f6479147d98aae154c44a47ad8f5a14843ec4c23878a05f401d82069557308c5555225875e4892947d07b0a0d4a361ea82aa8f6317ec83d87b0a2332c0437b431d863a44620a9c59f02a54a2e1e783eca51331040898117177d0426006800b02114a1e6a58d890c96365a562c03715894a1673d8e93088e2fda941cd1b0542358a940cd970bba35f28bec19b05552e76088811517391bd637a8216988331048be8d48855715a41558216a4ff02e442d52659a4634e46128d9d1abe33440129264a4fb014c1cf527b82ee059c58a4c23a4f6308c08c8bbea4f7047408f8b9c955735245558bb6a4f3059c0bb8100a4ef06a428450d9897e3eec24285089a7b0b441668d3c9b6f3bc41bf47d1875e43645bc47cf8fa2228c17887ce8fa30bac17b87d0986330c41508db6a4eb15a41e792738b021bd410c527187aa48c2904c569079e4822937c7330b052a8e0088aa2970308dc5c0526d81ee483a935c0130016062a8bfc0f7242119a6334917ea40f025c903526787be2602931cf2f03dd25f62bb83db12f9497e2e59203a4061892205c40b09cd496e31186a686bf0f4c1af4a0f8ac6283a92ac07d0e0208c2858c56304193de602c8f79013d20de12a90b1106d493e033825ea48f181c34b52458976128213cd23f04f1439e91f90e68c3b0054190861c99c308e46705243819a0d8e0b8820682970d8c0a55241805e3eaa91fc0150026042291dc49b092a11ca91cc5d10ce548de123803d03dd052e0a5865b064d47060d091c0a4670ebc1b889e11de21e72915c671236945961ed90fe97570efc5d5429587620a5419b832b22c90cf61d4833ca4530ebc35252058cf613142835075a2a23e3a393cb1520ea005a32cc5f90cb11be60ad920486bf1be4393835e8d6f0a041d886b686bf0c5c1b9835ea353167c2e790f2a2d715cc8b58a4486631c6c35b83310549195632a867287cf0dc41f34ef39a3646a477952278a5607fa32ec65d098e0c9a191c32306d1429e29990a68cbf119c04f44c98992197a911c015001e0342910c01501a1487617f8285020e20da90ac30b23b5480621484789e17469c78589e0952f46e454b51fb8d061a5a8eec02f01a147662cf86369e130c2c1ed8f0886d70c841b54297852e1cba8dfc277237e09f28e7c5ef0b550cbe01e827a85470cbc15151c98c1a09f24d7c837073226ba0f0c1e10ddd46e61dd91b8a3830c844d751bf80660b927d3c6691f4d46ee0d7908ea3731bb47688ef306723baa8d4c33b1dd5469e1d9855b02c207fa8c7c3cb07d53c1e1dd855d0dda3b44783518d8062060a532c3d314c93c1e4058f070d49461e2f68686a2ff19b42d550d38aba0eec869880aa2fb04545db516d87560a927a4d1511e92034a8b5c4a7085212ea154c3ab0551458630b84a6a2b7002c0c25157869a00f41a551518022002c0695149877a3c3a8a1c5a11b5544e62148b738ae62dca313c5cb0c4d44de14591eea26711fc7dd512b87720bec311876d0d433f7c35051278b9e189a12ec31b0cde19ac12e50358d3a40d231ac6330c6a16aa891c0af23dd445601b8039069d444e263854e85af0eac1f641e185ae0782885c4a3094211fc8dd4b9587be2e5287cc3490ba60d32879c27704fe017412f50e780c206fa86ccef107d9435e1ed8ed8999f15dc66750d38de644da868cf0107d542de25d8d94a15b0a1417f82c0a13b36246c884d11ad90fc61f88124a08b156c82250939f7a002c7d55075834a42f2823c55b075a41160ac81fe9f1708ac7c5503380b2017416e502d83564772815c3db07f117de2fb8636a04b14fc80ec0c50159402e58a90bca00b0eec7795001898a19ec3358abc9fb30c6c1b34fd583a22e927e9c22500c23b627e8c3c302fa03341034d519a5e31041698d509f9f) (ReplayFast.packedGroup 6 0x9b461e8a3b174a1ddc78f82d10bea1e7a168c26300661a7434d85390a8e16dc2d58acd0ba608fc57289db140e078c0a290e484f309c4131826d187a28ec5d287771e3e3b8434e854b0d360e8c2a08539000209e416885f90a0a419432c85b70d0e174c1aa87b315b22b348098ae48f6741c412682cf0f6627bc4f3901313f51ece91d8a8885a3098c16842dd85ea1eca13cc26304f20b4653a805714c109e6131826d187a28ec13c82dd05a11e7e3208ae285bb123c5ef848f05ba119e3258b1285bb0d643258b7085a309e4131826d187a28ec7708a6120e227f41ac89e284f30e741cb826306d209b461e8a3b1dc20e8413c82dd08ce0b4483882cf13ee17d42db8f1513cd0b464ee82d115c617d42db8f151599119e126890b13ba119c04d8ad5022e1fc213cc263187a3b8413c824d14c109e61318a6104c609b461e8a3b059e0e741cb83690a8e09e42318fef09361ac45bd8b39213228a213cc27104c60b2c1ce839706d200cc34e869b0d2a174c2d5842d0f3e025c5af827894773b841cb839d158e2ba42ef9083147631643bb8f1f18ce0da45838359010240bc5788af918ee2bb4231894098ef000401990991e7e404c50684cd160a0d1c0f18fbe98cf2ba462c87771e3e3ddc34e854b0746150429c8af91f3e2bc42fc86590b6e173c2e98aed15fe100c5824c3d84da098c1388775187a2bf45638ae918b331645838af90bbe4354582869d22de2bb480d900d15fe17cc9248b030c7e2bd262cc5df0c06406c2d98aff15da16dc9248af915ea40a431f8af10bea2c0a61ec77504da098c1388ba5150116de34e869b0baa16aa201c5b708052fd6166849b13e52e96019869d0d362e945fa85d50b5617d432386410c962e448948b6a97eb1a7434d8bf50b56175c2fa90db185f190459c4bf58b9e174c5ea85df0c8e2b7a5eac64721aa2e4a5d2c3a1072e2e945ea8bf505960b74617864b092a2b52617c38d164e45bc5a54bf597ea2c3c564864b1626125480189e2981717742ef8ad097eb1a745fa8bfd8be618da5facbf517fa2d048b78b7e97fb0d648b885b30f262c9a5facad10e922b325eac69d0d3617542d585f317aa191c56f924917bf192c56a4bd597aa2f7c323864b17ea40a45a89249168d2fd66d4924916e12f7e59186d50b5e192c5614bd58c8e192c5604ba5974a2f3e3208b54974b19043238b910e922ce4924864b16d52b0e58d924916252b065bb924916c1243e5a78b330876262a423c5e913da20e677182588f170a6c1184789853630ba3acc5d125a11d262d984391fb51cae1e082068ccf13442de8666870313d42f2867885ab0f3417983ed07020b52394c3cf0ad230e2372c3b90c463ca20c6c7390e7a1bb47688733031a3baa27ec57107b6089211ac0290b7e08d21bdc29b24a9000e346800306f609ac6a0437b908e10cc970868d06f62f7c736874918050dee34688470b362ff4974800325c21a2c1bd84fd04d237a42288bd48b374ba49768bf489fb1a3434592e1108e000c9748bfd06f6123c5e5802108a24bac75a8de91c4a462413286c91b963d0c89a437b9cf237845f58e5904ca09a42478dc11c0e319c00f91890e0244d2001c68d108e35e4346868b25c2211c00186e5086610dc1bd90651b0d0dee346868b25c2211c00186e508a20dec27e827117950dee346868b25c2211c00186e5086e11441248e911d423454605848f06ae014c0eb8273218231ec716848d0d060b34170824b10721c4404b8f3b0fe20bf41bd44fd8d1a1a2c970884700061b9421b84d109fa371468283370e5513f6346868b25c2211c00186e509a216f422884fd005a0cdc89a872b0dfe1c146858bb31dc21e2c24782730cce30f4677859b13d913f6346868b25c2211c00186e504922b0c66f8ac11a422f3c1ab81d7091e122c13990c118b236e4246868309fa0b3424282e1121e153c41c855f012e45aa372c249086639b475a8e9b0dca4ba46018e8700421d24832848f1a1e4bac1ab92ef231609bc6e546e584e209cc6e58e25005a44d437f8ee10dca419474385e900ae27b480a92f28dcb44d437f8ee11a1e1d041ab80531d0e462c125848f059a4bc2001c43309522ff4740827104e609ac860906509e61d640018e6d1d6a372c7128d0f005a0d5c02991350dfe3b8480a824b1d660b3424d8c768007112473c8dc11c763404394835700a6075c372800323151d666f084491bd11cae0eb835706f21ca43958ee10eb11cae39587290f123b8496e484788664b7c83292e10d161a3436590c9252200fc0208ba503d63f9442352df937e4b7a978cc7703ae30f296fd2f125bd4bce63b84951d654bc63468da1088a361a96fc68d17953cae795902e974b4b7c60181dd17494b7e0ef81d919853a0696f8e811cb2112474352ef88a200846f48e25146a343a976ce5908a23a1a975cc7708a2319a5fed2eb17d6300c2248bfca5d74bac22b84511cc94bae736844d1d354ba69748c03087639b2974c437088a2faa96fd2df1cda10d474d52df883a10f496f4dc59b8a372a973cee30e814b9602c809ea5c7007c03d52e18d1a35a27cec5e91f394b7e73284371d0138ee71d8e791b8234046f081d706ae0cdc1bc52dd8cce166c8284f9b9f3608ca204c02d081132c619d8cb0a5b700b411a4af395e63b0296cc51313494b5e2b691bca5ab)))) (q (q (q (ReplayFast.packedGroup 6 0x1b343ba82e506ce116c58b436794362c847c28a11003a4512172c9fb04de00e458c82b105ca191458d42e593f609bc01c8b19159228f4803870d1e3e09e44bd82b1055e2c6c4d482d106ce111c1728b0e86cf19d428782e5921618e458f42d1803616bc91e403993f609bc13c869d0d360b4433a836712e22b7452580491f46074c38687130d9a28dc599802100fa01dc487844d16ca1e1c194803905ca08ec2ff85aa85cb179c1728247171616b42e7865117061dc4308848d170d00e601c89b9021a123c4f94a3784de2b747d187130d9a074c33a85b70bfe26dc19487868bff09bc56e8049055e26e400d8077021a046c4f98b65091e12542ff497193f628dc4b84a418c722b7a51bc639138e2a124e7cad5159a494c568497185a227ec1b385db138e25c456f8a3715c616bc322804703a629e430187750ef63ddc36689cf158e290253cc453088e29064858ad092e3271c2ed804901023b843ba897114a2293480d864508a6111c4858a40938f1a744e349718092020477087750e261b342ed81d30f0e0ca44b8879500fa01c480d85ad0032091c15882af137925c60e9804901021c4c3668ac708b6111c3aa490b8bea16dc485475596962cbc5bd85f50b6d0d9e1378279131625dc4b8836714aa263c2fa89830eaa110c4c44a558d3a18e44c689c78562449a1b3d0071dc21dd413c869d0d3616dc4bf90a30e92112c4c189870b56173c4c68639091a263a168c9fb04de09e41688367131625dc4b889930bbe420c2fc8ee10b6e1dd44bf8f5513110d9e34e854b0746150429c836715ba28dc573804703a617e432c85b70ba62b345728ac715b229e4364436780920d9c2eb85f9171e295484181d30e263b843668775138e116c5bf4ac788a6453a1b3c0490d3a1a6c2db85ab0b5a174c1b38ac70bbe01241cf8603147e294c5238a790eed2b1e1b38a4b16662e2c0e9802100fa1b245ba8a799e3e277a1b3c3671666251e2288b7486cf116c2298b2e85a327ec137839d072e0d9c13c89470b6e0b445d48b1314f2262c4bb90fd12fd29e65898ac714f12c4e34d8a4b14aa290451f8c0b0d0e13cc21390170e912b1e1ab81d3158e1d048418b4e958f1a6c38887130dce1b34804807d09e600843438b4094f32b7451b8ad1159a074c2d99172928f09e45d489fb04de175c4a38add12ee28dc5688447158e29e43634ac783a6111c038807d134600741578a071f0a2b9486a877514f33ddc8398ad8928f175c13c8ba913f609bc4a385f3171e264c52a8b5b088e420c0e987131dc21b343ba89c780e201f486a89c7003a2e6c1578f851459251e2eb8279175227ec137839d072e0d9c2ff894706ae25c45258a41088e426c53c49478a82151c28485d704a23b843ba826f128e175c13c8b4f158e43545ae868916b12b1e4c1845b1695251e2eb82511dc21dd41378279128e29e64b88a4b088e435452c868914a5251e4a384332199251e4a3894109ee299e5ba8447131127ee13c827d0c0e09e413e89e78b921ece34e869b0b55143e5648a3d161e1d5459142d185a226245a5843b165d0b46168897f088a2c9a168c43708a2260a13cc69d0a960e8c2a0853904c609b413c82d10a1e1ecc4fd85f90cb216dc2e78a3b091a279a51cc04f147128ee51d8b2f08962d824f3c9e7089e2bb43238b3493f70e741cb83670d3615042a385090d0e17cc4fd8bcf15e127ee22189e68f67143c168827904da098c13889fb181610cc3cf87b31696452c5878ad114822d6c27c8ff1217e286251dc44f08aa2caa4feca7d08aa29e24fdc2d104da27ec53c864b14cd27ee168826d091a299c3208a8892171234595450f8a1e09e4219890b20ca0b4413682710d3a1a6c34a85d30b5617d44fd844f13cd27ee6178aec8a1f242c168826d0b6e17d428789e795f219045bd450f874209b448585b70bea09e421980330baa143c83282d104e20e3c22a89fb2492412c16289e693f72bd43208b6a93cf3d9c123490b84f2242c16849d18cfe141a201c40314e9242e3cf84330066175420b47b3888610fc57c864715811e7e3cf843908862cba3cfcb4b089e2c9a201c44314f90b461388a8084f309c413c840305a22d3a201c27904e230f413190dd15b90b4613c8271187a3b8458c826315ba09b457e82d114961a6c20189f3059a013c4f6824b0102175c1aa89e7171d100e138826304da09e457e8c3d1dc22c6456e869d0a960e8c2a0853909362e1c2f182cf049a100c1ac8659171d100e5c38afd0b9e18f45c142d180a61d041ab9015169e092c5fa8b8684f330f47bb8ee104da098c1cb839d14762e943bb8f1f04f20d9c16885df20e2100c0299051202a278c58f8b1720e6126c58744038d3615042a38a3d13a2291c3cf8a550806290428480570d0e40542f98a5088071a742a583a30a8214e42fc86590b6e173c2e98a3f149a100c529479f948e0d64814824d14820b3c24d8a5085a3098c530427984c609b461e8a3b174a1ddc78f82790bae177c168427984c609b461e8a3b1dc21a6c13c879f20e209441aa87b3121627de2fc89e78a0a1a1a485cf771dc2405412883550d36242c34385f31f3e2d52485c4f3084e29d23d9cc3d1dc240543d989e3163e126c86e8b0e8f6730f477090151eee02044fe8b9909363e7c5ad479f84f2098c61e8f770f3e1094568479f84c6) (ReplayFast.packedGroup 6 0xb963238641091a2e42120c3410072098413282410ba617cc2ff8b4e8483143c01c826104ca09e412082d10bfa17cc2db85ad05ca191457e8b331496047c0108047245d0b96254847b252d0b461a08a7484830d0401c82410baa17cc53a42418b5e0e8c287803904c218b42e78241047e2c6c59a8aff17262f5408f87770ef63c7c36682e513b61ab403f84cd144a0b44526462d8b5e0d0401c82610be617fe3258af08be71a7434d92ac8b5f0d0401c82650d3a1a6c5a78b830bfa173c2d543a38072099413085af068200e4130869d0a960e8c2a085390be6192c2ed8af1160e2bfc2e786588be700e413082650d362bf45c186430b9e25ac5c345af8c92191457e450f868200e4130826504f21a7434d898b12f2260c2fe85ab0b9e191c4c6434184f20d0401c8265131609844bc869d0c8e48d44c6434186820d9e01c826515010d0601c82610d3a1a6c2ee8447068217547ca83670d3a406c28786410c4a2e42287c69d0c4a2bfa1a0c447009600e4130850f06822ba45858b210b5e08f411b874900421dec366807b0216046408989a91f62278a1a0c04b14460d022d7c5d30d3619cc26687491e260b921a0c34103be2cba1a0c50f167a00e41308aed088e177402584250eae1b3c03e80710c8e00744d68b35142a0d1c1a0454d8d3617ec1b286868a1f111c2ee804b0d5d10064c3845513110b962d984532075054e0308f568073054c01c8a8085a3072c7df41538c0e279a040c69d0d36473a01cc2e5007209e4300827d02a60b444bb897f1f86260c040804f12de295424d898e810309e47e189830bbe1a6c20087751dc20204128899306aa27da200c27922de2622168c15304f2180413e82d10096288c22385dd0a1e0d9e223804b21350b460a982790c0209f4172803905a22b34593804906ce3e8c77087750a9a1164595848d167218e4200454d8bbe143e80d8401938e2cd21b3cb270d362d0420085050bf241942d6868708660d5485542d184f2180413e85b308a60b4478f87770c0645c42ec8c0b138e2b8c56f848d0c8a2b52168c2e505a2114c2d983670d9a1dec8b8850e86cf0b94168845306ce153457289db140d15360248787158d0d9e2d9802108a640ec266803905ca0b442a6803d028a143c0248367158e072c0c4823f14ea1a742a583a30a8214e432c8b7e8a9b114c2d985db0c061ddc3ba8f1f1dc23e8c287cae513be2b62168c4530b66008434e869b0ba6143c2ed86030eee1dd43bd8f1f1dc21b3481d8fa3099a19cc11e8237068e18b45038adf03b20b4403e807f134601140858fb113b9143e2e984530b661a742a5869b0746150429c854d0b5619642eb86030eee1dec78f86cd2076143c26683470ce5153622985b300422b448b8877b0d9a0d9c5a5450f95ce28b402481d9158d100634e854b0746150429c8b410cb22c9a0a9c2e504f2180413e84010a1e17fc01c854d028a17cc0a987550b5e16c44e38b928eab006c22391710f321dec0e581df0d9a1c2c83e806113dd17fe2a684e522a5054e13c860104fa17fc2db85af0b62270c5c982af02a517fe17282790c0209f4200850f0a9a17cc2238fc48be7111c2db8ad903be17fc00d89a3055e26dc7c28ae50ed61dd43bd8f770d9a40f403f8ae7021617cc5719041222a27722ffcad903be1dc43cc82b10b623e14572454d8a9a281c00e89c70ee115363c38447009616dc2a68745088e00745108a1d205228b42f9863f145115363c384470b6e01043aa801d0bfe288409a82af20523ec451689cd0be61534514478783be0764510477195b22b7c0ef85af0f311abe35790d48eab111c3af45ff803600744cc45c98c722e4a287c40104f2180413e82e512ee09e42db8989088640a44c985f30a1d10062db82790c0209f420089830bea143e52a898e880309e4300827d05ca16dc20089c70a1e2b445a880490b5e18e45aa85f30b922d6a287c5b70baa1a742a583a30a8214e432c85f50a1e17ae5cc86391b51143e2db85f50802143c5c88ae30b5e01242e4c79508b61d52287c5d5080218e431f89cf16ce3e8c8a38713137a1b3400d8b7706cf116c27742e584f20b9458585b706ce2c3c2f785f504fa143c58c436785ca2c2c2db83670c0e2c621b3c2e5161616dc13c897b15920124300844704fa175c4e38b1b2136406a172cac905ca2c3c1b38b1904f225ec0248a2286cf09e44bd82e5161e10ec564826f15d20d9c2f585c886cf2ba456483670b9343dc58f43678d3a18dc165838c85cb1a7434d82e5163217248e742e5959200e413c897b00920b94591860104fa0d9c2fa850f963e18e44e38b1a86cf16cc2f3827912f6012434e869b0b56173c2e98b1b1642458c32887770eea1dc47708611049e2c7c165863685cb1a742a5869b0746150429c90650a0a17e432c84330d0e16b4305835521562c6201cc27913f609bc01c897b15922c6451e80490bbe0b9459183670a1e2c2c86d877b0d9a2b1c0ea8b168a1f09e44bd826f16320d9c024869d0a960e8c2a085390baa1964587909b0a8214e434e854b0746175432c8b0f04f225ec1378b1906ce177c2ff8b210a1e0ac480d8b1a8bff1dac58b450f8a8214e434e854b0746175432c8b0f1f0a284400e924b162d0d9e229844716162c3c2fc85b685cb09e401c897b1592012451e89fb04de2c6480387131dc2)) (q (ReplayFast.packedGroup 6 0xb4458f85d90c7216dc58d85cb1641090609b8a2d0d3a090457482b30c8217dc58f42b395d20e841cb86fd08cd09065168601007209fc51681370be616b44dd85fd00d62a5412082b3005a17241198f430eee3d542ec85db0cde10022edcb05172e192c2468b6e8b9328b403581370be6090415989bb0bfa2a541948a8b08031d2c2e5869d0a82151c34486690a16100420180311f7d100e5128647141910062a385410a16078c50042b3967a2bb432385da84834614538406b826e28b40358a3b0f3e1234120845b089e25fc1338b3915d909063cf8a3b091a2cbc229898904ce2ce457c406b952a28b409b806b048217cc2e68b770566099c3238af8856710042468402848318045a58a67048218e43238b7b05a22be2035c45b088611540358983168e49245a885ff05a2191c578406b88aa116c30085f30b9a17242f5806b0802099c3238af480d701ac4dd85fd00720e741c783a1072e1234159898e8bd72e442468b668b9317cc2e6806b137617f422d8039073a0e3c30083a1072e18e44c68b67056700d413386fd0566172487945db8ba2172c59a45c9a086027a201c63916f504de5168601007204dc13d439f86e2463a09bca2d0c0200e409b827685670fd425b86aa826f28b454a85410a720acc1cf813714fa1a242018ae7140e176c84c8acd006a2dd2201ca6d0a7215041cf813714ba29f450085df0b6a3d740ee833521321c147a18f3b0eee0de48b8835908aa110c3448b5b16e22d04924848d0bd50e7e52e869d073e2c5c56c8a4721061c347a18f5d14423b9459782590526189c3118b76873f29845368a2f06ae014c5138a71006a3b945ba42b3945a2a5401c854b0a8214e42a38b8708062a845568a9905662e6c09b8a3306ae014c513839f154a11542218d21155212349248ab70c722aca159c03915422a6455685c91466075c1ab82b28b9300e455d8aad073a0e3c1a586010a96150429c8547026e13ac50284d5125a110c34a90651551100e5168601152a150429c8403026e2e6c34a90650b9104de01881e3026d17265168a95080600e41ce838f069624c42a085390f3e00d409b81e316e9100e516840314da17245c38a6124fa28ba2e4c9fd0952123453e844f0b922c7c5858639158517262e48ae3159a492452045c98b92294451f92490c7229322e4c5df03ae0d5c82887111e760de45d48337249217245cb4b6796ee11545b34403945a100c53a8a6d14fa29843bf8a2e97ab2c5c19b8b7c974b2e945364bcf96b20cdc5874a818c462382040c5c7010128b65168a8097532c2c19b8b3c945b1a6c34e8a2c974b0cdc5454b9b80722e6c5508abb067228125cdcf81066e0cec5084961912624c4785896091933c2c4644a2d8c0e4182316c039157e0cd4516413780b6027c09b83110c592e3e9739134971701249714b398c82191c5bd8b91089e492459c4a5d807229725c3c0390b6a16c455d44018802116422d8b6096eb14e42a390c496d70a4c2d04b5da02e1daa5aac1331f1d2d3e018805b03c6027a5a1c3cf075a155c10086ed25122d0a273c4bf09cd2cee17e84b118712c9e16282c1014a3cca58cc39907160d22589c0c720d918a60608182800b18a40024b07801e3fd227dc4fb1af92c0e17b82d695ff0bf43274afd8962160a1f5c3a906ee0faa07ac57501e92b96037827e95bb036c56e4adf9a7e36b41698c5295bb34f46a84ad5876e4112090c52102412b462bd878695930f048ed4a5f8742297a4bbc559097a056c8ef43f7877a0fda123c24704fd03d607a897695830f3c9664a79879a0fb252fc0390581295604c813e83fb054405781fc94970edc14e8200947b0f0478749dd8aa6277251bc3c107e915f62ab857c9453155c1d6872887ff0ffc1f5457d8afa3c7489b4a1d8ce2297a3aed1a70eba136250dc7551921285e1de91d083cb025c0f24a1588762f0a4fdc3b51dfe27824fbcef113c127ce2ba927693df02640f749e79e0207fa4f1c4b10b01134e6d08d7909a6326a4efc7691da227824eec5130afd273e0c78ebe939b0ef433949c78ec233423cac7951c1526f61ed915c937315c44d6c5610b1d26a614d8258934714cc1f74999887235ba4c9c299186920de18380f9106d262e1ac8f2a930f35bc6be843b17811bd62b483d30de925e68668d6692ef0f8476c49718ac23daa4b7cee3226925ae1798c4c928f0ef4487c31b1361242e306809d08ed1e6659d925886f716ec1bd47959c4613ec67546678b7e00b47cd866680ef043403b478b808a045422c807a808f011c00f81d300f91e1e1dc86230aaa1a923b8c3c113651d863b08ccd09f236123b0c4f709ea33623aac7551916134464b475589aa134c6ba474389d2471c27546b18b761e2a357c61523b21892203c02d080d1ab68398a3c8cb30eec78192588c5b1634355434d8ce20d322ffc63916a916de8098f131ea916be02890788a1f075c3b043a386aa13cc35843678eea3ddc2ee8a168683012c00e81d900f90b4634e82d90bed09e63a18f77142d09065a58b75087e2b0201cc2790072099412082d10bfa16dc1a08367128e262a1b3c453089e26221a0c97f1666116c597424184820b42172c04703a62b1a120c0390be6173c120826104ca0b9457e8aff15ea18e42468b0285cb00e42f985cf048209941a082e506cd0d065b2864716cd) (ReplayFast.packedGroup 6 0x35dc7a189bf13aa368a128c25119321d2c6cf42518bd2015c159870d0e9e09441d18f9c92f336144bc8cd885c3123c1704acd823e2b0e5c58f9324592afe64c82b30eed2aee2289068838b003c00581c4956f0ee417c8db70d4914ae1e792cd0a564862559c0db031e2dca556c3af0dee3b2c76887370ece48a41f686490b012aa61de902a95130bbc544458b8abe162a552c55f1409139e2af84e68b5f10fc2d743318b824b6a11ac33b04690a861d88330852b0a8414a4aa1860e3cb230ec1f90c392a765518f4884bb0f7412e4a9b8ae6442a54cc3c525352a2e2e191a895130ee458e42458b860912542c4bf0fa929f61e78b0287ff0ffc2bf4a75870e2602538c4431b49299e2468d86817f009405f823094c312e47d64a2995ba354462882cf187d0f9e1e783e714c90cf61b88317067904461d683cf0ad228a41f6811115d5297e1d68af294bb0ea459d46278852189a529c513055507860ab81e094a314644d2479f8aba0eb41f6879f0fa129361e69218948f0f3c90c479f8cc21ce43cf834e948303dc51fc4b71ff528ee07b8ef88d470dc41d78a9b0d45270e4e18c271343268460c829b183528ce2aa8b78945f0eb48689046945b300c68781cd1985162e2b6858a8b6f14842db4a2b8772188c2558f28944f15549624a258ad22c32510c4b90c55261e2598fc885a30b444c34a1d8ac24b3a50cc6ed1da246e47794a119e964132506cca11946134464f4613812e07b2141c6130505281e2af858a89e306bc2784a058ade12cc2c54a0188c6141a4fec3351eba0774897452b8e6e14ac85c49d9821a2f2a4e5c09d1e9d27265d381d71781270e4d08d270532353a4d0c2a1053a34624cbc06100d242824c8c6230fd1263e008800b01a107860f090049313495c10b4983943a3d145b1497f879e0bc45778b0c92f70f84829497581ee42f239ac3e10e691e76175879c92db146c2bf44fd878215845e884fd07dd24c676c8fd3136524be2b385b689fb13f42fa89ca91bf0ebc8e583ec8d7f1afc4f047d588524aca07fc285018a03fc8f7479f82a21bb4802478d81f2481a3aececb1d7d1cd62b890530dab3b6c11246ad9ef230ea2adc55b02c21d72316c01f009249841284629a26a194437f878d0cf102260498089002d189e8408fee8bff1a0c0d7850c8bfb00842268049245d17d605280371db517ce76c8387041917ae02289c88bb718542fa85aa8b93011400d8076822b364c6298115179116de2a9857e8a9b40144cb880a8a8315b4857446788824602213c5df009216d400f842704a2119c03e8373220245c2233c5b51fe5109e2ef85b52129101e02491751715100e01a8463082d100608a8f86873b3e348b342d185a22ef421b8bba85a311442228d6a848312f409bc55923bd01ae01a84148087090409b80430be6174401c839d071e0d2c035892b0be617445d28a5c80871004120806b026e28b430080390d3a152c34d85410a72151c1688aa90bba100c203832908ce17ec2d5900d0b5a2e6c7ed803f0eea3ddc839896d084e28cc4ba804300a241ec1b2814503c6276407d8f3688cf151c2a580390a8214e4554840315421a6c34a85d11dca19cc50284cd03ba438c2934407826e100416885470a9600e42a085391552100c516824100d618041c7839d080e19d4283892f258e1a52203c13708020b442a3854b0072150429c8aa9080628b4035869d0d362afc2fd85ab0b5a4062201c03909e613d427b8abf0a9a28ca168c24100d600e41c7839d05a23b941a48931145a16d409b806b0d361a7412082d10ba216ac77285fb0802100c94f8b0f066a2862201c62d16450b4651681370482180434e869b05a217342d585fb0d290b4651685b5026e1004035860105a22c6c5a88b930bba3f6c19b87770eea3d0c7bb8695046641cc0008a4d084e13cc2a642d180720e741c7834b145a16d409b8401048201ac1688bcf173617747ed803f0eee1dd43bd8f431eee1b347e0907314da0cdc36989c314a62644033814503c6005c314809e85a300e41ce838f069628b42da813700d6188c11788df1e86297c3bb82d11fb617fa200c24100d604dc51680390a96150429c8547155a2c5c2da840116963f6c3bb8f431eba28847728b7d17aa44d4117801f004a26244d08267213e2be414d8b76880300e4556824100d604dc1c7839d0be617441a58bd5126109060358137145a00e41208aad162e2cbc20084030d921ddc2039065148e011c4c4826715f219045bd848d0c962d82203c039155a16d436a8b7e880700e42038aac880300e455685b508ce2d2a120c06b026e28b454a824114ba29c42008b0f0bba16d43ea8fdb213225ec3bb877514220acc7bb86ac880316d48c284010b6e1f545ac8407080516de2da898308cf3f6c3bb84079e3e27aa200c40114e9100e3bb86d50d122d6a200c74b230a16d434d85dd14623f6c19487770eea3c7c7bb840720e613342008a2b0ce6099c2e58402880328bc159c14503c600c439a424180d604dc516803904822a941598a9d0c82192c55b848d1a410b9608b80e6856700e42f9826712ea008401c82d1156e176431c85b71566172c55d4241826e17cc0358a2d0482099c15982d114e216b420082590e0e3d0c36687771eaa1b542ec898f17320b948328a5088030a4c2d08a890c722a12159cb0b005a))) (q (q (ReplayFast.packedGroup 6 0x34fc2ec83551b5a0b64791429980ee368c6cf82511792012c6c2845b003a355464c82611a7e177c4ff86cd0ef6406c6d482b124a6364c31f8fc71b59012e64c8d9f04a22f2403b8da308b6012c6b3907f068109466cf82511a560a6400e8d5500ee368c64c82671a7e441c6b3429980ee368c22184551b0a364c924848d1b5218e46d64251803a09b46aa40bd9f3e34fa00ec01d18a601dc6d180798c96364c3208250803b01dc6d18079003a2f2423685fc803b01e4219801d1a5601dc6d18c99005217ac05e86c91b523d0c2e689d505263c4419240bd80ee191c6d14079803a34ac03b8da300f22f2402286471b52427c61591790c9619042238d931b5a12346c24079806a191c159401d80ee368c64c85d500f2008c00e8c2b1792098c69f90710e261cc405e8d850b5e364c236904a80f301e45e4826300f22f2403b8da31a7e41c43898731017a36142d78d9308da3d1205ec5d5080501e603b8da3193212647a280791b0a117c2fe40799e8a10cc8c486c71eee011483c407799320b6c62980771aaa01e405e8d84822f010469540bd8d962f2400e913b008200ec6958c2b0532359c14d89f90e02462203cc0771aaa326403c8d93227e11ac61581171a7e3d1405e8d2a822f11ac02b8f451a5501e603b8d5500f209ac69f805704e234aa03ccc9900ee355416d8c5300a2045c03c82db00ee12a409f8bc91aaa32642038d9e80f310cc2378bc91b3e007481c81db1a7e01e436486c71e863ddc212859704ca359c8908d2a849f1104200407780ee09cc5e440779b3e0b6c6298c9900de011400e81db04de09a46b381ef1a560cd403b8d93022a115c03c837b0d9236147a1846104661ed42dd8ac3027501de69f8c53008a44fc61580770d921b1c7a18ee1045a08cc7e082930b2e36a41278fc715bd0dee02280790d8e3ddc7cf82691a7d0b6e64c82db00c20164032806319b22f246c28d3f003a492c6cf42db9b3e0b6c695804106f636121d1c26f1aa90106020913a86f70b6c69582711792099469f8c9903b6007402484450e890b6e64c83a31a7e09a46aa82db1b2644fc2478c2b1b0a02f614c802904d62f2408c804b1ace0a6c05e42db9b3e32641d18d3f06f609a46aa82db0d62101e037811f08ae076c0f787b485b732641bd82691aaa00a4219846f08c22f246c2811f03b6119c7fc86c91b5a3d0c16d85851ace1ebc17789f886f709a46aa80290b8e042c6cf8407086611bc2308bc91b0a076c0258ff906f636b48358da8880f09a46cf8d55080e1ac61358bc8880f042c254802900de115c0ed814100fe427c3648da91e861ac21d1c0571aaa09cc5e483a31b0a11847b1848f1b26359c4d084068747015c6aa8273179200a424c83a30ebd12660ed8d9e892f050c371440780ae35541398bc9003e012414d807d0d923d0c89a8db10d8e3ddc2e38a8f152213cc7ce8d8508c2126424b84e108250a6e0ef8d9e8253015c6aa829b1856029409489f10c8a36a214dc0db00ae2a3414d8bc908b2046c31f84068537177c2da80571aaa016409687911b0a10fc14d8d9f013a359c3bf910519b232640a2870a853700d404f8d671b3e177c3bf910505351e4601a849b08c636b431d82b3a12e36a214dcc9903c6336202bc0571b0a0acc5e4829b1aee1b2c5668da28bfb192c6c945db9b461234192c6411b590a6e14d83251b250a6e14d8c5300ae3614321849b1b590c9614d8c5300ae123c6c2429b80ae3614027829b022e364c2468dad202a1c347a182fb04b10a6e1598bc90bfa30ac017804f059a015c6c2805f0f22364c3258da315c60a6c12c86ff0dae0b9405086491b5236d42e1868f0bb60c9400b429b85260a6c56c4ae39b26190c6d6479185662f242fe8c2b005e013c02b8d85091a04cc6d685e3202a1c347a182590526034c0508f6e8bfb170414c810f014602fa159c2b31aee170400f80571b0a1e44629848f1b26047c2fe4ad9a0ba36a23c8c1130f212b3602b8d8512f3190432589791b590ace02480571b0a0acc6d18acd202a41c46d6849b18a52b3600f870d1dc23d0c56c91550d6210cc6158ac3a13e36a2159c01f0092015c6c2846105662b0c62982cd0bd61b243638f431dc21ac41278da90b2e427c8928c2a9587015c6c2848f0936364c5668dac9343115c6cf42b39b3e115c1598d928f230b3402b8d8513421ac412c8da905261e445618da28f23012422987911dc22b62561d05d1b5a2b0c56ec4511b3d268602486ff0e0e3b8436690150bd636b42268979891a364a159c0571b0a123c629913f18560acc3a5c48d1b590ace2f1911e80af015c1598bc9074711146cf42b380ae0acc6bb84371b3d0ace4df874a84a312546d640578e9617a402b82e904562b745e483a31b260acc23882511aee492489f8da9058630ac4d08fc10fce1bfc77082f5049d094656e8bc9083a25e41288d6695bb007c5718d9315ba30ac08c903895c7007c08f903895bb007c3a5913f1aee170486e86ff0d6208c45b58da88e97368c3a58da30886367a56cc01f0b6a1b1c37f807b05f608c23a5c5b51f890e8e1d1864b1b450e8e8018c53074630ac01790dd024e1bfc8a08d7708de427c6d485bb0d620a6c6b38029045e326419b8ee51b610e8e3258da31b6a1a3c86e8db10dfe44f2159c5e9026604bc6158c53053200944f688470e1a) (ReplayFast.packedGroup 6 0x100e021854e8803105c27343e7878e1bc406283ef019a1cd21d1c4150826002c954439d82ca1c9a1bdc3ad06ee422c50543678ac20f1c37885f507dd0d5e18d8b94868314d495943258ac21632173c09903d50b962ba91bc85b70ef47cc42d9863643e433e9130859b1a942ac89628083011c2b181f508520102159c0470ae6158c0fa84bf0a0e3fbc020c42f00863eec23f848100810ac629089e1026e1e9429787330b6d0abe6ac8d610872356a14dcd5f06b633420cec0651ec5047e9528fd880a70594589400786ae075c02982cd023e1c3438787111e861b643738f3b04b20674878800705ee039a0c2c03724420612122c607046e3b0c1228819051219ac2d542998ad2234a130c0170306062406290b084a30f1c106424b87220b9a10fcc890413082410f882d02c2212a10fc15702b62242104c87d1086056449641d98c2a4582094c133005e01647d589a716a9047e166804f0495045e19d8b850465045602990308227081c1048387017b14cc11240ab83a2077467240a389aa00a424b407f8e02150a03ec3a907cd01ee1d7864c80f315a44bf407789621b92038c5550af6278202bc55511bd0106334804080ab31544ec8c2c80931374208921e808f12fc2b9842d13a101062b18f311dad0086020804700423642023c271177e099469b80491aba362455d80411ad900866b68d8904e209945df8d371aba114401084ef0d8e3b847d1868b0035007602680a30d69006e023801b1aee00746d1844f1b3d012e4d18224808f011c5e4801d1b46006c6bb805500964a546c2405580aa364c00d8d77008e2f24010801d1b461b2478f8f70809701546c9801b1aee011c5e48021003a368c3c58c530936012a02acd67003635dc0238bc9003a368c02a877b06ce3614366848f18a6011414d8ac680ab006c6bb801d1b4616cc7ed86031b0a00746d185d90e95011e00e8da300ae36142ee80471a7e006c6bb82631a56359c02a8749220a2afa02accd900aa00746d1801b144635da02bc0571aaa00746d185fd00ae355400e85da80af01dc023c0471a5609b46aa80571b0a01c48018c5280e300746d180471a5609b403c8d5480af011c695826d1aaa00744bc8da2808f00746d181170eee006c87d8d76803b011c5e4801d00ae34fa023cd67003a34fc00d8d770042011c03887130d9a1002038c07f1a56007469f801b1aee008403e8c5300e2336451a83a280e3007469f8049003635dc010807d00de01c46c280ab091a045403d86c70dae364c629807f1a5601a46cf80bd19320e742cb85b90ec636a46aa82b120b902f600e8d3f007a051400b826f0142355416682e480fb01c46c2807f1a56007469f849b1b5a48b41d1407180fe34ac00e8d3f0092006c6bb80210e8227948178cd905960d5405e87570d9e01c403e807b1932072c085803d028a044c58a90e6822701fc6958c5302260e8a05ec01d017901fe023807f0d92045e78f801b13d635da055cd3f1b5a2b7c896407f803a34fc00d8d77008e0084200404780362b746bb401d803635dc1358bc915ba006c6bb826b179200846b382651a5600743648f43226a36c43478db4803b007464c801b1aee09ac5e480211ace09a46aa82651a5617ac0238c5319b217d42028c2a803b006c6bb826b179200846b382691aaa099469581d90eca1c1c366918918a601c46c2848f1b26007422687aa80e310ec1a0401d9b262f2408f82691aa9006e00d8bc9003a368c038826b1a7d01c600e8da300362f2402bc27304e2355402b8d2a803b0074695801b17920a642368d9300e2361403f87751eee16bc62981291a7e099c16d407f803a34ac2da8299086601c47ed8d84803b00741598299086601c46c285dd1b3e01fc66c8b5d20e501fe00d8bc900fe098c69f407f80362f2414c801d028a078c03f8db10b62016c21980710e16361203fc4e50e1101c600d8bc90d96118c128401b80fe368c1308d2b003601046c2401b803a01fc6d182611a56359c547803f022e33641328d3f028a367c0ef8a91088a0abc62980610bea3b6c61580ab003601c47c186c709e63b8481783550392087c26e9152855f0984695807f1b46099469f8d9f088a359c0ef83a3133e044c8bd8712822f01fc6d18d9f04c234ac6b381171b0a49341328d3e822f01fc6d1811704c3007403f8da31b3e00fc89d8d850e0636c46b385bf003e1b4c19b915e80ff01fc69f82d91b0a367c1308d2b0cae077c6b3426180fe098469f407f853210cc00e8d6706f6109c6aa8d2b064a100c61582af136e3e146d885b124fa33642fa807f026a454c0c080d480ff10cc0378115053601fa192c5df053210cc192801c8807006c219840189de367a1bdc37b05d21804037827c86f70984174860115c909861308d5505b236142ee82990866359c1bd8c2b003604647c3437b9b0a177414c843306f633646cf850f099a454a1bdc01d0bea314c0898d9f1b0a177414c8433003a077c03f83258d9a1c0c3bd90d51b61098616c8d851b3e359c0ef865704c234aa16cc29908be364c02582d91acd0b6e3258d5485b30a6422f8d931b3e00740ef864b1aaa098416c8d2b1e46007c1aa918b05671c0c6d842998c02094600e8ee50d2901de1338d3e809718fc6d6401d9ace012c6c280771b46367c1288bc908b600746aa8c99053234ac213910513fa)) (q (ReplayFast.packedGroup 6 0xac1ab829309e615e43558565086610a46c380510e9e0154519467780ca22622d6c2f114f1044617e81108b331664412452791a622ec1588832884700d484b44218852361c21983551fde1f541b287931a8100ae01584bf099a019427990df0aca10cc2148fef0faa1a0c2d68da11b0e01443a98f3d0a4e072c7fb85e50c5e326a028c4231f3e10840288d410bc2315487a8dae8bcb1d4c79e852703ba35a22d6c4bf1fde1a0c3ea84290866011c26684f313e606cc0dc8da11e4a361c12f8d411f3e1d4c79e85271ad207740ef8c9b231a2f2a2b2c5790ac916663e68f0b100d159696a90b6881f103c2b28439142915966bf84531779103e6b58d71088e2eea1c0c4471d5108d60fc9112812700d4811402b846a00ac03283810faa131c0f681e90126062a1c0c2350ae6437c01580650af22a4c54a83810a022bec0d184290ae6481423f84810bb618140448251081e11da1c0c02b046a02741cf860d03de1c0c34a42358af212ec96a90df1b2900ae0328579030e00ac3a840559e3e3d0c4ed82351af2454c696402b80ca15e401587ab0852061c2b984f30d0648143da801b06aa10cc86f8da11b0e1794210874f0ea63c7c38b8599070100ae03285790d56061c64d8da10056336c0e8884c805701942bc85650f5610a43558d8715262a546d08573240a10cc2798055005606fc26385070a9e11fc2ed86050b5a40646d2402b80ca15e42b287ab08521aac6c38a93152a061c64d84330ae613cc79286771b6a41ec2808d410a9e3e7c23f84810e9e176c90b8f1f0b5a103c0158d788cef1794210874f0ea63c7c38b85990ced01564c7806100b601522ccc5990ca200ac6d992391af11d463a887b58d56326a3d5c065030e15e43558da11936082428f8525109d1d463a887cb0f72055c401479189764b5474d478b85a634e23bfc57909764b546c44777878e0fba3bac56924e51d2e9028609064e1d2a0dec27b22a611da0dac1bd036a005a032c06510411db63dd852110491d7e3af8a0e8ec714d488d475fa38e2c423abc4bf25651d2e59686048e932cb4312433f80720cfa2d8c6370d5e16c232fc0c50cbd1cd658a84c720ce4aca304cf5f006211da302c6050c1216aa35bc42d0cfe1432158c15b0561197e0669216895b12b44a445b38a6e02b22d8c289058d109e1e38ce087d706bc88e439f8852242a172c3a9073d010625f8041256509460d6873480f30314213406580ca01e41288181109a15a415986750d0624dc1af894284a3019403c895305ca15a40fa884d04a21d9c7658a25189e2484594894285cb0f3c2b4884d04a21dbc39f83eb126d09462db896282ff0f1c29a84c704a20fbc066818881ff017c32f407980ca254c2aa8701078e082c03c84ad126e258c4ae866508521a8c2ff894280f30ebc03c86e3078e082c2b485810ece1da43b78ecb1da21cfc75f9225031e1c6c0f682e5121203fc0bf42e593c20dc4491894501fe0b92277c94d13c22492032c8d10af213cc2ba806509621aac6ca84bb086610a49028d870c1a369480c85b30b6235e42778db288c30a1417f82be82d715d40b5846120161adc1c98fd31f491d160d68ed28e8310bc28647358346005a38dc1a302ca07a2380cfd10e011c2e7d283a48e13005c04491f88e0305cc18e91ed018a005c0d681e88d8b0afc16185c323291af6258807080cb0f1c2b1825100ca0fba35bc6b1242d11860b5846088cf06a42338b6c8b3b1af42ce45fb8ad21b1451242a38e360ea41e6828105461ada213c0cd002d03ee2fd868680970f8414283c70dc6012c21380fb164a409476c404b833e0594025411182222d0a378c17503d11b9e2b086e3078e269c1f7801107391b8e1e392428db33f7c3b646d387b62d7c0b886d1812207ba367c30b146d1b2e06285350e4e2c940a743df9e0e1da44f142d98dda3b220d3c3c303ee0c6c0d383df24222cb493d82d88d931a3c1a746c78a662ac235ac62311f11a6e0b880cd0e55176639c8efa8a5b1a6c7b4450f879e23521f3c56107cd0e0e0ea8cda85530c2c56442a1a2b21cb481040b79da248a47bd852d054101ee17b85552432143c03d87870c460e0c1bb87a30f4a1c743608733055245b43278afd016e16d411985d90a4a3d1a358c48120390dfe3b4876f23720dfa352c375154d19ee2b480768cd70f3c1d78b3a821f2d0c088810f023a49d232bcf070ed119361f0897b044a067c07d40bd9fa23bbc8f681730a6a031459280bd0722053c393435f86be313a325d26f0f49185617983cd1871180e02680e300471bb401145fd879e17ae2aa921884030bac62640238776157480282010286008c36845df8aba1bac3cd8a4b24b11776180911686c72c4c1b145b98b7216aa2edc67f0cf616aa2eac66123a116e62628abc88cf059480542e5812247040bfc087002d0196101817f08ce17d44d9806505c908a62ba9217045116be9058a448b2f10bc959452f86e227ea287c623156d13be2e8841b184619ca272ca75041512662aa8b3a892f02940f38b49005e005a236c173063a47b458981ad0106079a233c575097e158c0fa82231db217cc90b839720dd11867e88b1482d7131c0d9816b219506ae0d081ab162503a607780e9002d117e1ed8b5e884f0f8407d8220884b3cc482c441187820f6c49844078d060aca202d2172185) (ReplayFast.packedGroup 6 0x3e447de80df1dfa05b4219809d0852439c54283f322a6033424a850d0d1220943aa85f6819b10a42b980cc82db00ac18580950c4e01641df80df04e215cc2bc84bb019a4b542bc84bb0936151a010c02b061609d413e91c90041033618583bf1f4209847ee40218476189c04a8109000a15e425d92d5082e206c01082d0812b15e41ec80cd1e463b9c7a0805d02da025490f857309423f3c8b590910a9628420b6cee71e4615e492240cd87b211fc04e84330c4e00ac18583bf08520fd41c983c9051212a40668005256a10a42b9802b077e155421085810ece3b2c0b68a850ed905b60c78fa90306085c0b687ac851310a4144447f80560c2c002857909764b546248d490fee34da1ecc02b06160f6423f83570a9111fe015830b23920f620b5c4290ae62d14158908102d50f662b9802b06160efc2bc84bb25aa0fd453b863707b24284840847f094118de25d827504fa008414446279e1200aa15fcfa5057d037e7908fbd057d037606f80dd0d75186e19b8cb08bef352c69c8d7d21ee366a2f8c1d31a0d064642688d10322250a2e9d1532561151e6a48d8b0c82363a293c23716323bf2284c4bf0a22142404f4511806a00c4274450980b6017c8de447f8c3617da213d07b0a1108861108962864f15cc15884a121021444342816a856310a485042898ae6128424f905708fe2ff2130ca8b20d5088649b82b11099071e34484ea83073fdc4c78182837f15cc11281b31629060e91081be829314d429989d081171a5c213869880cb00d495c400580561ae400240419dd6226200ac1c717422ee40ee8bc0800b098401580050616183404e8626800b00ac185826100820efc00a91db0056060c04a808b077e0c2c2f8830b0c1a174c13b8005047608dc01c80db077e15cc2148a430faa1adc8de85db0a6a131c0a485270aaa0a2439a8b27079227a47f08065106212a43ba4183877e0c2c2f8860d04fa018c8ed85d2802b098401580410c6e02541df830b23b6183400a90f31f5e05fe2cf8746802b00ac02082610aaa10a42b992050c6e025404583bf0616476c01c8237000a08840bf83f509520e4c21091dd002a060c0df8fe10a8d08861df83db044206cc193870a8c6f1834185862784fa152613f8573085211dc8a984bf237a41ec7f740c58a9203122f8c3f523b60f6c87344d79436367426b8d6e858b35f44cc8d968583077c5df426180561ae4015830b00820efc130860b058209c416292410b9f465c16142c584c20b04138860b005615e425d804106160efc16280911f5e1abc31285b18c2e2912162c4bb0b610b062bc802b09760c2c02082c1136a0b148498aaa8b5f2b2c77e42c58af200ac25d85f0858315e401584bb061601041df82c107ea2aac1ed909285830c2c2d8426180564b542bc84bb0082155418583bf0b9e26d416080db212648fc4e985af1f223bf415f82c504c2098c357862509e216a41938b2d07921dd46a48d371b1e0b3c45845af86162aaa160c02b061615e496a84bb077e17c41fa8d490efe362c8ed8c490726189c2d782c08c4f3d141318d6d147234da2f8c30b1881174e7918fb90a19173e25d830b1e1216c48498f79155516c66208aaf131e3e3a2d7d0f30acb2a2c3a34547906617ec41f4545890e153a217ccad1be6073c675417f885215cc0bf44278ba6176a210c2610aca0b120bfc62708421284840867f02d7186c31b404182fe00ac02083fc819b352c69c8d7d2006312a020c579005601040bf842f077e0fd41c8839323b617747e8816b0e0208dc50180cd0d12109a217c3bf2359109e7de80610e81108629a84290faa3fbc850868321cd0fce91f81090311098616285cf057d0106020820d82fe0ff4015417f861600aa020c02b0d720102062c5470cba0e92020c02b018a0efc0b685631e3201e402082b300ce016c346830b04f9031601583bf242a15cc210802b123a07d41df817f0d361c6c13084290e12481406282870d620c9c106872b0a6a14e43ea8fef074a078c34687fb07e609f2130c77f0a3e246a0bfc4210962098448e85550a8a05fc2b485810ece3b2c2b9802b077e15e418583f507260f242138775042e036c0c78509085e10a425d809f188103362b980cd05823c8c545856583b218922a2c8af056220ba293c4c50cba2cb42d54421896209842aa85fb0a4e10848a9802b0af20c2c1cf84bb05ea3522210c02b0e361a6c1df830b0d9e0e4c15f80c500f2094476943579e461a342f8924f0a19033613b82750d1a183430384bb1ef2033404f842f209d03360668ff70b6216ba130c02b07b615d4112865f0e560efc7e989b5036609842088ed9242607d42bc830b00620efc55584bb091e1d2a087c45b089e2f8a015c02b12a501561e583cd0fe100ae01590df0aca0e7c34087030b0900ae01590df00aa12fc33884f30aca10cc21484211b0e0144398877b021d015602a90df0eda3682087c60d1b6636843b58da480cb10a42a2405580ca01542aa810f11310156792806500560d5c02a85790d5622641d68555259619c425f82fd15e60fb42b281510e721f5427686ed036606e420692991f4a005c58a912280ab01543cf86768f570f2c45f479f8aae043e08788d080ab3c9402a4753846e1e7a02ac02b06ae4b2c33b83ad05fa01541f6475192c6056442640558cee1ce43768ec11da2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c0d3886f120648ac2b389b112021da44ee41a793020e1c1c88899040226c439c40cf879a01042f540cd862609846ab40bd805e033a02ac2dd00aa02f42fb8801120a0bf425883cd188d02f616e8055120a0f342aa921911c9015630185f70786069c05e861500aa1a843e0875305d203343b482370cba2d8c3fc46a1817a0bcc3a987c88c2b0ebc2aa85f70ace12c459d85810c2a0f2c3b488730dda3b447608acf146519662ab83ad1675180e1f2848384c20c4c241431f8ce248ac8da86990d260c7c8c342dd80821edc1f2804105ba20fc1e684b10042311c4b245eb8bd620d22e2c3b107aa0a5213ec27d04ea182c91b436b9f0a1a5214bc55d008e196414b85c4865b06841b5432b879e313439b87391d9608643018216854b0f3c2ae9218852b0a043118294816f188c14080b6852b0a9419582950e790a968f3832d0d420a923a5c74b021f1dec087866e8ef7112422a845717cd1db66cc8bc503b632523b5cc9118fa07545d0475197f24a142218bec8e974b245fb44c380d20702111c30d0b41053e0d0861281d3483c18e80e881df2c9429a8533044a088c1c880ef01d22b140a742e3811a2c92075c0eb05c50c86190816909851d1e4db827e8e8312a409d473d85de45a2398c6070b55057e0a1815f003908a6240822885b30eac16c46bb8d9e023435d470b860e26ba380c30d02720a1c07980168df312d452a46cf930225d41c9819f034a2c948eb91d48d7725d407b819f034a475c09c423b8c1608ec13f46b1a3fe05d40d5c1ab03d11abe4c180991dd11a960b38177002d1a760c78f52850f0a1c8ea468589661a1234dc56123e51a1621483199f6a3faa004c319001119fe4ba80f7132e429c85a90a085b3478492882d889470674251467d8ae24692191c3dd04aa19f419144eb8abe13aa2adc6650ab50a2e1c5828b156919be72e8e9308a22fe22a6c82b1092058442042dd85ba20ec17e87ae85bb0bcc16e43518286153208bc5bf022d07860f0887f02b622520f0c15702b224ca0c8c78711d9010601089650082254c28d8567075e4aec3b387690ede3b2c768873f132a1e1c5c4896b11a223f44a1921d1241010601089650cfe250c28d85550cde06443b48ed10f0e23f407a85550cde1da4768878711fa1bb40ca851b11320104802880b24b207843308151015e18841a889368cff00844b285550cde1da43768ed10f0e23f4154889900824014505866102a2285c49b4677832a064c45e43738cca1be20f0c37303c119be2b3896c84c309843ef464b85f2228a2f2c2f30ef1177e0ca81930fa516de4758201122514961d583a911c903d61ed86ce80f70c44564402180422132023c7370bbe0b5a010c0470042001403d4021808e008407a8525075e15f446889430ad21a922bec3cf11a101ee410807b11f9151e1e589428a4b1a0c41b4047808e254a290ced10f0d011e023884c881712c436f404780423c9402380051042234433d88fc808f00844688a3d113215542b485210b6e16044b184a90a9212fc023817d085203e47f786332142176c334840a8a4315a43b387691d961bb462791371286251c49b435f9e361e1a193c0470cd10a46560886684432b04432417d81f20a42090c18f206d015e14091a2804324842aa884d0ae6015c010832710420bd425885fb11a20f6c86b841101b6258c11081bf024202bc0be434d8962192c3c3432780ae001441088fd14b6226202bc9210aaa00844be88d1109a15a4010897d0ae6015c292852112ba258c25a8429097e2a14144850701e619d43418f391e6e250c1af8937077a0d3202bc0210ad225f4938928d0322036c0c783d70d060c9c8988549126e15f402b889888ff063c213c4b52271108618891da880f312c3c58d9a859f35246c782cf1a6d01462138506804300842a4847f12a60acc0288021095210a42aa884d11a20ebc2b484210d4a14844a1840712c510ce25588c680a300842a4857908fe1aac4a9884d0ae6008425484f3086610a46c38da1051214842a38a85097e0184283868300a23cdc2f28c9a88ff00842a4802108fe12a4144439d8956223a03dc4b100f50d8e0078362825304a47fe434382e20e72130c2fd04c10cfe1a1833e8cbb144c49742db87ae0b6a31bc51712ed189e1e787aa8bef00144b245b3877628622c1c57321b115961e78988831b0eec0c6454b8ade26722a4c4ab12b9151e159892111320bcc3a88a5e88ff254c07b8005062611fc241d0df1aad11fe17e87de8843482455982aa87e70f341e788b485670f344904021924215544a9802105662342193c429096a43ac19342b38ad216043b7873f12d50a4625a8b4480430084490405785660882010c953079a0084002829105e6264402b40219242254c42680f712d61cf439985830a4a14844ae8963096a011c01043d982b2249a16cc3ab0f3905f61e2817d040d0a4600290df05b2098414842d9800a437c569426185ea0bec46b420d85f623b20c1ced9072616cc2f9416da00219bc2d5416b89064aaa015c27704fa00cc04f400580561ae400240959e46025495940cd9da2033206fc035083503368e182d8812b3c8c94740638d3a44ca002c20d00560c2c1df91db0009008621490eb02d50016313802b06160efc04a800500c63e842b2825e800b189c04a802b061600141df802100b2) (ReplayFast.packedGroup 6 0xc5428980ef039615e435580cd031a0eec07386710d02260a073c0e704023c040be431587aa159c155857f03361dbc39f8201127d0b76194804d00460b7428983bd016603bc490836316c648ac115831505020f540f983b90e5e1c645444363877a0d8c44e42dd8652013401185670afe1da429080b3810a0ca4026802309e60b741f585190af21aac05986710d0223d21f5c08505ba0d7e194804d1242008c2b383d511e20ebc2f242dd86360ca4077804d004613cc1de922b05ba02cc3ce42dd877a1da4487886e850716143f3408586520134011892101de021435785eb0fd902161ea84f3010a23aa0c6c329009a24841ea80230ace03bc44e818d031e085c765873704022232073c0e71279097627980b284af0eec0b1419780ee1ef20c6c097243505ee3cd87a51d961b0c0bd417d8aaa0f3c2b4804702c61d720bdc21702c73b2c16e8218809b03bc0bd804c807300e4877404d9e4a0134468415f929e048649f80e787a6066c5298956810b066c05982aa809b03bc04280e7009a04840af80ef1dde1544523415f91f2239c0778eef0aa20f3c2b4877a824305cc1e281f506360f7412e91d0809b039c1f28579010a1aac2aa832901de11b418e817316ae013425492d5013a1834900404d879e04842b4857924ea16043b38ecb1d7e063c02681eb0122027404380df0976005c7328cbd0142417a090c5790556063c0f5809d0f21039e077808502e6474c07391490aaa20442b484b106be1602073d14911e102ce4808513120502c60888557079e15a417c92cd14be1cdc39c8ecb0dda3afc10c92c3009a050c05d80b302c6039c36b86e0810b02140588f25115102c6042886f010a02c42aa82cb065203bc0e5815f016a1fb448083cf077615a42aa818d0a3e04841f687690b02192492c85fb013223d20afc08502be02c404287ec82bf3b14478412187761bb47688ebd03fd02d61e783bb0ad215fc90482ab0ed21bb40af82dc810b3c940908861024202d40588f2501de1f5c76288c10a421ce43b489a511aa0fac04240098ad215fc3b381f3055648c4397804d0011048605a80dd8aaa048205ac0b10aaa3c9407780b501ba21743de85131d8a217c42b83eb0c4e486206ec0b51e4a234c79280b1016a144c28f87dd1d8a05f406e88ca82fb4af4461818d0a1e4b3206ec0ef013240040be84b508521eb45a940b5816a02c42aa87cd1d8a291c44640b58162155406e80b5054a255a05ac56903e6144c28f80b501f23bdc15286e50f361e9425486c3254e133c298847d12ca15cc24f8429129503760588ec5104a02d607785690a26147c40f831d07d63bdc31182570f320f4c05785fb0992022440d40b18f5e21bc3d7879f0ad215543da857f0ed204440588965016a251c47840b58ad215fc3b38ecb14ca23aa058c79f02221ebc2aa87b501de0b2c1f588f1077a15a42bf87691da21bb492c83bb101626c405a80b1062a23ac2b4857f0ece07cc1e982ab24621cbc0cb80dd05051ed63cf85550f5e21bc2b484b10b021da43768ed1200a3bac26a89008f5f19ec3cf47ad88f2171c31a47ab8ad2102a3cfc10b1e4a11d21f5c68307d51e764d2865d10d91e2e06a84c88f0b49fc4544565833615923bfc34521511dee5568a648ea721843ee8f7f1159095e2b48077101d021631392cc80db021412b806c8e7b1104741425da06a097237ac3990716455a323c23d1d990ede1db855703fd190670f86470c7a190475146479d56191c752416f82de005a36cc3bd23c91b4e2d1859f0d0d1b460a890368d43183413f4023804625921b1c3b705020f540f98ef70f361e8c3d2872f0e3a1b0c18a8a891f1607fa090c56901e70d7c2bf402380421a8449086d10d5e11b40858899024203cc4b1895d0a3e008a090c46d11320f542b488fd12c604841b1895c8da31a8435ac9210aaa17ac41046a180aa234234ec7850f0d18562fa81ec8c0b02bc17744758fba218452d88ac85df0a0417786d90f0d0a263c3885081e715cc18e9001085212d4144809908ea11e40798b530e0618148eb91531d76293a301c60b0d2911d621484b50512026423a80f301da454c352834e8bf71e6c3d28ecb0d86085c34e90048bd712c42fd40238aae0f542b482ab246215fc02680e30ed23b4477b80228af70bcc17788a683cb063c0a881e486c7147c1a8412193de02640a8812103d9067e258819e82f705ec2c28982835705cc0d591ec82bf155c1e785690ece1da476586ed1d7e0864760815f25310d462aa8787095615ea16ec04d06a207fa0cfc19b0de9031e17c886280ab01544be82dc80ab031c02a819f1e122492063c19f100e031c16e89b5033e25942b386d3110212c436f88e485c702e447042dd833e0154492424380ee2192063c19f018d069e258851315a106964be8952833f03bc02a895308be05dc368405580aa24da074c0f70aee26044ba8387033e0694589836303061c9a067c981072625d44c291d505c5031e020884480ab033c02a80e90486031c43c86af07ca15e43558981034e0e441c385a11b561ad44d8876925b2248a121c041107903a60748020811f023c0a040cf819e015407781a7878626043678391048503be020884c819f015406781a7018f3bbc8f680c7018203ba0d3c055034e033a074c0e902ee03a40d4808d03cd069e4c0926d0722)) (q (ReplayFast.packedGroup 6 0x184c55091d3035a014a0bdc191035605ec1d783cf0ad212643f4417b82f600740c8800911c215540be809903ca23dc33286a3207e239a0bec009032223840d58569003a0694479817d11ed05ee00483af035615a40c8801d11c223e40bd80cd11ce1ac447b41e582ea283c3789059081a030412841ab808e064445441a582ea12fc0909058833706bc309417d93c2147c0be87a48323011c2fe88d0831b05d45079059007603043af825105cd05f639992ba82c305d48e940bb87960fa2038c07102a227bc21940b7813a1d1c23d40b1853201da011c1510b09007600e8047004602c40d280f9118215a406d891507aa086437b8ed1032102c6011804710ae15a44348161008e008c42b856910d2007406d80f910ea0f5405d8218804702c4011817d0ad2007406d83cf04323b2c39b86f70dda3b040a88767022202dc00487e105ca1f8c83b828314a2259205bc023003a02dc07c83cf075a15a406d82191d961cdc1f686fb0e3e155c93a89210c860b5205bc0471152011c00e8009117203e40f880b682bb06841904023803a036c0048023048215a41e782191d961cdc11083a907da0be476787be804705742b4801d01b60f3c10c8ecb0e6e002411083a907da03e4011415d808e214400e80f9031900760ae88ed008e00740ae819b01aa23042b4881101721b7c60684ad013a2e720d2c8ed118215a420588108337011c0ae88570ad221a400e816180ee1f120aec161008e057408887851152155c94c86ed0e7209720b0c01d0fd205741528047003a1f5a0aec04702ba216c258886b07560bdc2aa872882bb011c00e85550f7a291c3df401d803a254a0aac1ad0b2d007600e817d033602c42b4810b05222362058c17d054a066a00ec17d02c2066c26688fd0aae0b2c1e785690216072c05882f91582297c39b873902ba055476586ed1d7e086400e9298833717f443540b783361ce445883f3016d0636429818d040105f6023817d034a011c45441a5808e15f490c418d831a1ce20bec55710b505860b0894d02c200240d2817d0de61e9c00484ee834b0584443417d834a06aa0bdc3710ac9058612b87d902f605f414488f7079e469c0b086eb0dda297c765873905e63afc17288d9031e1c2c473417d801223842b4800903ca15fc2c08ac109561cdc499892b1d96144c75f847f126905ee43587d9052e05f40bd87d90ad216045608737112e0e7476589cf084d0a5e004887e85230bcc19541e5875a155c3b387691d961bb475f81e503fd0a262fe825682f70f3c3b3876f1d961cfc75f82e505ae063c0bd425d8afa4b3212bc0470332090478588cc8483011c42d41f18af6192a0d5d1a711b906961db894d02c224920cdc2011161066600488b8831b3b44144417d879e15a41d48fe30afe0aac1ff876f031e0dc439f817b80461c2c148415f831607e4271412182ea158c7f384e90cda412a089c40b11f9021603b886e808f021402385771e4a120c1ed845f1fa60034048926281d314f476c40e78a320d42023c0e922fe039c0748f25022645fc02a92cb03e20ed42aa890d11ce0a0417580470e5e297c19987d0822703a404284e522fe220a079c4a9027d03a60d2808509ca3c9402a8371062e0f2c1d7889903e20a5c47e40e792fa24ea063c09706222b6c13e4085810a258a059d20f0352119c0078171092e044a042c0b3010a26d44a94085810a25942b385131e4a208435e80548167021400485250166259490687e524260f2402a80e711b6031a073c3e501cd02ce0428f250a26159c1f2855300aa333c96580b301cf1ff43ef80e3a466203a059c0090a4a236c3bc408581d202cc071855701e626d4792808501ce255a079c0e3016602144b489010ace102a073c9010db6248a042c0b3010a2092071c895016702cc7928f0b00a902ce05980e3136a2232071cf2500aa227c066c9df0cb902ce792805501660ea41f280850f9a0bb4063c9f707d902ce1e68878810b258c79280551132469c37687390ed2069432e8055016645fc04240b3a426015417285b6810b0b94488820111d10136289824080470bcc06340098aaa0ca40268023124202140048055149a2302011c08500120ca4026802300aa03bc06686af0166144c46940cd86520134004805501de03344e08474819b0ca40268023019a144c004805511a50336042804d124203bc06681730c0a1caa066c329009a008c2b3857f0ed21bb400480550ea502160048329009a0154454400981de002459b80cd010a0ca4077800902e60f140268023124215e4071851901e6039c951809912b903ce1e284f30d560c7a073c513104a2a1c37b8ecb1da21cdc10081210baa4b12071c0cd010a0ca4077800902e60f14026892107aa008c2b384f3256e0aac2bf819b0ed21dbc768873f0402038c4cd81ab02bd038e40485d5144d03360048329009a008c07780cd13360972066c35f010b03bc0048173009a248439580af03de03341778084819b05cc1e28ac904da43ba004c555001102ee29086f68167159c079400981660ca40268921004603bc0e582dd019a0d54004889906520134011851312420f542b380ef03960eec0bd87868013159c2bf876f0e7e080444685670afe1da476886ed0ece0f5415581992462038c14083bb0fe6095c05d8eeb0cc60022066c329009a008c49080b305ba) (ReplayFast.packedGroup 6 0x8e2aa802101de01542b3801d000a00242ee80390f9a2184335888c804301b4011804101e2008452d88e08047010401180f30042012c42240418046008401c8040809717dc28d804a804701542b380f3000a008c18083bf0aaa008401c880707be2202079c0390042001440388811252044479288ba81e300844004041808220a2010c06d01de03c42ab80550ace008c00288210042254c18083bf07bd0086010805481e300e444c404b800a17dc18083bf0cae269201cc041109a00e400280230096234201cc0f30aaa015401c819f128500e6078800500460f1c0fa8113126e05cc01c8ef482270f3c02a856714b903c600289530d72008a075c37101610156011801d0bed0016490804101d601541da855500da001442689650ace03c44a983cd167603ce036882081e303ac784802281d701b435a88d08043159c2aa84b105fa0dfc2c040058042001401140a782ca07dc2bb900b0686119c053908881d303a40b2834301ce004403c40e98dc62d7c1c883c7040e1b2c1f740e78aee05c40b28343162a060a05ac20b02ea47fc1c381ef0b0a3ff407480b481bb15341ec80c182ae056c44440b7897a156a05ac12123fd01b6020884d003b025c00e8023061e0efc03680b701ba12a41fa83c9018204fa036c09701ba15a405b8557003a008c18785810ed21bb41df83f507921dd406d81ef03fa04e200ec95301ba00740368023060602d404c84b501cd01b600e80dd00460c0c07c8071016e155c05a8099096a04f405792990dd63b2c75f818f05ce3cbc215806c816b0b2c2b480b70aae072c08580b50a92160200ec0dd016e15a400e810b05222482061cf0b124502d63b486ed1d821d9c7658ebf1da20f3c1d685690aae030c77580b509aa058a05ac3cf0aae030c05a40e784761a8478b823908350376011830d00461aec46840cb92320f4449f40c181b60302061c3b30ed22a5c3b740c18ad2155c10c87750dee12a43768ad7028102ee36780c9019d02de01188990dc6032c1e3820702ca025c380802281631564786408d875202ea036c0f100d902262d1832280ef15641b9401d85260072038c0c3050d01060e5804080af07dc39a404d85d60a8a023c609031100a60148116804723f400ec071003a15a4089804710410076038867b0046007402389c10f99011e00e804700120132023c07100ae1eac0238077102d015e02380710ad2007401189c100ae01de03885691455015e03b87c6808f007403885690046011c0048311012e015c1d3861323a6063c0a880890aae07fc37586ed1d961da410a858101b603ca044c023003a025c004831104fa0924023805707160e9c1c380711382224c18889c11102184c0c780970ad207cc3c380890f36227c7658721097e40fc44283d3062e086c397836101b60a0433a8139027e21e48fa86fd0922141a038c04700e2023452d87d6811b007401189c1048101c600e800900e20136188860d009901c604b801d0622466c01189c1008e002406e861323a6015c033815107120e1c797807104fe1a3430586071f4e16ac058825f0f0e02343d292bd0d8628ac1db8858816318cc0754071a3a6184c04b80dd136e09940389065081e231a044c56701cd02160448edd002d01c6132836a80af0c248cd8311012e108413e861323a6019c0bc81690392097c1ab859f048d008e01188fc809b12d405b4023809a011c01180b0809b008c0388824804703042b4808502f601c403b816113c21e6c1dc801d0046207c04e8a3d207e07cc3fe8057101d008e011804c82c3002440340c180e205ec04280470fba12c417d869d0c0203040b084290bfe02742c2839f03da06f40b88f51238905862a98965257a069a060ca3d00390216038816102fa0304785816102fa15a404240c18ad2002420580c082fb0024038859882c301c4023800911763c2c0b0819682f701c4023817b0a3e05f433d88ca82fb147c40d417b80e2011c004817b069a154c95a86be82f70d3495a8a2b0ffd05862b48474819b0334618829d0f1103366e489931c39030612187c280f718540f7407192c601c4289807b019a00744f7817102ca02641e0830900122594384903f01823c6429a8533012a037202bc3d300ad0376188827c819b01c44b1851f12b9031e30991d3031e1b4203dc161018e01ec1d88071008e002444b8f0b0aaa15a406680dd1456257a06ec51912c1033604c8569019a27bc0f68151031e06840c5803703fe1bac3768ecb0ed208542c080db0e81031e023807111a6144c467407b808e002445d88810ad21e1c51587a50d860edc0a889ef12c101c600e817b01ba01c4004807b23360c4404b827d23a6031c1ab836b04fd05ee0388161803a0024046919b0622025c13e861323a6068c0c58037007a04e413f80f906ad023681f81af0d0613c42ff83d720ee0264046832d16d23db206ec3c1061101c606e807112ca155400e807b12860f4c8be4071808e002445c88cd119e01342b3807081bb03740be804702c205ec4f78151119e01344694161808e05820bec047033105ee464885882c34af41a840cd93de026493581ed00a705140e4401d82f623b40bd8047118215a400e807710210076004817b124a011c460801d00a6253c06681611299014e029819b1275014e0c681f307a6249418b83b109de1e6c3978281122a))) (q (q (ReplayFast.packedGroup 6 0xc1405a830506161aa4074914281eb304461981dd186903a631188d880f302e444c40518c4623f2023c62310d5007631188a8800b0f6c4c084fd003a001402389bd020e2482002c0f5008e0f6c4de81bf000a00c4017872a800b011c27e83c1021626f45588535059626d44268575082200142d080790852183402881bc80f32f1403a80e8808f25f44b28009008e459455180f500f20f042bb8a9d0226081a03cc04712fa259400483db0782071486786c70449011e1ed90ff12fa259400481b1036e3be44be8965001206c40db884d09fa011c39580791ffa00142d0876c808f0aa402385f512fa06c427e85a1000a309c6c6801d02362f140188b14808f06dc3b8897d12ca00240d884fd097603f42478af70c1a011a089c3db0daa435a088c23f0b71043e242854e821b0e247cb410588de3df2077c1dd01dd00061ac86510c5219e4000906281e72e845e29193177503c66cb84f71afd001600288fa81df001429440e9800a256a031c0631dad039e7548e6d08723a1a061cbcb07063682052c0a5024e4772020c5611dde0102047c30d011d01260088481009102ee1c39108816b001448f40279772346c00f8d3104ea09ec2f480b51ab2009c62180bb1f0e11146af40279a362ee45358a6d0186357423580270912124c3fa80c7802a07bc42640c381b60ba42f4801f14d211047cf8f87071a1e4c3a7810b02360f447a18c1d014a27c46b185bb046208cc140829f062e18ec1c240bb849e04346ae913f183902d62f4843b04f227aa013cd1b1ac616ec2f48bb9003e44fc60e92831f8218b437f870706aa3ddc3668d5f2496111466480271f3a41f40e5801509e6054c62140b18876443c12c40898ac22922041c005114101f603e808301123bdc3d3873f05f224dc04688d122fe250a044c07d054a020e1d5888105f2188c2b784b706a618ac2a882cd0f4e1cfc0468885235621841e791cd01621e3443c407d913201f449c856f096e18ac785896880fb23f444c8089010602ec2b784b706a614d429b85390c56030c315810b05e6031c05a807c818f15ac14840bb91ca02ec04488ba81070c0c25b835301f242847fd86f9027e020c85a40bb879e15ac06340b5a3a6025c186814f040a0502058c1f30b89029e3b084fb0035022625b80ba810b2084020c00912ca07d4020856300c62c42020c0050096168402089670ac23dac2548a1d054223b4492820d129a252433285590c4636646b9844f0d3d01060118a1d001225940d280b300960214454857d00822332042c04b075e021447083cf05fa0fb44fb88f6810b008c50e82a1079e158402585a11ed612a453e873b0d8201044ac806d1b322bfc2278d7280fb189c45d88d30a5e22fa031c063064d01565e38d53023230a2026c74b021e0134337844d1ccd013622c929c809700244b280230e8a269a009c005100a204c4068371000a201440680b110450026002800923ee259a004c937004600248f880128083156490c40138046004c00484f300aa3c94020817523fe454404440418046013402a801312a6012c00484f3010e0244042807d0082022681081e925420722020c1510081012e00481ef03da05c40c7804b010b15c4326407d901e20943f68371079619944e2405580463cd40268561078e0fbc0a8800907ce004c4a9882100830bf44a1807d0081013650e80228027008c8d58a1d0086004c0ba8f3503d2063c4a9804b91a214ac47e40138012008c02585611ed615bc27980130b420a34026404ba0422f44264817102ca012a026c0230ac2002414583dd09e607d4950804d03de05c410186e90a5a46c2026c02f0dd202247b940138ade0f742b081f5078e0a144d3852d074a004c12d810509961514125404b802e0e248164009804647dc49b800900461b9c02580551246082c8ff822722a202947fe92628097008c2b0800909fa012c13083130cca133450e804d008605c407380a71aa50156004804b00aa02d44b1406d8c4623da02ac4bd00aa012c004802309fa46ac50e804d04c2054491981370a2a250202ac04b0012008c02a84fd016a253202ac023001212f427e8a1d009a054409b8515129501362b08a1d216640841f78227025207ba025c0e90011010646688c7097a145409b4009801201041f2804b00aa3cd43e78313116205d481080af1e6a1f7454f8a63190e1ce402688ac80ab00140ba83e5076a2b8445987db05e23cd48ff88ab062602bc140862322560b6419c8a090529012e00488b50082012c0048a9f0e723b444f088d280971f74004c9210096010402a8f3507ca0c4c1308175204202bc1da8009079e07cc64383ed0e7201343f640558ad60ed44bf800505e607cc79a91ff0fd602bc2e2862305b1012e1da8041009600241e782fd07da1ce476889e11239012e00e881d0ab2199402083cf07ca012c13087d0809727843d087230cca12f42b083c7134e1b8c1f780110026054409b833d0a2a206c042880e8083008c8d789528073188c4764023800a259a010c00512a100760028826801315ac4bf4005800a3c940118021001203bc00285dd0af2007402a85670d562a4c54a8ef500721f7446286270cb100e6010800901de00142ee8579003a1aac5498a951dea008c2aa80550ace00e431381110ef6203a01cc02101de015400e8009000a177440a819f127d) (ReplayFast.packedGroup 6 0x5203cc07911f9052e0a5887e8257079c0954197a3ae0afa0c6c18d03be17c203dc07b02810136026847b12b906365fb81d71759060e005800f147607020bec05f090a03cc21840278396009a0abc15702b2238a033c06706d1030623c80c112b905ee207895c82f31aa40114161a4f20d3a0adc26f25a5052e171880082931e143eb40b9912a02e447b412b82c22132088c53f0b1d041e27b8d828207466402540fd882e1d6420a40eb8ac240841f78f8f00b2089a073c16d02220d2a06ec0ab109903060bc817d02f6060c5f740b1a33a061a055c187002901e603c88208107020c20040058bc64212001c0230006128425984b71f9e15d425380ab001a00141ed83e1070e0e44009884d217a02c48d090570d121a340419157031a061c00a8035032e0b12058cbd10cbe2ad2001c003000a087400980379fc22132001c023000a1a1410e80f701560f6c1f08387006200fc01b8bd10a1a02c4001840e816315d48de80ea815702ac0118575094e120420240ab800a087458a80a9898e4aca002c005037e00142ba8229094d02362178055815631fc0eb8ca4804f0374060887a800b008c18c921300163c94046825f0046009c2ba822520a61a144c080a900262134073800501fa0f141b389b904c20c4c2d0805501621a3c813832e81fb008c34289811e4a03ae009818c800b00141de83bf030e082406a881702561aa460940e78aea08944c080a901d6004c0118685169e002c7c79021006a21340cc8023006a15d402b800301cd03ae0118685015203f4009884d01d61a3c00a803f081d03f62cd807302062f2a075d21300163c94046825f03ee008c013838f0aea0894829848907160e242c4854f240a140430185ab0c3e16840a782b904e902360fb8023004e0e3c2ba822520a6122404681490a9e1404303869480ab21340c683c506ce098418980b1204e17d46a78991150201b433280548163353c5408c8702b601b2046c1490152008c342859f082607dc013838f0aea414c24489811e4a002c006838b0026213405886551532045c3bf808d031902a6013838f004607dc079905309123fb2041c4e7007e4b42013c02320a6008c07584b3096e45dc0d981bb004e0e84009857503ee03f40838b150912020c07980a900ae1fec0a5819f002a21320cfc1871daa1a2c37a414b87f20634001803501cf039c5388d86815307dc01183a1091203cc25b80fd010606cc58a8107096606e40dd80130aea1624354854f0a02052c12f83570b3e16940bf8413015206342078267016906364268959102e2524447891b0aba05640c8414b89660e640a584b3096e2d3c019818d006a21340ccc08d032e07846484197909a148c4b1418d80360d2410f8209192232348148c8482970e640a589610dea1a3c76a414b909a005401f8187081e1a3c8ab410382063a1c22d8e8a820711141c040f38abe3eea075c3190045038e17a82fd122d02d67c7910c804f009c24e80b3804612cc0214027804626048298575044a03f4041802701663ed42c483f88167008c4c090530aea089407e8083004e1aa4058c0230aea163a041c56106ce2ad2013c0230632008c8298575037e1a147e9898124263c940fb83a50026213404185410a0e015c0629293004e023481382d08003179c000408d8652005401986470d1e023416240278a824a4c194884d004e005401986470d1e02c2013c54125260cfc0a3869506ae009a041c1f7004615d41129053091206fc3428fd31302484c79283a50026052c28087b10a9e157c2c492930652213411e8083004e0d3c34580b1811a357c6918c911b2e4a04882408d811a32340ee8d5a811b02340ee8c83191628c4649408d991235946ac8d610bc24262013c84d02a206140a3902704ea0c4c14982c70c42023405880271ab502c60ef80f3176a46145e3408d9afa2f046918d6f016234e2041d293109a020c813859a81070d3c34582af058a077464684431925015e3a6858e80431cb420a803503d5004e93687e5035226d42ba9213241e483405981ed03d203f4081839707920544797927b00621c9c02b8a13098e154495986b30936004c2c9868d0042204404187f90fe203ac3f7408385e62094071880680430084041819112a5020e48a83ad03fe1bb42ec4021804221d4439887701d621c2010c88711060bc443f8371075202340c68b3f0e71004e05980830fca02d490781a903d203f493d81031e5e49b40a89213136a004c90781a903da07a4018920d072e015c2a88151004206461d68190804326d4010419193ce16b20c6ce43031a393c3228e4c831b390c0c6863f1c95063631d8e42831333cc5ec81d51c79060e0be843f17fd05f60bc817b08aa10f45f8417b88b2115c39e41798ea24a1422d84451cf905d629a911082e719442ce4169870e2d320b2c1651a5216f468e41658b8216fc6ba416383be33420b0c76b02c207340ed8cd082c32f040e88ba682a71a347f7414f856a1d2209ec537218d04e63b18f6a826f47dc42641198232008a090c68f2549046625b926d0231033e4be919f019e248c2b8811b896e18aa067c0cf109a046c8cf92672596244c1ba8a2f23d621e208dd19f1229033e25b926d019e046633f8352819f12dc06780f7233e298404c90a71f96474c78b80371f65045e3548aa88227156402388de81d3)) (q (ReplayFast.packedGroup 6 0x23fc46682a5113501b60298099004e143c186827900720ba41d783ed0e721bb4822811280cf06dc09880731d45014e0118353061a16840118053007214d42af811900ce36640d2896280cf008c25b823d1fde10a4096824680a7011c0118593061a168401c8023097236840d2806d1b55011e8f18022804f0464013830d0b42366418685a10072011c0c984f3013233544eb8d6303ba3252013c03900ce008c02984b9004e011c04c830d023216840c984f300ee2ec40ef8cf680ef072c583901100d2130c7e6814d0c1a0134876834f09d6454a033c4f3008e00e40c98053007202640338cd1039601a47e6801480cf008c25c901080a7009c01c8047032613cc0e580990046080403b82b10182014c0e1831b04de164c00a868f0d1a3f34952806680ef008c25b8077009a17bc9578cfd1a0e08245d74077856a008a029cd031a0e079c5d7402784f20c441748039008e008c02984b70ade18ac013888c80a726541d78ecb0e6e4a2a013c3110072009c80286ef00a61d6c03b895680a70c44494404780a6011c01c8099061a008c13c886b10aa188c35391b31199014e04c83111182011c04c80530636218401c8099061a008c174818101120f14824801d119a05440578517097a156491487a10f461d6c38e84d90cc20d2c11582a71151014e04c830d05d221840c0801d119a156431388de808f00e404c804700a601f40a88159119a19c401c834f04da005203ec30701320ba480286ed0e724b02029c09906222302023c0990306233401c851701320c3402390470de61e9c05b8ef71149011e01c809906220c34453925b116d00e60298039004604dc42680971dd209f40118613031e474c0a88edf0d4a025c774903f01da088c023813a807321340298039012e008c81f91eb00f900e60118039236609f40114039812e008c01c8183096e03da01cc023012e40fc76f91b31ec6025c0638223007204ea15cc2b9057e07ac0f98c00857f2fcc0dc8e848573301475181f11d110ad68d983a2830746cc011409586a6008a029c095109a025c0c1809903da031c0348052842f2f2c6bc81cd1b0d060e04a884d012e008c04c81ed018e05140e4806105621ea204ac095109904ee3968120808f026418682e90072007402383af079e0fb439b87391d961bb49138216812b0ac404a412182422fcc60081bf17d104860908e6903e23952090c219039a3a1204ac30d0046168404b80c70ada13cc1838fed0b2605d404a827d0e5a03dc137868d0d1e04646d4812117f63a5410c8e5e824304840988bd3179a000460441318412080c734412197ba082471b4119861a014207bc0c70e5a013206bc29f1cdd033e69092bf005a2f8a04cc2b10046026450e80d681330ac401185710c5602644c0884d01ee033c15a83cd1e4a0c3417485930b1a42cc51f85511f96104c098804706f604d4540826f0241026604c811881af008c93380f712ea026c11e813b01ae0266306809881af0c340c18aa301ad0ad6067803902610ac625b802280730c44186803882af055c43542af978207ac5de42ab8a6614d485242a9a2b201ac0a04199824e066209ac2430b12092409a42a38d063d82113c227054635c40de8d7e8547081c0f28d6a853f08340df8e88844f35ec6b681c51b1508861138221038a0834705429d870e415214ccc07041a2faa14bcbbd037e2eea14ac00912c90a467c48d9085170a2c0f581bf1ce10a2e75381c51cd50a2619f818a850f0bd443a42838e362592140c1dd109909ee01a841700d6167c0be42478d1a030208ac11506ba1c5209acd71048e365a098c31104f6254c1e6813111320ba41404131804615c419280230ac215c409a81310be50a062ae88de8133008c2b881191442026213ec60d013109ee13c8311061a23f44688899054a254a13cd1eb004509962b6855f0b1e12fc96884e90ba21a240638a0104c909d65dc8d5f03aa3322132c4171dca1444063425d8ac200248d0896484b706ac5ed42579cfe06fc72f424f8ec64682125c75509ad041e6ce810719ad08fe11f8d7f1b2e06fc6b842498492081c1068d88849335bc0648d6c848f06ac6c542439b4235e41068da4848300d407e423f847e07ac1068d6a847f35f40e28d6e847b4b3c25982b0847700d420a82318abe1d0a114cdc71b8606fc6df40eda16a03b451f41118a6e0442113cdfd1c1a06fc70d42219bf607ac6fb40f181e2334a10fcdd1037e373a0cbc30d032d08760538964843711744ae421988a2257210ac45312b90836227895c841712bc4ae4209889a2572103c44b12b9080e22b895c840314744ae41fd8a2a25720f9c44712b907c6222895c83d7110c4ae41e7888225720f2c43f12b9074621e895c839b10ec4ae41c5887225720dfc43712b906f621a895c8377107c4ae41b988b625720dbc45912b9032622a895c810b0f94042408f8192023a05ec127017900160278004821746dc011404182160102065d2cb019504162e38104819f033c01141b38ac24084018879683632c1c31741ab889225720d4c4ed137e07ba0c6c2370b4106260c68188834f349c69d80011b4d0696291895c813312e404c81ed13de030423d9153007e1c0c20d86950a0a1b4c1b289ca83431e5427b84f519d9029e05389c6833f33a43ca84f91c21015e2b6805680eb01d44ae41998bea) (ReplayFast.packedGroup 6 0xf616f82c70b420bbc050853b05c205d418c85c30d1a189409c8fe90c32068c0d780cf007a0aec14480bf04a1033e163868d0272068c05081e302ea0b6416f8fe905c214e409e8319019e08140c581810b8618942d490e90b422a6c08482ff15562082067c2c70d1a04e40d180a103c605d416c850700d20b7c2d081cb065205dc1e1819710420b84192855116a6170c31285a921d218042d082930c42082c54d80cf1a4204b42fa822d15561c141748f3b0c9e0df4580878081430b1c050868f05c207bc06f82df034e04d205fc4c907c50286050818d069d02860f781e90346063c5b6907705be0b8406f82d9012e154416381750c420c6427982ef0b420a4c92f832704d6170c87482710d1a189428385a908d22a6c048827301b6029412881010d8a028406583a7017e04740ae81658522208208ece971d62190c71040bf865605946128d891a96348c08e80be86570cac196c8cd2232084a195c4d509a2283465c8caf00023272193c2e105be07bc06f813503de07a417080df08e6141434a829724050c9601f8f4c8463088c70d40238eae12fc0f182308013002401140f781ee008a01cc039004504d609a802284cb099401142418482008a12ec25d0045093e127802284f709ec01142318462008a11dc23b00450c8e870802286431644011431f930e008a0d9c1b3004505f60be802282230444011405780ae008a18dcfb7004503f607e8022863325c401140838106008a058c0b1004503ce079802281d703ac01141398272008a18bca0700450c5633e8022822f045c011417582ea008a09ec13d00450c468d08022861f28fc01140418082008a150c2a100450c364d68022825304a4011430b9482008a184c58b00450c1e5528022860715040114301940a008a17cc54b00450bde273802285e74b4401142f1a34a008a177cfc900450bb68ce802285d7466401142e7a0b6008a172d02100450b8e3d4802285c33fb401142df9ed6008a16ec62b00450b662b6802285af15bc01142d58abe008a168c57100450b362598022858f164c01142c58b1e008a15fc58d00450ad62c480228557161c01142a78ac2008a0e8c1d11af606fc6b641d183a206ac6b542a59af603246bf429f83a207ac6c5429d84063a8a08dc11b00450a662429056852f170c2e58694850f14140bd41a7834e008a0eaca2d03aa3f545d941d583b607546404283891a0b8213ecd5f199213dc6ad42759e964232137c20b104105ee23b817a84c74b3c01141738b7e05cc89a4257804e04fa123cf630016432201dc027006a00ea006c00d001600bc212423d80ea082c09241d38d36008a0b1c06f04ea074c0b140df8b9a037a115c3f11015066e869819b0f8a0bcc3e0419b85fa434c143415d9c3206ac7014103804606bc010815d097e46ec96b8fed0abe165c24280430a0607ec00b8f2f0a223c12010c02320ee40fc04881af0042066c2b981cb06aa17fc278868314260aac8d0822b0d6e47f4131826b241604e43548695091a00240c58f6d065205b41c9861f0b420a4c117823d1ac235c40818d24847b083402acd591a3a0de47ad8054845f35bc6af8d23020744bc12c400982060984004422b84ce13c2107c1b9043239ca0efc299180505c610181d103562f8207bc6a9077a19c418d83f70d3209bc1a5403b80760502046c1eb184101562da822e801347ac02a89bf1a960024426808d00fa07740eb8085169e339c0df8ce8810b32a40df8ca6801300240178171204100268f5804b0ac215bc2c785a100aa25c402189bf0012021424686a901ee01044c84009a3d6002414a8283002e094402f81de810b0a542b0856f03ea12040b5854f0c1613143984055a3d601542b0856f0b1e47dc04286a90082204202ad1eb0ac215bc0fa884d1a9608044b2850900d6088402f90271f1e083c1c782231e960152111c2230356083470b42239bf203246fe408d80be4304426902701d6027c7c7826b041e02341c483871fee14141b441dfa3d6158414a850d0d1a46820e6c34f00ca031a0d3c23d24761a120d0c4df2299053e16385cb029d067e0d0819e826707c40f581bf176e35344df8d44825f09cc13582de81db305c61a81d71865035e06b80ed04e204bc86081a7039a1a3c1358132839b035c0978e9f035639d20d3ce41035638da099c4f30d1a069c6d4412f81ae03b413890c109e637241358de71c8e3abc3468da90d1e000475640ed81da095c0d581d11ca903b674a8e69037a3a1206bc0d7004e04cc2388271091a09ac097815901ee270c07640d7891a026c06b4181804e050206bc181053e035c0f58e54830339a475181c51d0905666b981bf1b0105367a592ae8277311410c8b9e826f09cc135838b070e0b7c24a829c825b38c471e821917b104666308c5b18da000463741158c7a3acc74781bf1ced044e7038e13037e389207bcdff1c1e06fc70e40ed9cd237247428c71108e379a05bc4091351026604c8bc11ade07346be4099852e08640f88d6a8113357c5dc82191ab101f66f68def037e37ca03bc29d23c901b62f3811480a7014c72d8be303e23942029c0530432073473d405397da06fc5fb40398b12100a013c0230ade12dc315802700da014c188830d007209e4477895511162b5437987a7004e0c3402983111dee23ba036c099004e014c13c830d00da)))) (q (q (q (ReplayFast.packedGroup 6 0xac412b40a198ca31a40de8c6a811f08c41038dfa80af015c1844089822604547468e75037e3aba036ca7b03d629ca02ac1df041e3aa410a8e6c807300e4162403d94de29ec1068a7e806f2c1c7ba402b84c20c4c1104021891e3d2c77c401980d2123c13a40178b4209c413986c4800702242118037000608fc004c68d00120872003c50d0d1a08fa001c08900b6005c5a7803700320aac21191910006001c04f800f160e42ec0fb84890072132c276868f047d001e001801701122d3c00c82ab2322188400385c30d1e09cc0d4862501ca185c8438038800f022401b8423047d000e00b8089006e006415a82ab02f2000c5a782650042068c211800716da072c02d818f02fe010c0488103052e18940ec80db0252040412f802b04e609b403680548057032c13285a10c42149c92f86950c02092c46682130df61b040964003811200dc211800304d608fa001c0190112016c5aa8017013e00cc2d08423006e00f4086800f00561b1434690e9070e000c1b48fa8807b09cc11f403780320ad400b82ab0112108c0bf8621008610741b78485000e08d401b9065029a07dc1cd839501ca3ea41338368806f017c81380368033022421182df00321a3409a401981120b7c2118135002e09bc044808f00be05fc1b7803d013e00cc6908019204e3e3c2d0808b0846170c34790e904d609cc3128b8d0b9e35243078619070e04bc0b2861b01421d541678906814302fc71e408f8112108c0844089802e09bc2d080c72326022402685c30d1a1a3c87486250c1e031c8c980530116028409e804d05ae0b7c25182a7007a1d8c0c280d9109a061c00c82390b5e348413482c1017d0226063919302fe010c15a80890132023c0a681ed109a058c4e4408f94de25cc10c8a7a80e30abc0dc81f31af9005e158815d002e0b5c09c8095026a05d4346850b016d005e0bc817f02ba04e49578095026a170c00b80f901f9005e0bf8027012a49a485380db0b420bac09c82d702364abc01e884d02be15442828069031e01c431081990282005c92f81870d2a09c4362808f074e06d4065824b0659057e79292690615057609c81098212089a09cc03b212d0426874831a820b153c2888323090205ba00bc3c3171a2e0400b40fd8c4a41ac2d840bf9d323a5c6f185e702e5020e16c82d50a11014e029817100a6020c5f281bd17dd02de01390c1033a04fa045c2d505bd021e20c8105007e07ba041c05303ce0824729405584e6015472281bf1c6901b61458083010e07ac65a8ddd00da36f2043c083083a08a465b806d1bbd020e20e81c5037e08a465f8de500db0cd44c54055883a07140844023a5ce08ca00dc007013a024407e84150e06078c0414007816e008c003809d010e024416c80970396022c149804b00da010c05f8485046a005c0fd8f4b0a0607a40af8329046e015400d8139041a334c69283310e0a3cec6b0835b06f104e614d822e80ab35646b88ccb00360d6c02a40bf800e02fa036c0b7000e027415a824280470274048806d0045040e16c82510a02039e0fd82c881533d2c11f408b812e038c04580411041022e2d08097013a038c08180d5015207ec24084c906260984110848d091e10b4791816b23de43cc1cc838b0742022c15a85030d2a039c8df40a985b20274043809104a2005c0fc84c70152121401c824281c702740bc8242818b005c0c5816b02d902fe04e823e80db027404382d9097e0c8c0f18f2f0086403c0fd85f902f9015e34782f680131434959868d0a6a0c42003c06d04e60b9c1358271016e025c0038d5b1a8634c468d848d091e0a0c1308d65017e310a003c26b04e602dc00382cb0506015c69a80090035015e3468d86801313cc33a83590bce093438887170cf2194402b868f1b05001e036860b0c0e1ecc13982e704d609c405b809d010e024416c84f3000e0ad4346868f0532006c11a801703f600e426285ab01c600240b5848d1a6a347c0008d828013025c30584c50b560a3c135809d02060024062835912760bf441040c59e4e34d2004c62104d609c4139809d0206025c0e580db241e02b41f180af0b42002415e80c50652066c32881391a72199c68b40e39a3234bc0008d52800f038c036827305ce02dc6c3848f000e3152071ca67016d001e188826b04e209cc2798fcf01c614146968d411b42355c0038cda81c728a40238097049e078c2698d5701c61fe2036c06d0d1e35e209cc04f0f1d01b66ba806d04e6188405b809d00de1804254821b0e4a1e0c1738097025b12a44108aff12a501b630586070f6609ac13880b7013a021c04884f302720ad4346812d1c7238bc6eb8b090ca201b40a68cf0827309cc173860b016e025c34985db051a04e455c82611c0d04e62468d6a825b1ecc16c84f3056a1a3414c8235002e07ec01c84c50b5605ac2468dbb1bb2000472b40b7813a025c27982c7016e04b4138826b0d1a1a3c1378e631c6234846ed80011cc104b616c82bf013a04d205bc09d012e09bc04e82d9057e00f4163813504e609c469085c11b1a352405b868f213904760bc8696821338cc0f58e2e819f033c71840df85fe1e2a067ce3f041a38f205fc005052620e2041c2f305ee12fc16c81550faa3cbc02180490105028609680a10412096a050cbd7040638ca01ec2e101420b7c192803d009a078c0ba87d50269) (ReplayFast.packedGroup 6 0x940468f58802725d485e82d1044a0e1c00982a700962ac200bc0050055004e85e80a5013a002c00282d113560894001801312ca005c015c31304da05a200bc00b000607a485e805905a226ac1128ccf000a02ec13080171e461ec40cf4017800a098427980170d1a43040cf4017800a09dc7a28f8500563ffc34a400b858e0b3401f800b05ae0bb4035823f1ffe1a5a005c2c702160b5c16289bf007e43044b2825d0016072c053868b0c1609c41358137020e09f46638337002e3f3c31a906b0cb642b41a580d5150205649324017807e4304085896504e2331c13e8107066e09ac4df825d0016072c052816108c2499400b8a8102b1002e085800b007f006c188841d0681002e0f48965013a01347ff803f12ca002c04e804d1ffe09f40f48355012209740e5860b0d1609c41358107198e047c16b84a523160bb401680250316488c60f400b92ca002c026c6972182029a01fc23f1dca1a62005c09d1ffe07a436984a5047e17b41398687203e4644044400585de0b3400282e704e6002a002c00b000a00fc11f8fff023900fe16b800b05e201aa005c2e7000a009c14a800b00ca098c16685390a760b5402680c1085607bc0f68145007e117c0c581c90ba60b6a032c00b02f2047434c81ef03da1c0c832817a801701940058179063e085a005c2ef08d6002a032c06508ca0bba032c5ef000a4abc0f64005936a019418f807102f20bbc173808700fe09cc0f680810116123424785050d26165413480e924be001400e840701c204ea045c06505ce09cc18f8071010e0262040c17923d20e4c18e83110a6a0bbc0aa811103a60b9c032807103de1a940bb808b0d1602042469102811705e40ad40818d16440c24785ef015a0adc062407f863e0004410407185b20bc2032c07102f201fc34c806501c501fe00d841d05b20b5425f8047215e1d5c0f181c680e307b40f78071063e0474396828680e307b40d6807105b20b5425f80e724c501c629c80b305bd019e0388bc31b2e07c46bf401f8b4203d400f8c0e80c70f5c763405d81d600c45a792e52179015e041806a80a7351c0998d4a80a3014c14f805080a70a946be4045811601aa014c77701a60b9200fc62302ad001600282b90242002e8c180c6800b2f1400282191b31001600f80051706020459a40058016007c5418029090a35cc02e8005085a03cc022807300a6053415a8690800b2a0c02e8f45091e12344dd83a3048e015c0024045950601747a2848f090a03cc8ac872d00e63a8c61b8cc51b9a31e475c8d110286076c022833b1ec900a6014800b0262397a014c00b003e2a0c014806301e601cc74e820300cd00a6005801f0052018e1238062800b373463c8eb71bd63ae466280051dc6150a014c5370016007c541802900c70a7474e402980e6460c031400b803e2a0c5f48c05131a171c209841705aa002c7b18fbb090a0b7a00fca83003e2fa44c68c0101922fec0148c0900bb287c16b848509c100a660080c917f6263454180291b52122c8328bb11e8a2f342428053074613744b28ba30402028a029c48520ca03cc396812a8053194460080c917f626345418f45179a014c26680291746015e16b848509b9014e7a28bcd18021cb45d184d5005100e62428038803f35cc00f81b703722a0c5bb8e9500a61214079872d0ed9014e5bb8a8305ae12141d184dd0ed9007e0db81b900023a5402989bb1bce123c2468c71109a3d1475582951b9227d438687131e86007c36689d50b920a4c06a8c3480a706e40db8e9516ee2a0c16c805305aa12fc08740539e8a37248ac8c35091e1cb46388a1f1982172403f8eac80a3365c0f28d8880030b5c00082b1004e0b7415440018562009c02b82c702ea0004029813f030202dc16c868d0a1617d406340018002049c158805d058e000c02b802704e2033416188fc80030ac4163805d00ae014405080b704e21a3c2798c5704d61a346398c5d18ea0004631405d85620b1c03d884d04020694065805700a21a3c34680bf04e2348404a805d023102fe158807b109a032c05f81810332062203dc2b1004e025c03d80be819706ac1018bbb035601446228097109a069404ac2b1058e049c0018057004e09c40c182c3138623da02bc135012901461588057004e0144943405780ae0144065802704e2039486084f302161a3c34680cf1c46388468c80011be5033e02b80cf01b60c3c874864901ad039606d82b105c5033e15880511b11015e06d80be80a3036c1588027027e015c0288097109a033c0ee82b11ab9033e1588c8e80a30ac406d805700a2033c1248e5c819f0ac406d805700a208346c5405180a20ac40e8405781b60ac406780e503a2014604b82b1004e430402b82790c16061c8008a9b01fa091402880d681cb03240d58d70819f025c42680cf0356077464540cf83563562065c0db0196017406781ab1a65033e1588d3680bb0ac4013813f019e03240d58097109a01741358cb703ba38d202ec097109a0174158803104d638d41138b331662075c4dd82d719fe09e408140cf856202fc04b805d109a09ac11389bb05ae09e408080e50062033c0eb925d0062089c082820d16ca040c684410580622cac67d810389fe036431782d5020904060ee80ce81cb32cc1068cba8197032c1588d88819735bc1038d9701b602fc1358d38817f)) (q (ReplayFast.packedGroup 5 0x126018801505ae00145838179061a06c407b80d88037064c00d403b80e6287c34c402183ee008485e402f85aa010c7dd4027816a027a009c2d51e960c0a000c0010562004c78b809b0001004e158800105ae0b7401d841b0026118c171831b01f23f2a009c2b100760b5c16e841b0b8e454c013827e8013006c0098049005e00244264013805e004c426801b1ad2075c6d040499ad2073c64d4031800a2132017c0c303da213200dc0311a160b34687801b1a2600c46858a5714b208340f581b91a02341413d8bb2803700c4685804908e226fc6808d0f037e3414017801b218101260188d0b059a2ecc52b8a591a1e08640f88d011a0a01cc12382d50b0500c625482c6805f0ac4687802f01fe00c4640828119f100be6878bb3043206e46808d1323060754426402d801e00bc0d94023804608fc13982e6804721340008037047e09ac13889650402008c1b680490d1a1a2c7368dcb1c923a1c6f48eb5005a2e3a024c35506da340c67e8cf519ba338c345802d205e25bc686402380022594100823f04d609c413981c30046340c67e8ceb19ba338c0dd85c100921c347a1912504b230541499074809300044f289ed05961ab2011c00112ca080433b80491a3201f47058dfb1ba617041bb802d0045008603480208093064c0ca88bd05fa177a022d15b204d00fe44c882100f223f417d822a80570fdc1eb91fb04d20a8a012c09d004a12a401580450952088c0474039a2a60732012c09d0056004c01c803f1c2a385c01281eb006a105c704859f06dd00fe024803f002600d411d841509823d1401c802b001209dc7eb80fa809300fc00980350476105426d802b0d2900fe0158221091a123c01c802b04420dbc2eb89bb1ffe05fc0248641041a00fa024ce2918be38ac6ea8df51c4e0d6402782d304a61c3c3be86110c6100fe6fe8e011c0e18e40018dfe807300ac009801b04821074110402b8056259400d841d007235242388052807301ec254826f058e05d40a9402b937e352c04e84f3218200ac6fb84f51c0a1a34089402b813a06fc27990c10026021403e81cb04d6087c1388d19066a1d943828f3b06f20d64709868d1c21009670a8df91c2e37c40778caa8027078c004c09d0011002e2be83ec8013025c00980430012107402f801b052a26ec1b78f631ffe169c2cf82d706da1a540f48031243e0684005867305aa00e416e400b828e00140b38347068a1a9413b80df06260f8c7d282ad029d00260058009004a143410e40258016000c16b8043012e072c11f8051012610547a284170eae17444b28295020e03c4663806d0da607a413e8355009213748c580d1090e) (ReplayFast.packedGroup 4 0x3fc04f805b000d005616b802704c60afc002884d00ea0a8402181f5002a02645dc8019139100ae0188263004e0004002884d12ca01d4100802d00562332018c02712ca001413181fd109a00b44688001004e00144268075005500b6013800100ea08440c98bc1006e3342015c05d1781009e00088208043123c01040138026423a00fc00d005900160028040803b0004013401b85ae05e4176831f05ae05e41868005003a061c8ad811702f2006c0028f37001100760bc801d0062005413983fc803b05e401d823f00020b5c08e8179061a001400e804520ca3f84018401d82f200ec02a401b800a213416b817900361a0c3498bab248e007416a83170cd212fc1818299091a16843b9401d803a05e400d8683023a09cc1358062803b0b5c0028179061a006c01580aa8037006c16b800102f20c345d580d4803705e45d582d7003e01240188179061a25942d0804b01da006c00e404b8002052400d8964803f0b5c000803107ae05e418680051dda0c5408b83f912ca037405883bf017a007c0a588210c6e02e2024c04d02f20b341838301009e0c8417c85390092001426183d702f243045d5804b0d02194c30e8fcb1399013e0008179000a01840e0923f07f6013418286d90c1a09548df8680809b000400280370091012e182825500ed))) (q (q (ReplayFast.packedGroup 3 0x2442d687390e761b740928123015e038400b8a4f16be22e42d9885a800f0b5c000802704c600240a880c705ea010c15f82c5109a3f84003805b006e027c132805700660784364803d01510026013801b12a622642ae8190800f0b5c000884d00860afc0638fe100b6027c0078035004208fc1398052800b098c01382d700020014426800703ea010c009896504020054006809f00ba004402f805b0052002400182dd0046460c26e84871eb100560038013004e00144268965040201d45e040138002009c002804303ea011c170802f0106004c242868d00cd001e16b8001004e0014015826305420b1415f8015003e) (ReplayFast.packedGroup 2 0xbf40038f2500161ce43768009200a0544063806f007e009c376900502a2031c17e82ff0049002601383af05fa002c39d86dd109a01d411e80af0012000403c400985fe0a145db80bb20660072003c00512420b5c000802705ea0b2c131826f058a000c00d800902a2031c003806f004a254c189826d075e)) (q (ReplayFast.packedGroup 1 0x2ca447e4003875e0fb439c86ed05aa258c2a881ff02a21f443308f0b049600e449b4001800a226400d895305ae009c000800504c609bc1628003075e) (ReplayFast.packedGroup 0 0x6c4a9802700020b5429d82a705fa258c44c8f0b0006296c49b85470566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26815 : (runProg 6 (evenMask 217) (s26815,get4 s26815 0) p26815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h63 h64 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4617 u38 38) u63 63) u102 102) u127 127)
  have u81 := (R (R (R (R Z4618 u38 38) u63 63) u102 102) u127 127)
  have u33 := (R (R (R (R Z4619 u38 38) u63 63) u102 102) u127 127)
  have u97 := (R (R (R (R Z4620 u38 38) u63 63) u102 102) u127 127)
  have good : Claims4 f s26815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4829 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),(R (R Z6176 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,(R Z6864 u108 108),Z1712,Z1712⟩,⟨Z2628,Z7648,Z2628,Z2628⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z5126 u63 63) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7187 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3034 124),(R Z7775 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z343,(R (R Z5493 u63 63) u127 127),Z343,Z343⟩,⟨Z1229,Z6478,Z1229,Z1229⟩,⟨Z2231,(R Z7361 u64 64),Z2231,Z2231⟩,Z3489⟩,⟨⟨Z504,Z5994,Z504,Z504⟩,⟨(R u29 Z1470 29),(R (R Z6650 u64 64) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4875 u38 38) u63 63) u102 102) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R Z6208 u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6937 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2734,(R Z7670 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z194,(R (R Z5186 u63 63) u127 127),Z194,Z194⟩,⟨Z1114,(R Z6360 u92 92),Z1114,Z1114⟩,⟨(R u103 Z2026 103),(R Z7220 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7816 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5558 u38 38) u63 63) u102 102) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),(R Z6524 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2255,(R (R Z7403 u16 16) u80 80),Z2255,Z2255⟩,Z3559⟩,⟨⟨Z541,Z6050,Z541,Z541⟩,⟨(R u93 Z1497 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z925 84),Z6260,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1825,(R (R Z7070 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u56 Z2847 56),(R Z7707 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z275,(R (R Z5259 u38 38) u102 102),Z275,Z275⟩,⟨Z1143,(R Z6398 u64 64),Z1143,Z1143⟩,⟨(R u109 Z2115 109),(R Z7273 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3335⟩,⟨⟨(R Z405 u80 80),(R (R Z5671 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,Z6564,Z1343,Z1343⟩,⟨(R u109 Z2320 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3620⟩,⟨⟨Z560,Z6090,Z560,Z560⟩,⟨(R u93 Z1529 93),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R Z7530 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4754⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5072 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),(R (R Z6300 u16 16) u80 80),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1847,(R Z7120 u92 92),Z1847,Z1847⟩,⟨Z2946,Z7745,Z2946,Z2946⟩⟩,⟨⟨Z308,(R (R Z5434 u38 38) u102 102),Z308,Z308⟩,⟨Z1197,Z6434,Z1197,Z1197⟩,⟨Z2179,Z7323,Z2179,Z2179⟩,Z3412⟩,⟨⟨Z478,(R (R Z5773 u63 63) u127 127),Z478,Z478⟩,⟨Z1386,(R Z6604 u108 108),Z1386,Z1386⟩,⟨(R u109 Z2359 109),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3729⟩,⟨⟨(R Z588 u16 16),(R Z6126 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1593 93),Z6839,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z7596 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4838,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z719 u80 80),Z6185,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6875,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u124 Z2668 124),Z7652,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z176,Z5141,Z176,Z176⟩,⟨(R u93 Z1077 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2007 103),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3079 124),Z7782,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z347,(R (R Z5520 u63 63) u127 127),Z347,Z347⟩,⟨Z1235,(R Z6494 u92 92),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z7371,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3496⟩,⟨⟨Z509,(R Z6004 u108 108),Z509,Z509⟩,⟨(R u93 Z1485 93),Z6662,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2475,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2475,Z2475⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4908,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,Z6220,Z776,Z776⟩,⟨(R u103 Z1796 103),(R (R Z6943 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7674,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5213 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,Z6368,Z1119,Z1119⟩,⟨Z2030,Z7229,Z2030,Z2030⟩,⟨(R u124 Z3309 124),(R (R Z7822 u64 64) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z382,(R (R Z5607 u63 63) u127 127),Z382,Z382⟩,⟨Z1307,Z6538,Z1307,Z1307⟩,⟨(R Z2268 u60 60),(R (R Z7408 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3581⟩,⟨⟨Z545,(R Z6060 u92 92),Z545,Z545⟩,⟨(R u29 Z1501 29),Z6766,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5005,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z6270,Z936,Z936⟩,⟨Z1829,(R (R Z7074 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u56 Z2856 56),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z285,Z5270,Z285,Z285⟩,⟨Z1147,(R Z6408 u92 92),Z1147,Z1147⟩,⟨(R u109 Z2128 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),(R (R Z5708 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u92 92),(R Z6574 u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z564,(R Z6098 u64 64),Z564,Z564⟩,⟨Z1553,(R (R Z6791 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z7547 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5091,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1854,(R Z7138 u108 108),Z1854,Z1854⟩,⟨(R u124 Z2975 124),(R Z7749 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z328,Z5448,Z328,Z328⟩,⟨Z1201,(R Z6452 u92 92),Z1201,Z1201⟩,⟨(R Z2184 u108 108),Z7334,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3434⟩,⟨⟨Z489,(R (R Z5842 u63 63) u127 127),Z489,Z489⟩,⟨(R Z1408 u92 92),Z6614,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3759⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z6134,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1628 u64 64),Z6843,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4804 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4850 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R Z6192 u92 92),Z724,Z724⟩,⟨Z1758,Z6912,Z1758,Z1758⟩,⟨(R u49 Z2682 49),Z7658,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z181 84),Z5150,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1091 u81 81),(R (R Z6344 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2011 103),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7795 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z357,Z5526,Z357,Z357⟩,⟨(R u84 Z1244 84),(R Z6502 u92 92),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2241,Z7383,Z2241,Z2241⟩,Z3503⟩,⟨⟨Z518,Z6020,Z518,Z518⟩,⟨(R u93 Z1489 93),Z6676,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2485 u80 80),(R (R Z7465 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4928 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z6238,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R Z6975 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7689 u92 92),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z249,(R (R Z5226 u38 38) u102 102),Z249,Z249⟩,⟨Z1134,Z6382,Z1134,Z1134⟩,⟨(R u56 Z2050 56),(R Z7240 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3319,(R Z7827 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z389,(R (R Z5616 u63 63) u127 127),Z389,Z389⟩,⟨Z1316,Z6546,Z1316,Z1316⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3591⟩,⟨⟨Z550,Z6070,Z550,Z550⟩,⟨(R u29 Z1505 29),Z6774,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5058,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6280,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1833,(R (R Z7078 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2895 49),Z7733,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5284 u38 38) u63 63) u102 102) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1158,Z6416,Z1158,Z1158⟩,⟨Z2150,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2150,Z2150⟩,Z3372⟩,⟨⟨Z459,(R (R Z5720 u38 38) u102 102),Z459,Z459⟩,⟨Z1358,Z6584,Z1358,Z1358⟩,⟨Z2329,(R (R Z7430 u16 16) u80 80),Z2329,Z2329⟩,Z3645⟩,⟨⟨Z569,Z6108,Z569,Z569⟩,⟨(R u29 Z1564 29),Z6809,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),Z7569,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4770⟩⟩,⟨⟨⟨Z146,Z5102,Z146,Z146⟩,⟨(R u84 Z1031 84),(R (R Z6312 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,(R Z7153 u108 108),Z1863,Z1863⟩,⟨(R u124 Z2988 124),Z7757,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z332,(R (R Z5463 u63 63) u127 127),Z332,Z332⟩,⟨Z1209,Z6460,Z1209,Z1209⟩,⟨(R Z2188 u108 108),(R Z7343 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨Z496,Z5968,Z496,Z496⟩,⟨Z1414,Z6624,Z1414,Z1414⟩,⟨(R u109 Z2412 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3767⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6146,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6850,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7635 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4814⟩⟩⟩,⟨⟨⟨⟨Z35,Z4862,Z35,Z35⟩,⟨(R Z748 u16 16),Z6200,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u97 97),(R (R Z6932 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2714 113),Z7664,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z185,(R (R (R (R Z5164 u38 38) u63 63) u102 102) u127 127),Z185,Z185⟩,⟨Z1107,Z6352,Z1107,Z1107⟩,⟨(R u103 Z2021 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7801 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z365,(R (R Z5541 u63 63) u127 127),Z365,Z365⟩,⟨(R Z1278 u17 17),(R Z6512 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2247,(R (R Z7399 u16 16) u80 80),Z2247,Z2247⟩,Z3527⟩,⟨⟨Z525,Z6036,Z525,Z525⟩,⟨(R u93 Z1493 93),Z6696,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4967,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z6246,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,(R (R Z7053 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u56 Z2841 56),(R Z7695 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z261,(R (R Z5238 u38 38) u102 102),Z261,Z261⟩,⟨Z1139,Z6390,Z1139,Z1139⟩,⟨Z2074,Z7255,Z2074,Z2074⟩,⟨Z3324,Z7834,Z3324,Z3324⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z5642 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,Z6556,Z1323,Z1323⟩,⟨(R u109 Z2316 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3615⟩,⟨⟨Z556,Z6080,Z556,Z556⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2528 49),(R Z7511 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5063,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z972 84),(R Z6292 u64 64),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,(R Z7094 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2933 113),(R Z7740 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5422 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1181,(R Z6424 u108 108),Z1181,Z1181⟩,⟨Z2159,(R (R Z7305 u16 16) u80 80),Z2159,Z2159⟩,Z3385⟩,⟨⟨Z472,(R (R Z5754 u38 38) u102 102),Z472,Z472⟩,⟨Z1369,Z6592,Z1369,Z1369⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3654⟩,⟨⟨Z579,Z6116,Z579,Z579⟩,⟨(R u93 Z1581 93),(R Z6831 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z7588,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4777⟩⟩,⟨⟨⟨Z163,(R (R Z5114 u63 63) u127 127),Z163,Z163⟩,⟨(R u84 Z1038 84),(R (R Z6320 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1869 u108 108),Z7158,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7767 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z5475 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u56 Z1216 56),(R Z6468 u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2199,(R (R Z7352 u64 64) u92 92),Z2199,Z2199⟩,Z3463⟩,⟨⟨Z500,Z5984,Z500,Z500⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6638 u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2435,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3797⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6158,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6857,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2615 113),Z7644,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z714,Z6178,Z714,Z714⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z6868 u64 64) u108 108),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7649,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z172,(R (R Z5129 u38 38) u102 102),Z172,Z172⟩,⟨(R Z1065 u17 17),(R (R Z6330 u16 16) u80 80),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u109 Z1917 109),(R (R Z7188 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z3035 124),(R Z7776 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z5498 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1230,Z6480,Z1230,Z1230⟩,⟨Z2232,(R Z7363 u108 108),Z2232,Z2232⟩,Z3491⟩,⟨⟨Z506,Z5996,Z506,Z506⟩,⟨(R u29 Z1474 29),Z6656,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7458 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),Z6210,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6938 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7671 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z5208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,Z6362,Z1116,Z1116⟩,⟨(R u103 Z2027 103),Z7224,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7818 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z5571 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1293 93),(R Z6528 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2257,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2257,Z2257⟩,Z3566⟩,⟨⟨Z542,Z6052,Z542,Z542⟩,⟨(R u93 Z1498 93),Z6759,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3877⟩⟩,⟨⟨⟨Z88,Z4981,Z88,Z88⟩,⟨Z926,Z6262,Z926,Z926⟩,⟨Z1826,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1826,Z1826⟩,⟨(R u56 Z2850 56),(R Z7708 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z276,Z5262,Z276,Z276⟩,⟨Z1144,(R Z6400 u64 64),Z1144,Z1144⟩,⟨(R u109 Z2116 109),(R (R Z7277 u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3337⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5679 u38 38) u63 63) u102 102) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R Z6566 u64 64),Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3632⟩,⟨⟨Z561,Z6092,Z561,Z561⟩,⟨(R u93 Z1531 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z7533,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4755⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R (R Z6301 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,(R (R Z7121 u92 92) u108 108),Z1848,Z1848⟩,⟨(R u62 Z2952 62),Z7746,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z314,Z5436,Z314,Z314⟩,⟨Z1198,Z6436,Z1198,Z1198⟩,⟨Z2180,(R Z7325 u108 108),Z2180,Z2180⟩,Z3417⟩,⟨⟨Z483,(R (R (R (R Z5801 u38 38) u63 63) u102 102) u127 127),Z483,Z483⟩,⟨Z1402,Z6606,Z1402,Z1402⟩,⟨(R u109 Z2362 109),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3733⟩,⟨⟨Z593,(R Z6128 u92 92),Z593,Z593⟩,⟨(R Z1604 u127 127),Z6840,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2588 49),(R Z7605 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4840 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z6186,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1752,(R Z6882 u64 64),Z1752,Z1752⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7653 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u84 Z177 84),Z5142,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1082 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3080 124),(R Z7786 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z353,Z5522,Z353,Z353⟩,⟨(R u84 Z1238 84),(R Z6496 u92 92),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2238 u108 108),(R Z7376 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3498⟩,⟨⟨Z510,Z6008,Z510,Z510⟩,⟨(R u93 Z1486 93),Z6664,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u108 108),(R (R Z7462 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4910,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z6224,Z883,Z883⟩,⟨(R u103 Z1798 103),(R (R Z6944 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7676,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z5217,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,(R Z6374 u108 108),Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z7230,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R Z7823 u108 108),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z383,(R (R Z5608 u38 38) u102 102),Z383,Z383⟩,⟨Z1309,Z6540,Z1309,Z1309⟩,⟨(R u45 Z2297 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3582⟩,⟨⟨Z546,Z6062,Z546,Z546⟩,⟨(R u29 Z1502 29),Z6770,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5014,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z6272,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1830,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1830,Z1830⟩,⟨(R u56 Z2859 56),(R Z7718 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z287,(R (R Z5276 u63 63) u127 127),Z287,Z287⟩,⟨Z1148,Z6410,Z1148,Z1148⟩,⟨(R Z2133 u97 97),(R (R Z7297 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3355⟩,⟨⟨(R u65 Z446 65),(R (R Z5716 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),(R Z6576 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩,⟨⟨Z565,Z6102,Z565,Z565⟩,⟨(R u29 Z1554 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5093 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,(R Z7145 u108 108),Z1856,Z1856⟩,⟨(R u124 Z2976 124),(R Z7752 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z329,(R (R Z5453 u63 63) u127 127),Z329,Z329⟩,⟨Z1203,Z6454,Z1203,Z1203⟩,⟨(R Z2185 u108 108),(R Z7336 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3451⟩,⟨⟨Z491,Z5954,Z491,Z491⟩,⟨(R Z1409 u92 92),Z6616,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3762⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6138,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6847 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z7618,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),Z6194,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6916 u64 64),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2688 49),(R Z7659 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,(R (R Z5156 u63 63) u127 127),Z182,Z182⟩,⟨Z1095,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1095,Z1095⟩,⟨(R u103 Z2012 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7797 u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z359,(R (R Z5531 u63 63) u127 127),Z359,Z359⟩,⟨(R Z1251 u120 120),(R Z6504 u92 92),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2243,(R Z7387 u64 64),Z2243,Z2243⟩,Z3505⟩,⟨⟨Z519,Z6024,Z519,Z519⟩,⟨(R u93 Z1490 93),Z6680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7466 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4936 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z6240,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1818,(R Z6987 u92 92),Z1818,Z1818⟩,⟨(R u103 Z2829 103),(R (R Z7690 u92 92) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z255,Z5230,Z255,Z255⟩,⟨Z1135,Z6384,Z1135,Z1135⟩,⟨(R u103 Z2061 103),Z7249,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3320,(R (R Z7829 u64 64) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z392,(R (R Z5618 u38 38) u102 102),Z392,Z392⟩,⟨Z1317,Z6548,Z1317,Z1317⟩,⟨(R u109 Z2313 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨Z551,(R Z6074 u108 108),Z551,Z551⟩,⟨(R u29 Z1506 29),(R Z6778 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5059,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z962 u17 17),Z6284,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1834,(R (R Z7080 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2921 113),(R Z7734 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5297 u63 63) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,Z6418,Z1167,Z1167⟩,⟨Z2151,(R (R Z7301 u16 16) u80 80),Z2151,Z2151⟩,Z3373⟩,⟨⟨Z460,(R (R (R (R Z5724 u38 38) u63 63) u102 102) u127 127),Z460,Z460⟩,⟨(R Z1359 u92 92),Z6586,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3647⟩,⟨⟨Z573,(R (R Z6110 u16 16) u80 80),Z573,Z573⟩,⟨(R u29 Z1565 29),Z6813,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),(R Z7571 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4772⟩⟩,⟨⟨⟨Z148,Z5103,Z148,Z148⟩,⟨(R u84 Z1034 84),(R (R Z6314 u16 16) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1865 u108 108),(R Z7155 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2997 u126 126),(R Z7758 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z5464 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 Z1210 56),Z6462,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2189,(R Z7345 u92 92),Z2189,Z2189⟩,Z3458⟩,⟨⟨Z497,(R (R Z5970 u16 16) u80 80),Z497,Z497⟩,⟨Z1416,(R Z6630 u108 108),Z1416,Z1416⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3774⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6148,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1641,Z6851,Z1641,Z1641⟩,⟨(R u113 Z2612 113),(R (R Z7636 u92 92) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4867 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,Z6202,Z750,Z750⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6934 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2719 113),(R Z7667 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z186 84),Z5172,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,Z6354,Z1108,Z1108⟩,⟨(R u103 Z2022 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7802 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z366,(R (R Z5542 u38 38) u102 102),Z366,Z366⟩,⟨(R u93 Z1281 93),(R Z6516 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2249,(R (R (R Z7400 u16 16) u80 80) u92 92),Z2249,Z2249⟩,Z3528⟩,⟨⟨Z531,Z6038,Z531,Z531⟩,⟨(R u93 Z1494 93),Z6704,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4968,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z922 84),Z6248,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,(R Z7061 u108 108),Z1822,Z1822⟩,⟨(R u56 Z2843 56),(R (R Z7696 u64 64) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z264,(R (R Z5246 u63 63) u127 127),Z264,Z264⟩,⟨Z1140,Z6392,Z1140,Z1140⟩,⟨(R (R Z2082 u102 102) u120 120),Z7266,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3325⟩,⟨⟨(R Z401 u80 80),(R (R Z5654 u38 38) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z6558,Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3617⟩,⟨⟨Z557,Z6082,Z557,Z557⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2529 49),Z7522,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5064 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z6294 u16 16) u80 80),Z979,Z979⟩,⟨Z1838,Z7099,Z1838,Z1838⟩,⟨(R u113 Z2934 113),(R Z7741 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,(R (R Z5430 u63 63) u127 127),Z300,Z300⟩,⟨Z1193,Z6426,Z1193,Z1193⟩,⟨Z2170,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2170,Z2170⟩,Z3393⟩,⟨⟨Z475,(R (R Z5756 u38 38) u102 102),Z475,Z475⟩,⟨Z1370,Z6596,Z1370,Z1370⟩,⟨(R u45 Z2336 45),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3710⟩,⟨⟨Z580,Z6118,Z580,Z580⟩,⟨(R u93 Z1582 93),(R (R Z6832 u92 92) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z7589,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4779⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1870 u108 108),(R Z7171 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7769 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z340,(R (R Z5476 u38 38) u102 102),Z340,Z340⟩,⟨(R u56 Z1217 56),Z6470,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2209,Z7354,Z2209,Z2209⟩,Z3464⟩,⟨⟨Z501,(R Z5988 u92 92),Z501,Z501⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6640 u108 108),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2456 u64 64),(R (R Z7453 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6160,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1656 u80 80),Z6858,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2616 113),(R Z7645 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4833,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,Z6180,Z715,Z715⟩,⟨(R (R Z1735 u33 33) u38 38),Z6869,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u124 Z2662 124),Z7650,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z5137 u63 63) u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1070 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2004 103),(R (R Z7189 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3045,(R Z7777 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5512 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1232 84),Z6484,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2235,(R Z7369 u64 64),Z2235,Z2235⟩,Z3493⟩,⟨⟨Z507,Z5998,Z507,Z507⟩,⟨(R (R u29 Z1483 29) u61 61),Z6658,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4888 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z6216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7672 u64 64) u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z5209,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z6364,Z1117,Z1117⟩,⟨(R u103 Z2028 103),(R Z7227 u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7819 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z5599 u38 38) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1299 93),Z6534,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2260,(R (R Z7405 u16 16) u80 80),Z2260,Z2260⟩,Z3572⟩,⟨⟨Z543,Z6054,Z543,Z543⟩,⟨(R u93 Z1499 93),(R Z6763 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4982 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R Z6266 u108 108),Z927,Z927⟩,⟨Z1827,(R (R Z7072 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u56 Z2852 56),(R (R Z7712 u92 92) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z281,(R (R Z5267 u63 63) u127 127),Z281,Z281⟩,⟨Z1145,Z6402,Z1145,Z1145⟩,⟨(R u109 Z2121 109),Z7278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3339⟩,⟨⟨(R u65 Z434 65),(R (R Z5692 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z6570,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633⟩,⟨⟨Z562,Z6094,Z562,Z562⟩,⟨(R u93 Z1532 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R Z7538 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5089,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),(R (R Z6302 u16 16) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1850,(R Z7130 u108 108),Z1850,Z1850⟩,⟨(R u62 Z2965 62),(R Z7747 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z321,(R (R Z5442 u63 63) u127 127),Z321,Z321⟩,⟨Z1199,Z6440,Z1199,Z1199⟩,⟨Z2182,(R Z7332 u92 92),Z2182,Z2182⟩,Z3422⟩,⟨⟨Z486,(R (R (R (R Z5806 u38 38) u63 63) u102 102) u127 127),Z486,Z486⟩,⟨Z1406,Z6608,Z1406,Z1406⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3756⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6130,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1606,(R Z6841 u108 108),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R Z7612 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4844,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z6188,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1753,(R (R Z6886 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7654,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z178,(R (R Z5147 u63 63) u127 127),Z178,Z178⟩,⟨(R u93 Z1083 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),(R (R Z7193 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3083 124),(R Z7790 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z354,(R (R Z5523 u38 38) u102 102),Z354,Z354⟩,⟨(R u84 Z1239 84),(R Z6498 u92 92),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2239 u108 108),(R Z7380 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3500⟩,⟨⟨Z511,Z6012,Z511,Z511⟩,⟨(R u93 Z1487 93),Z6666,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7463 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4911,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z6228,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7686 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z244,(R (R Z5221 u63 63) u127 127),Z244,Z244⟩,⟨Z1124,(R Z6376 u108 108),Z1124,Z1124⟩,⟨Z2048,(R Z7231 u108 108),Z2048,Z2048⟩,⟨Z3317,(R Z7824 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z385,Z5610,Z385,Z385⟩,⟨Z1311,(R Z6542 u108 108),Z1311,Z1311⟩,⟨(R u45 Z2301 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3585⟩,⟨⟨Z547,Z6064,Z547,Z547⟩,⟨(R u29 Z1503 29),Z6771,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,(R (R Z7484 u16 16) u80 80),Z2522,Z2522⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5028 u38 38) u63 63) u102 102) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z6276,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1831,(R (R Z7076 u16 16) u80 80),Z1831,Z1831⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7719 u92 92),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z290,(R (R Z5278 u38 38) u102 102),Z290,Z290⟩,⟨Z1154,Z6412,Z1154,Z1154⟩,⟨Z2136,(R (R Z7298 u16 16) u80 80),Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u65 Z447 65),(R (R Z5718 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u92 92),Z6578,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3642⟩,⟨⟨Z567,Z6104,Z567,Z567⟩,⟨(R u29 Z1555 29),Z6801,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z7552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z5095,Z139,Z139⟩,⟨(R u84 Z1027 84),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1857,Z7149,Z1857,Z1857⟩,⟨(R u124 Z2986 124),(R (R Z7753 u64 64) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z5455 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1204,Z6456,Z1204,Z1204⟩,⟨(R Z2186 u108 108),Z7341,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3452⟩,⟨⟨Z492,Z5958,Z492,Z492⟩,⟨(R Z1410 u92 92),Z6618,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3763⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z6142 u108 108),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6848,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7633 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4858 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z6196,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6925 u108 108),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2708 113),(R Z7660 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z5158 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1101,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1101,Z1101⟩,⟨(R u103 Z2013 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7798 u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z360,(R (R Z5533 u38 38) u102 102),Z360,Z360⟩,⟨Z1254,(R (R Z6506 u92 92) u108 108),Z1254,Z1254⟩,⟨Z2244,(R Z7396 u64 64),Z2244,Z2244⟩,Z3506⟩,⟨⟨Z522,Z6030,Z522,Z522⟩,⟨(R u93 Z1491 93),Z6690,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4965 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u17 17),Z6242,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1819,(R Z7017 u108 108),Z1819,Z1819⟩,⟨(R u103 Z2832 103),(R Z7691 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z258,(R (R Z5234 u63 63) u127 127),Z258,Z258⟩,⟨Z1136,Z6386,Z1136,Z1136⟩,⟨(R u103 Z2063 103),(R Z7250 u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3321,(R (R Z7831 u64 64) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z395,(R (R Z5619 u38 38) u102 102),Z395,Z395⟩,⟨Z1321,Z6552,Z1321,Z1321⟩,⟨(R u109 Z2314 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨Z554,(R Z6076 u108 108),Z554,Z554⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2526 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4741⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5060,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),Z6288,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2927 113),Z7736,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5302 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1172,Z6420,Z1172,Z1172⟩,⟨Z2152,(R (R Z7302 u16 16) u80 80),Z2152,Z2152⟩,Z3375⟩,⟨⟨Z465,Z5732,Z465,Z465⟩,⟨Z1360,Z6588,Z1360,Z1360⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7432 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3649⟩,⟨⟨Z574,(R (R Z6112 u16 16) u80 80),Z574,Z574⟩,⟨(R u29 Z1567 29),(R Z6817 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),Z7572,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4774⟩⟩,⟨⟨⟨Z159,Z5104,Z159,Z159⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z6316 u16 16) u80 80),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1866 u108 108),(R Z7156 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2999,(R Z7762 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z334,(R (R Z5472 u63 63) u127 127),Z334,Z334⟩,⟨(R u56 Z1211 56),Z6464,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2197,(R (R Z7346 u92 92) u108 108),Z2197,Z2197⟩,Z3460⟩,⟨⟨Z498,Z5976,Z498,Z498⟩,⟨Z1419,(R Z6632 u108 108),Z1419,Z1419⟩,⟨(R u109 Z2421 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6154,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6855 u64 64),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2613 113),(R Z7637 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4869 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,Z6204,Z767,Z767⟩,⟨Z1765,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R Z7668 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z5177 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1111,Z6356,Z1111,Z1111⟩,⟨(R u103 Z2024 103),Z7205,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7803,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z369,(R (R Z5552 u38 38) u102 102),Z369,Z369⟩,⟨(R u93 Z1286 93),(R Z6518 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2251,(R (R Z7401 u16 16) u80 80),Z2251,Z2251⟩,Z3531⟩,⟨⟨Z536,(R (R Z6042 u16 16) u80 80),Z536,Z536⟩,⟨(R u93 Z1495 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4970 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z923 84),(R Z6252 u92 92),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1823,(R Z7067 u64 64),Z1823,Z1823⟩,⟨(R u56 Z2844 56),(R (R Z7705 u92 92) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z268,Z5247,Z268,Z268⟩,⟨Z1141,Z6394,Z1141,Z1141⟩,⟨(R u45 Z2084 45),(R Z7271 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3328⟩,⟨⟨Z402,Z5656,Z402,Z402⟩,⟨Z1330,Z6560,Z1330,Z1330⟩,⟨(R u109 Z2318 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3618⟩,⟨⟨Z558,Z6084,Z558,Z558⟩,⟨(R u93 Z1527 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z7524 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R (R Z6296 u16 16) u80 80),Z980,Z980⟩,⟨Z1841,(R Z7100 u108 108),Z1841,Z1841⟩,⟨(R u113 Z2939 113),Z7742,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z302,Z5432,Z302,Z302⟩,⟨Z1195,Z6428,Z1195,Z1195⟩,⟨Z2171,(R Z7313 u108 108),Z2171,Z2171⟩,Z3395⟩,⟨⟨Z476,(R (R (R (R Z5760 u38 38) u63 63) u102 102) u127 127),Z476,Z476⟩,⟨Z1380,(R Z6600 u64 64),Z1380,Z1380⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3715⟩,⟨⟨Z581,Z6120,Z581,Z581⟩,⟨(R u93 Z1590 93),(R Z6834 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z7590 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5117,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1871,(R (R Z7173 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u124 Z3029 124),Z7770,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z5480 u38 38) u63 63) u102 102) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 Z1221 56),Z6472,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2229,(R Z7355 u108 108),Z2229,Z2229⟩,Z3467⟩,⟨⟨Z502,Z5990,Z502,Z502⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6644 u108 108),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2457 u16 16),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3821⟩,⟨⟨(R Z693 u16 16),Z6164,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z6862 u64 64),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2617 113),Z7646,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4837 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z718 u80 80),Z6184,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1736 u33 33),(R Z6873 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7651 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z5139 u38 38) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1076 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2006 103),(R (R Z7190 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z3051 u127 127),(R (R Z7781 u64 64) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u103 Z346 103),Z5514,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1233 84),Z6488,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2236 u108 108),(R Z7370 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3495⟩,⟨⟨Z508,Z6000,Z508,Z508⟩,⟨(R u93 Z1484 93),Z6660,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2469,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4897 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z6218,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1789 u33 33),(R (R Z6941 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7673,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z5211,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1118,Z6366,Z1118,Z1118⟩,⟨(R u103 Z2029 103),Z7228,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7821 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z380,Z5601,Z380,Z380⟩,⟨(R Z1304 u81 81),Z6536,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2266 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3575⟩,⟨⟨Z544,(R Z6058 u92 92),Z544,Z544⟩,⟨Z1500,(R (R Z6764 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4990 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),(R Z6268 u108 108),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,(R (R Z7073 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u56 Z2853 56),(R (R Z7713 u92 92) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z284,(R (R Z5268 u38 38) u102 102),Z284,Z284⟩,⟨Z1146,Z6404,Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R (R Z5697 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6572,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩,⟨⟨Z563,Z6096,Z563,Z563⟩,⟨(R u93 Z1534 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2551 113),(R Z7546 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5090,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1021 84),(R (R Z6304 u16 16) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1851,(R Z7136 u64 64),Z1851,Z1851⟩,⟨(R Z2970 u60 60),(R Z7748 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z5445 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1200,Z6444,Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z7333,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3427⟩,⟨⟨Z488,(R (R (R (R Z5810 u38 38) u63 63) u102 102) u127 127),Z488,Z488⟩,⟨(R Z1407 u92 92),Z6612,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2383 45),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3758⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6132,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1627 u16 16),Z6842,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2590 49),(R Z7613 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4848 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z722,(R Z6190 u92 92),Z722,Z722⟩,⟨Z1754,(R (R Z6902 u16 16) u80 80),Z1754,Z1754⟩,⟨Z2681,Z7655,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z5148 u38 38) u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1088 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2010 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3089 124),(R Z7793 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z356,Z5525,Z356,Z356⟩,⟨Z1241,(R Z6500 u92 92),Z1241,Z1241⟩,⟨(R Z2240 u108 108),(R (R Z7382 u64 64) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3501⟩,⟨⟨Z512,Z6016,Z512,Z512⟩,⟨(R u93 Z1488 93),Z6668,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7464 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z6236 u16 16) u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u103 Z1809 103),(R Z6952 u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7688 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z247,Z5222,Z247,Z247⟩,⟨Z1133,Z6378,Z1133,Z1133⟩,⟨(R u56 Z2049 56),(R Z7238 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3318,(R (R Z7826 u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z386,Z5611,Z386,Z386⟩,⟨Z1315,(R Z6544 u108 108),Z1315,Z1315⟩,⟨(R u45 Z2302 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3589⟩,⟨⟨Z548,Z6066,Z548,Z548⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6772 u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2523 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5041 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6278,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1832,(R (R Z7077 u16 16) u80 80),Z1832,Z1832⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7723 u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z294,(R (R Z5279 u38 38) u102 102),Z294,Z294⟩,⟨Z1155,Z6414,Z1155,Z1155⟩,⟨Z2140,(R (R Z7299 u16 16) u80 80),Z2140,Z2140⟩,Z3359⟩,⟨⟨Z455,(R (R Z5719 u38 38) u102 102),Z455,Z455⟩,⟨(R Z1357 u92 92),Z6580,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3644⟩,⟨⟨Z568,Z6106,Z568,Z568⟩,⟨(R u29 Z1556 29),(R Z6805 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),Z7568,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4769⟩⟩,⟨⟨⟨Z141,(R (R Z5101 u63 63) u127 127),Z141,Z141⟩,⟨(R u84 Z1028 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1860,Z7150,Z1860,Z1860⟩,⟨(R u124 Z2987 124),Z7754,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z331,Z5458,Z331,Z331⟩,⟨(R u56 Z1205 56),Z6458,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2187,(R Z7342 u64 64),Z2187,Z2187⟩,Z3454⟩,⟨⟨Z495,Z5960,Z495,Z495⟩,⟨(R Z1411 u92 92),Z6620,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3764⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z6144 u108 108),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6849 u108 108),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7634 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4859 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z747 u16 16),Z6198,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6927,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),Z7661,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z5159 u38 38) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1105,Z6350,Z1105,Z1105⟩,⟨(R u103 Z2016 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7800 u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z363,Z5535,Z363,Z363⟩,⟨(R u29 Z1255 29),(R (R Z6508 u92 92) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,(R (R Z7398 u16 16) u80 80),Z2246,Z2246⟩,Z3524⟩,⟨⟨Z524,Z6034,Z524,Z524⟩,⟨(R u93 Z1492 93),Z6692,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4966,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z920 84),Z6244,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z7022,Z1820,Z1820⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7692 u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z259,Z5236,Z259,Z259⟩,⟨Z1137,Z6388,Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z7251,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3323,Z7833,Z3323,Z3323⟩⟩,⟨⟨Z398,(R (R (R (R Z5624 u38 38) u63 63) u102 102) u127 127),Z398,Z398⟩,⟨Z1322,Z6554,Z1322,Z1322⟩,⟨(R u109 Z2315 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨Z555,Z6078,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2527 49),(R Z7505 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z968 84),(R Z6290 u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1836,(R Z7088 u108 108),Z1836,Z1836⟩,⟨(R u113 Z2928 113),Z7739,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u102 102),Z5420,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1180,(R Z6422 u108 108),Z1180,Z1180⟩,⟨Z2156,(R (R Z7304 u16 16) u80 80),Z2156,Z2156⟩,Z3382⟩,⟨⟨Z471,(R (R Z5737 u63 63) u127 127),Z471,Z471⟩,⟨Z1368,Z6590,Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨Z575,Z6114,Z575,Z575⟩,⟨(R u93 Z1580 93),(R Z6829 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7578 u92 92),Z2575,Z2575⟩,(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5108,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z6318 u16 16) u80 80),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1868 u108 108),(R (R Z7157 u64 64) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7765 u64 64),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z5474 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1215,(R Z6466 u108 108),Z1215,Z1215⟩,⟨Z2198,(R Z7348 u92 92),Z2198,Z2198⟩,Z3462⟩,⟨⟨Z499,Z5980,Z499,Z499⟩,⟨Z1425,(R Z6636 u108 108),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u92 92),(R Z6856 u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2614 113),Z7643,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4817 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4870 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z768,(R Z6206 u108 108),Z768,Z768⟩,⟨Z1773,(R (R Z6936 u16 16) u80 80),Z1773,Z1773⟩,⟨Z2731,(R Z7669 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z189,(R (R Z5182 u63 63) u127 127),Z189,Z189⟩,⟨Z1113,(R Z6358 u92 92),Z1113,Z1113⟩,⟨(R u103 Z2025 103),Z7217,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7811 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z372,(R (R Z5554 u38 38) u102 102),Z372,Z372⟩,⟨(R u93 Z1287 93),(R Z6520 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2253,(R (R Z7402 u16 16) u80 80),Z2253,Z2253⟩,Z3540⟩,⟨⟨Z539,Z6046,Z539,Z539⟩,⟨(R u93 Z1496 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4978 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z924 84),Z6256,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R (R Z7069 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u56 Z2846 56),(R Z7706 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5257 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1142,Z6396,Z1142,Z1142⟩,⟨(R u109 Z2110 109),(R Z7272 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3331⟩,⟨⟨(R Z404 u80 80),(R (R Z5662 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1341,Z6562,Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3619⟩,⟨⟨Z559,Z6086,Z559,Z559⟩,⟨(R u93 Z1528 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z7525,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5067,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u81 81),(R (R Z6298 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,Z7112,Z1845,Z1845⟩,⟨Z2942,Z7743,Z2942,Z2942⟩⟩,⟨⟨Z305,Z5433,Z305,Z305⟩,⟨Z1196,Z6432,Z1196,Z1196⟩,⟨Z2172,(R Z7319 u64 64),Z2172,Z2172⟩,Z3399⟩,⟨⟨Z477,Z5768,Z477,Z477⟩,⟨Z1383,(R Z6602 u108 108),Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3726⟩,⟨⟨Z585,Z6122,Z585,Z585⟩,⟨(R u93 Z1591 93),(R (R Z6838 u64 64) u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),Z7591,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4799⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5118 u38 38) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z6326 u16 16) u80 80),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7176,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z3033 124),Z7771,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u103 Z342 103),Z5488,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1228 84),Z6476,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2230,Z7356,Z2230,Z2230⟩,Z3488⟩,⟨⟨Z503,Z5992,Z503,Z503⟩,⟨(R u29 Z1468 29),(R Z6648 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3823⟩,⟨⟨(R Z694 u16 16),(R (R Z6174 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6863 u108 108),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2626,Z7647,Z2626,Z2626⟩,Z4828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26815 ok26815)
