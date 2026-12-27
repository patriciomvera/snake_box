import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135043461647171776) (lf 1044953872617766960) (lf 57349)) (node (lf 130304007577765) (lf 1080976073842098252) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 9298077847537477845046) (lf 15503909063) (lf 15503909063)) (node (lf 7584161865) (lf 138004548747372) (lf 7584161865) (lf 7584161865))) (node (node (lf 598025) (lf 3211591) (lf 598025) (lf 598025)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 9372063005305799114848) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 6125057699778824273932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9150368773764572102686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 137998239399950) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 101165002522644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3557138469) (lf 16107724912) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 876579) (lf 138000521101360) (lf 876579) (lf 876579)) (node (lf 136905641238713) (lf 8781532974780047196196) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 3244301) (lf 129754720993360) (lf 1335443)) (node (lf 61026184060967) (lf 123155906297886) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 1008911876090396736) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 828743704423596040) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 3490133) (lf 11610988683) (lf 11610988683)) (node (lf 11363716799950764785684) (lf 131954818023496) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1513271053890756680) (lf 882780298318929928) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9372026984762366017710) (lf 882806691430170636) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 499755) (lf 7896107270340352737310) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 69827109511255) (lf 6494001593950499291158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875364007) (lf 1080953531370700830) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028284) (lf 9371810776238875213870) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 14497022107) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 1062968270321975332) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 972886384317087812) (lf 10000375941)) (node (lf 96218744414351) (lf 138550008840236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 9372062987713613070400) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 7231916385199915925512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171595) (lf 3473761) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 17046683732) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 6493992582353198022670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 8855446048566051340318) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440087) (lf 1062968269382451222) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1333091880531165192) (lf 1144008874291871788) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 101166210482214) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 1108015258624950352) (lf 4764917767)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (node (lf 59929625468997) (lf 9371954907919625748556) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057627309) (lf 8560172030501967134728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879440525) (lf 3244397) (lf 11879440525) (lf 11879440525)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1130512367516958732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 118756785913870) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 13691543628) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 1044926383417786406) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393833) (lf 972874287541518372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26941055082509) (lf 1116998271643877440) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311429) (lf 1144013269855010868) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463)) (node (lf 17114603713) (lf 118759605272624) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 8707908134668730171440) (lf 286731)) (node (lf 103915460010125) (lf 1080981569252753494) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 9372080996614564446262) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 138005219836022) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3375433) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 16844980251) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192090799) (lf 7305649320498383061004) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941843) (lf 3277175) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 810734799982854174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1098979474081218580) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7379517380278345973806) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130531061630828592) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 8560181053094384680996) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 872488965) (lf 3326223) (lf 129756869099628) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 139648580960286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 3424599) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025331) (lf 13690896460) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 891797947497889800) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 972885281047347212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 7896125284738862252062) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1044920335768289302) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260727) (lf 101165136740374) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1035927981061849222) (lf 1144021518340046878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 9150485876150976970798) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 129754721378412) (lf 7852597349) (lf 7852597349)) (node (lf 16980549869) (lf 8707908128071660404772) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 1044953873959944260) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 105564793733166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 9298077857433082495048) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 8560081958509419560968) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 3162467) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1130481581190922252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507192074417) (lf 738668409583337486) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18790645768) (lf 11677491246) (lf 18790645768) (lf 18790645768)) (node (lf 2056371) (lf 9372026940224896368670) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 6494001601647080685604) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1333122667527831560) (lf 864790095440904244) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1663171) (lf 8264961099116549947444) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845)) (node (lf 17114718399) (lf 972885282792177702) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 9076861061328427384936) (lf 11208302727)) (node (lf 7583834161) (lf 123157382692916) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 9298276018015710412876) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 118756383260680) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155209) (lf 3244399) (lf 1155209) (lf 1155209)) (node (lf 105015777091735) (lf 8264916051025648255006) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 138003205947404) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867123) (lf 9076861011850404134926) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1843359) (lf 688195) (lf 1843359) (lf 1843359)) (node (lf 16980091061) (lf 918828887621337132) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 1071947981182058534) (lf 15101321433) (lf 15101321433)) (node (lf 206716307144808) (lf 9002803831672416895012) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 90673421238059478307651620) (lf 1144019866924638272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026930679425286276) (lf 9298167918430513791028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 127553751547984) (lf 16577847527) (lf 16577847527)) (node (lf 16980517089) (lf 1098979475960266800) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 107764488208452) (lf 1335429)) (node (lf 8707709976289488486564) (lf 95668115193886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 9150485886046581620800) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 1130534363923857512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 131954281152576) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 9076536751577721241612) (lf 16175194287) (lf 16175194287))) (node (node (lf 10000416900) (lf 3408249) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184565) (lf 7379517371482252951582) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827027) (lf 101165002088468) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 9076861015148939018260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 810742502000967812) (lf 17047249022) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1098975076504469552) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 9076689887159191650340) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1062977067757174888) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 105564659515436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 9371909865326282195008) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 972867688592605192) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 3391835) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 136353133035596) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 118756382826504) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1044953870201847820) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 3441023) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 9298077834343338311710) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130500274499485732) (lf 8389369933) (lf 8389369933)) (node (lf 113039213253971786519593014) (lf 1098979474215436310) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 7046750245) (lf 918828892922937388) (lf 7046750245) (lf 7046750245)) (node (lf 12953559225) (lf 8855355985369596788782) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 118760544010310) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 118759604944904) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 138553498501216) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1130493675819008012) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177905) (lf 8781388847497343172622) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 8264925065921484406828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 138001058676774) (lf 17114587351) (lf 17114587351)) (node (lf 140204310192311) (lf 747687703466000420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7181033515) (lf 918834384642424867) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943860034904130) (lf 9150449850652492824628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 138001997496390) (lf 7986815079) (lf 7986815079)) (node (lf 17114833137) (lf 1071947978161913894) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 12953460911) (lf 139650057355316) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097464516) (lf 1117024657037197396) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 1071975467697684488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96766553849992) (lf 3342703) (lf 96766553849992) (lf 96766553849992)) (node (lf 135802102669463) (lf 9371720695450234617886) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007638) (lf 1130533258238197772) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305913909) (lf 738671708118220820) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 9371864818334892130348) (lf 4362592311) (lf 4362592311)) (node (lf 1843417) (lf 1130538757541249062) (lf 1843417) (lf 1843417)) (node (lf 16712130777) (lf 118759605174308) (lf 16712130777) (lf 16712130777))) (node (node (lf 97318390292645) (lf 963880277192015907) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736550504451858498) (lf 7379562420672666271798) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 138004682096720) (lf 16577781927) (lf 16577781927)) (node (lf 16712081601) (lf 8560172052492199690288) (lf 16712081601) (lf 16712081601))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1098986073566904388) (lf 1335431)) (node (lf 8707709976289488437388) (lf 109961766567966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1108015261108060268) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217674763) (lf 3244369) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412517) (lf 112163608428616) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078755400) (lf 792718755695558664) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718439) (lf 792710505600253964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 8265006123018195828766) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728715) (lf 137998642053140) (lf 1728715) (lf 1728715)) (node (lf 1135043461982748852) (lf 7305649325995941199894) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1368103) (lf 864780749256523806) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 7896071250339426730030) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990891) (lf 138001864130628) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 1071946878650286116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 1071986466035187820) (lf 9463472261)) (node (lf 97318524477583) (lf 117659287601196) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 9150666030031676768320) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 747672310303211528) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1215997189164187654) (lf 3318163) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 15033172052) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 1130531058946473992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510992432) (lf 828743704826249230) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963857191810515078) (lf 131954482479139) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 1134993975838146590) (lf 1548443) (lf 1548443)) (node (lf 138553499295948) (lf 1130511269615927332) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775538359) (lf 8560181045397803286550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3288637449) (lf 1008913530458210348) (lf 3288637449) (lf 3288637449)) (node (lf 1581241) (lf 1135002771931168814) (lf 1581241) (lf 1581241)) (node (lf 16443580645) (lf 118760409694235) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 8560081975002093977638) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 127557845188688) (lf 1543626759)) (node (lf 35737416622125) (lf 138550143057966) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 8265105227498765598796) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 1107986672530669576) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578662) (lf 139654083887216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116164759) (lf 1130500272888872972) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896947) (lf 972868788506902542) (lf 7986896947) (lf 7986896947))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 7527091331768779194412) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 91269867634726) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968232630) (lf 828759099465662500) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11745452171) (lf 963875884313002048) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 9298059832039456702516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 17114800353) (lf 9076861025044543668262) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686381) (lf 12214501430) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 9298239994716249522262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 6051171644292049518604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 135802505322663) (lf 783713202218582046) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389300) (lf 828753600833699860) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9298167914032467279916) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 1130511270421233712) (lf 827427) (lf 827427)) (node (lf 16712114409) (lf 7305793448880598712356) (lf 16712114409) (lf 16712114409))) (node (node (lf 130303739125925) (lf 112155823800387) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 9150449851752004452406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 138005219033168) (lf 7584161895) (lf 7584161895)) (node (lf 1144052860462170304) (lf 118759067615280) (lf 1144052860462170304) (lf 1144052860462170304)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 1062968271127281712) (lf 90117)) (node (lf 103915728511117) (lf 1117004870861127756) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 9371909859828724056118) (lf 14430036103) (lf 14430036103)) (node (lf 8121032777) (lf 130856380489838) (lf 8121032777) (lf 8121032777))) (node (node (lf 13490004103) (lf 3227975) (lf 13490004103) (lf 13490004103)) (node (lf 3691405331) (lf 138550679928886) (lf 3691405331) (lf 3691405331)) (node (lf 16040648847) (lf 9372081019704308629600) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 6493992581253686394892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 3162487) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 138003205963790) (lf 778267) (lf 778267)) (node (lf 136905641320629) (lf 118759605043220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3020201989) (lf 16644333688) (lf 3020201989) (lf 3020201989)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 942115) (lf 118759068229680) (lf 942115) (lf 942115)) (node (lf 16712016089) (lf 9076680879959936892964) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1597587) (lf 3162383) (lf 130854232637520) (lf 1597587)) (node (lf 61026184060943) (lf 131951999451166) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1116998268757901376) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 972858892499451912) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472331) (lf 3539285) (lf 13758472331) (lf 13758472331)) (node (lf 11363716799950764670996) (lf 136352864600136) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12396716473473078755400) (lf 882790748243132424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 101164465651724) (lf 1974385) (lf 1974385))) (node (node (lf 3691175943) (lf 3441021) (lf 3691175943) (lf 3691175943)) (node (lf 499739) (lf 8855337962174994251806) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 85222218137622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511223) (lf 828759098526138390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 819750800901554310) (lf 1080971123556745246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702576) (lf 7527172397661583638574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 16846094520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 1071975469576732708) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 131403384971431) (lf 139649520484396) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 918844280784126024) (lf 7181279307) (lf 7181279307)) (node (lf 68726792429613) (lf 7305703361494888349704) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 123159664394326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 1098963530357309448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16175194349) (lf 828752500919402510) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675913) (lf 11543273516) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 9150593953745941037086) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130531060825522212) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 1071975468637208598) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1333122667527847972) (lf 864786796906020910) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 680003) (lf 9372080992216517935150) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1062957274601717828) (lf 15906676901) (lf 15906676901)) (node (lf 17114783983) (lf 118759605190694) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 1062977069904658536) (lf 4765048839)) (node (lf 4362477613) (lf 112162266251316) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 9150666036628746534988) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 891787498379329544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171593) (lf 3309933) (lf 1171593) (lf 1171593)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 85221547048972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1071934784022380558) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579351) (lf 13690830915) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 7527172396562072010796) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1130531060959739942) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 8560081973902582349860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 59926672416805) (lf 1116998268757762112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026932878649893058) (lf 8265105214304626065460) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375)) (node (lf 16980582641) (lf 1044936280431722544) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 8781695110963702595632) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 1144031966183538774) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 7527172407557188288576) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 1062977065811017832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033287691) (lf 3457353) (lf 5033287691) (lf 5033287691)) (node (lf 12148170899) (lf 12885590080) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 698134917183275016) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 738667310071709708) (lf 16175194343) (lf 16175194343))) (node (node (lf 3556941829) (lf 3309943) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 747682760227078164) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 972885281584218132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229502117) (lf 16913031292) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 7527091332868290822190) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1062946279485440048) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 130856380727406) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 95669054717996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 8855401031261475225664) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 6493992579054663139336) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3490135) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 117661435084876) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707754992490189996044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 8265060166213724373022) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 747687708499165220) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 118759605059606) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8486322024707295297670) (lf 783720904101576748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 9298059828740921819182) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 138004548485228) (lf 7047258181) (lf 7047258181)) (node (lf 16980549853) (lf 8781695104366632828964) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 1062968272469459012) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 109962840309806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 963880277192114248) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 882806691161735176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1302671) (lf 3195235) (lf 1302671) (lf 1302671)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 698139315498287116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16175194289) (lf 972867688995258382) (lf 16175194289) (lf 16175194289))) (node (node (lf 253979) (lf 13087653934) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 9298275992726942973982) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 792724804284579878) (lf 1843423) (lf 1843423)) (node (lf 135805995245751) (lf 828753601907441700) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400875) (lf 864790088998453300) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 864790090139303988) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17114587327) (lf 972886382303821862) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 106114751783085) (lf 131953475846196) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 9372081008709192351820) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1044909887320621064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11879424137) (lf 3260783) (lf 11879424137) (lf 11879424137)) (node (lf 135802505339063) (lf 8855211861385427648542) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043081) (lf 1044920335097200652) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329415253) (lf 6493992585651732906004) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1843393) (lf 1597524) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 8265060173910305767468) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 1130534359494672422) (lf 1843423) (lf 1843423)) (node (lf 16712130805) (lf 882806693040783396) (lf 16712130805) (lf 16712130805))) (node (node (lf 90673421184014633310388236) (lf 918844280247222307) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026932878448541828) (lf 9371954894725486215220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047)) (node (lf 16980517057) (lf 1107986675215024176) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 118760410644548) (lf 1597573)) (node (lf 8707655931444491223180) (lf 98966650126366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 9298059838636526469184) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 1130538761970434152) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 136352327729216) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 1130493675550572552) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 828753600296828940) (lf 17114718443) (lf 17114718443))) (node (node (lf 12080816274) (lf 3424633) (lf 12080816274) (lf 12080816274)) (node (lf 105565532897460) (lf 7527091324072197799966) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 101165002874900) (lf 1827019) (lf 1827019)) (node (lf 1135043461982863540) (lf 6125057705276382412822) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1026919682631049378) (lf 774708756708950046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 9371765740242601426990) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1130537658700693552) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 118758262308900) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1071984267011932264) (lf 4630618117)) (node (lf 97318524510375) (lf 109962706092076) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906121) (lf 8855446067257749012544) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 8560027915313891016712) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 25840603750407) (lf 3440987) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 118757658787848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 1062968268711362572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 101166076878884) (lf 15101305037) (lf 15101305037)) (node (lf 113038991888536552793096246) (lf 972885281718435862) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3288653833) (lf 918841537910636588) (lf 3288653833) (lf 3288653833)) (node (lf 1581245) (lf 9298077843139431333934) (lf 1581245) (lf 1581245)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 828759099599880230) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1044943972181082182) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 9372081006510169096264) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 1044936277747367944) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 139653010145376) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 747682759690207244) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 9002749776382260445198) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 810742496564248620) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111)) (node (lf 135805189939383) (lf 972868789983297572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745468587) (lf 900825489529700416) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 9298023803242437673012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 118760543928347) (lf 7047274567) (lf 7047274567)) (node (lf 17114833121) (lf 1044953871946678310) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (node (lf 990904631520952460) (lf 1144050653250650196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 1098997065461956616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 7084333437505344225310) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 1071941932861472780) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329300565) (lf 972867689397911572) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 101166882185264) (lf 843877) (lf 843877)) (node (lf 16712130745) (lf 1044936279626416164) (lf 16712130745) (lf 16712130745))) (node (node (lf 97318390292621) (lf 1144024269602144328) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027664485213765386246) (lf 7896071254737473241142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 134150821412944) (lf 15503777959) (lf 15503777959)) (node (lf 16711950529) (lf 972886382974910512) (lf 16711950529) (lf 16711950529))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 118760544862278) (lf 1597575)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1130538762238869612) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1206988890263601156) (lf 3375445) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64324987297813) (lf 13422461000) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 1130500272620437512) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203773452463) (lf 972874285930905612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (node (lf 136352328261812) (lf 9150449838557864919070) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056403) (lf 118757658886164) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 738672807629848598) (lf 2023543) (lf 2023543))) (node (node (lf 3691372583) (lf 900827138461597726) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 138001998348358) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 1098968476817162276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 1099008063799459948) (lf 10000343173)) (node (lf 131403519221927) (lf 123156845821996) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 9298239982621621616704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662957) (lf 972868788104249352) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1215997190170861574) (lf 3375457) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702591025301) (lf 16107044948) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 1062934733338279944) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510795824) (lf 6051207674188580175886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963870386419851410) (lf 10940039198) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 8855401012569777553438) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 90170356006948) (lf 1826911) (lf 1826911)) (node (lf 140204444672231) (lf 118757322784790) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7046832165) (lf 1080958479508570156) (lf 7046832165) (lf 7046832165)) (node (lf 1581233) (lf 8855401021365870575662) (lf 1581233) (lf 1581233)) (node (lf 15638241477) (lf 118760410406980) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 8707655927592038826022) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 129756868477008) (lf 2617368583)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388872717) (lf 8855446073854818779212) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 3342697) (lf 11745353871) (lf 11745353871)) (node (lf 11437512784544503578646) (lf 138555109113976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 101165472776204) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 792711605111881742) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 13422362659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 137999850012710) (lf 1843297) (lf 1843297)) (node (lf 9150697582724241866934) (lf 7231916400593078714404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15772016811) (lf 963875879145463872) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 9371846808334429126708) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663)) (node (lf 17114800321) (lf 882806693846089776) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 16174817457) (lf 117659958689846) (lf 16174817457) (lf 16174817457)) (node (lf 1062970472097415308) (lf 9372026971011221946454) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 972855594232954892) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 7895990176750040891422) (lf 135802505322647) (lf 135802505322647)) (node (lf 761939) (lf 1130500273023090702) (lf 761939) (lf 761939)) (node (lf 112434676557187077582258228) (lf 828759098391920660) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9371954890327439704108) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 891809493645049904) (lf 876647) (lf 876647)) (node (lf 16712114393) (lf 882795692287361060) (lf 16712114393) (lf 16712114393))) (node (node (lf 130303739125901) (lf 112163272949836) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430052551) (lf 7896107283534492270646) (lf 14430052551) (lf 14430052551)) (node (lf 7584161893) (lf 127557845606504) (lf 7584161893) (lf 7584161893)) (node (lf 1144052860462039232) (lf 1044931877553176624) (lf 1144052860462039232) (lf 1144052860462039232)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 1071975470382039088) (lf 286725)) (node (lf 130304812916909) (lf 138551552344148) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503777927) (lf 9298167919530025418806) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 138004682965102) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13490004101) (lf 3293511) (lf 13490004101) (lf 13490004101)) (node (lf 7717969971) (lf 139650191573046) (lf 7717969971) (lf 7717969971)) (node (lf 130856783528134) (lf 9372081028500401651824) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503521126143666995246) (lf 828752500785184780) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 3211639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 1130531059349127182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 1044936278552674324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6778363941) (lf 16643981379) (lf 6778363941) (lf 6778363941)) (node (lf 12953575607) (lf 8264952088618760306734) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 138003206242352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712016057) (lf 891802891542118436) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 134152767570000) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 136350046027806) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 1135012667535818816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 828744803935240200) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3359063) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740197) (lf 138551887888456) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1130511267736879112) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1044936278015803404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 3473789) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 9150485867354883948574) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 137998776270870) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 972874286601994262) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1035927981531652258) (lf 1116999920575774750) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 175926223028272) (lf 900815588623450158) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 127555698122856) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 1098997067341004836) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 118760409792580) (lf 13221601413)) (node (lf 131404458746023) (lf 98967723868206) (lf 131404458746023) (lf 131404458746023)) (node (lf 12175328511995280900106) (lf 8265060189303468556360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792233005) (lf 792708306576998408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 1130537656016338952) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192107185) (lf 7231862345302922264590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18790662164) (lf 13087637548) (lf 18790662164) (lf 18790662164)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1062939682415673380) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 1108004265656238102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1333122666856742920) (lf 900827139535339566) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845)) (node (lf 17114783967) (lf 1044936279760633894) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1099005866923688040) (lf 9597689991)) (node (lf 7583703085) (lf 12080283700) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947140) (lf 9298239989218691383372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 972886380290555912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879440521) (lf 3162479) (lf 11879440521) (lf 11879440521)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 137998105182220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 1062968268845580302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 9298059827641410191404) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 1062940781927301158) (lf 193520556818512) (lf 193520556818512)) (node (lf 206716307161204) (lf 8707655926492527198244) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 59926672416781) (lf 1135012670153392192) (lf 59926672416781) (lf 59926672416781)) (node (lf 918844288368394372) (lf 8855446060660679245876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 14496784464) (lf 15638257863) (lf 15638257863)) (node (lf 16980582625) (lf 1062950678941237296) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 9003056039848619868208) (lf 1106053)) (node (lf 130303739076749) (lf 1144037459110920227) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1130533264412213352) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3293515) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 117660629778496) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 1130480481410842632) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114734831) (lf 972867688861040652) (lf 17114734831) (lf 17114734831))) (node (node (lf 5704687637) (lf 3342711) (lf 5704687637) (lf 5704687637)) (node (lf 136901614297269) (lf 9150395795362336374814) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 118757188567060) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125905692565637) (lf 17046986878) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1130533260654116912) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 8781541981979301953572) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 134154915610740) (lf 4630585349)) (node (lf 91277957880799342247591950) (lf 98967589650476) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668906181) (lf 9150548936441364922432) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 828752500516749320) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 3539287) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 123158993305676) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 85221278613512) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 118756651696140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 8855355976573503766558) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 1044936278686892054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3288653861) (lf 819749701120606252) (lf 3288653861) (lf 3288653861)) (node (lf 12953575601) (lf 9371846805035894243374) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 138005085356148) (lf 7852630117) (lf 7852630117)) (node (lf 16980484317) (lf 9003056033251550101540) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 7231862348606289805445) (lf 3457325) (lf 1098997069488488516) (lf 7231862348606289805445)) (node (lf 8781442908838841073806) (lf 112161863598126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 1080973869248577608) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 891813890416492552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1433743) (lf 3260771) (lf 1433743) (lf 1433743)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 698140415009931276) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177961) (lf 8560027918612425900046) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302683) (lf 12080930868) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1130500274633703462) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323415) (lf 7231871364596804927524) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455)) (node (lf 9408965512754617893054) (lf 118758396526630) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 11879702701) (lf 136351522422836) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 1117010363385823316) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 1044953869933412360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1450125) (lf 3285391) (lf 1450125) (lf 1450125)) (node (lf 101717107859607) (lf 9150359766565317345310) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 1130531059214909452) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867093) (lf 7231862348601457147924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15033958558) (lf 14362001443) (lf 15033958558) (lf 15033958558)) (node (lf 1135012671898681516) (lf 8855355984270085161004) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305049) (lf 1098969578946330662) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554793) (lf 891813892295540772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 90673421238059478307651596) (lf 918844288233209928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 9372062981116543303732) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 129752774836304) (lf 16040911015) (lf 16040911015)) (node (lf 16980385985) (lf 7305793455477668479024) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1044942878038360132) (lf 1138823)) (node (lf 8707709976289488486540) (lf 100066161770526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1130534364192292972) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 138551351017536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 747682759421771784) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 828759097855049740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 98966046916740) (lf 3449251) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 8264961087021922041886) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 138001058529300) (lf 2056415) (lf 2056415)) (node (lf 1117027414004498612) (lf 6493992586751244533782) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1026915284114751620) (lf 878297595452440606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 7527136368864564609070) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1107982275759226928) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1044925280483409956) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 1099005864776204392) (lf 4630683653)) (node (lf 131403519221931) (lf 112161729380396) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044953874296258756) (lf 9150593972437638709312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712109) (lf 6494001586253917896712) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 139651667968076) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544200348022960848916) (lf 138003205914632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722499121) (lf 9076861010750892507148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782145159) (lf 3506559) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 1080950779504394270) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 138001058660388) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 8707745990788493377558) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7046832167) (lf 963864889196724268) (lf 7046832167) (lf 7046832167)) (node (lf 12953526449) (lf 9371864819434403758126) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 107762542051396) (lf 6778560549) (lf 6778560549)) (node (lf 69826975227999) (lf 792724799251415078) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 1044953874094161990) (lf 2617319431)) (node (lf 1450033) (lf 131953073193006) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1008918473160163404) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 1062950676256882696) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 136355548954736) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130494775330652172) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 9076536752677232869390) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551816850382935736334) (lf 12886237248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 1130511269750145062) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968363734) (lf 8560036937906308562980) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11611234443) (lf 918839888039215168) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 8265042163909842763828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 118760544624710) (lf 7047274535) (lf 7047274535)) (node (lf 17114833089) (lf 1071975469710950438) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 16174686383) (lf 109963377180726) (lf 16174686383) (lf 16174686383)) (node (lf 1062962225558880396) (lf 8855446079352376918102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 1108004264716713992) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 7379481342685233922078) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 1098963530625744908) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 15033172003) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 8855446056262632734764) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 138001058758704) (lf 876645) (lf 876645)) (node (lf 136905775456441) (lf 1062950678135930916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 130304007577771) (lf 112155823800355) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 138005084799056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 16175079617) (lf 8560181059691454447664) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 14497022032) (lf 1204363)) (node (lf 26941189349391) (lf 10603888670) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 9298077853035035983936) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465800) (lf 972854494452875272) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1207006482449645572) (lf 3391829) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1513271052884082760) (lf 101165472743432) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16040911023) (lf 8560081960708442816524) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (node (lf 516157) (lf 9371810767442782191646) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 69827109511283) (lf 972867689532129302) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88859811120685952352403462) (lf 918841536971112478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702576) (lf 9150449847353957941294) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 12349300816) (lf 1925283) (lf 1925283)) (node (lf 68727329366077) (lf 1107975676206120996) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 1108015263054217324) (lf 11074084997)) (node (lf 131404458762415) (lf 131952938975276) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044953874296258696) (lf 9372026958916594040896) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 3408225) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 16643981396) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 1130533257969762312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13577312605488242360368) (lf 972859992413749262) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 963870385950048390) (lf 10603749406) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 9298122870339612098590) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 137999715794980) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 1062931982679932950) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7046733833) (lf 1116987276527599660) (lf 7046733833) (lf 7046733833)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 138003206406212) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 9002803832771928522790) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 130856380121168) (lf 4764852231)) (node (lf 4362477615) (lf 100067638165556) (lf 4362477615) (lf 4362477615)) (node (lf 51132727140365) (lf 9150593979034708475980) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091597) (lf 882780299124572168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722761) (lf 3359083) (lf 9597722761) (lf 9597722761)) (node (lf 11437512780695877238806) (lf 139654620758136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 882790748511567884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 972874286065123342) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 13422362691) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 7527136367765052981292) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 118758397141030) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 7305703376888051138596) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 8265060178308352278580) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631)) (node (lf 17114734817) (lf 891813893100847152) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 73735) (lf 3293509) (lf 73735) (lf 73735)) (node (lf 1080969475564880044) (lf 123157516910646) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040681671) (lf 9150666047623862812768) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574823) (lf 6051207673089068548108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 3195253) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 882790748645785614) (lf 1007709) (lf 1007709)) (node (lf 112434528969722038816768052) (lf 972874286467776532) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1466531) (lf 16107462768) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9150666019036560490540) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1130512369932877872) (lf 942183) (lf 942183)) (node (lf 16712114361) (lf 972885282657959972) (lf 16712114361) (lf 16712114361))) (node (node (lf 103915728511141) (lf 963882483530252364) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 8855337975369133785142) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 138004280311912) (lf 66528037642313) (lf 66528037642313)) (node (lf 1144052859925168320) (lf 1062946276331094064) (lf 1144052859925168320) (lf 1144052859925168320)))))) (node (node (node (node (node (lf 286727) (lf 3195139) (lf 1098997068146311216) (lf 286727)) (node (lf 130304007577741) (lf 139646433132611) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 138005085618292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3342663) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 109964048269376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122059348295822) (lf 9372081032898448162936) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194347) (lf 7231862344203410636812) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7084360459103108497438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 139104933028069) (lf 1062950677062189076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581)) (node (lf 16711884985) (lf 972886382169604132) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1089541) (lf 3244303) (lf 127557845844072) (lf 1089541)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1144019866924777536) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 972859992011096072) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 3408215) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740181) (lf 139651399532616) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 891787497707888648) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1062950676525318156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 9371846796239801221150) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 118757658902550) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260759) (lf 8560081966206000955414) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1035923583015338118) (lf 1144003926154002462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926223011888) (lf 8855337970971087274030) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315726437) (lf 138004280049768) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 1108004266595762212) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3506473) (lf 1044942872669454404) (lf 11074183301)) (node (lf 131403384938639) (lf 100067235512366) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 8855355999663247949896) (lf 1679563) (lf 1679563)) (node (lf 110016824881924623630630956) (lf 972874285662470152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171591) (lf 3539297) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759956) (lf 136353804124246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1130538755527983112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175194345) (lf 7305649321597894688782) (lf 16175194345) (lf 16175194345))) (node (node (lf 18790662152) (lf 11678277678) (lf 18790662152) (lf 18790662152)) (node (lf 1466523) (lf 9298239963929923944478) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130533259848810532) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421719) (lf 9076861016248450646038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1333122667527847944) (lf 1080971124630487086) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1630403) (lf 7379517383576880857140) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813)) (node (lf 17114783935) (lf 1062950678270148646) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 1108015265201700972) (lf 10134560903)) (node (lf 62126769446957) (lf 117659824472116) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871749) (lf 9372026965513663807564) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 8560181037701221892104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1450127) (lf 3211631) (lf 1450127) (lf 1450127)) (node (lf 105015777091751) (lf 7895981169550786134046) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 118757658820620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1071975468100337678) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 1335380) (lf 1581215) (lf 1581215)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 1130533259983028262) (lf 193520556802128) (lf 193520556802128)) (node (lf 206716307161192) (lf 8781442902787499622436) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 59926403915789) (lf 1144019869408149568) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 9150593965840568942644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 16846094416) (lf 15638257831) (lf 15638257831)) (node (lf 16980582593) (lf 1071957878195994672) (lf 16980582593) (lf 16980582593))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9076861030542101807152) (lf 1204357)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 8855337980866691924032) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 1071984265065775208) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3375437) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 698136016694919176) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 8560027917512914272268) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966046916740) (lf 3375481) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 9297969747952281223198) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810587) (lf 792718756500865044) (lf 1810587) (lf 1810587)) (node (lf 1135043461982863588) (lf 1044953870738718740) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 125906229436549) (lf 17046683715) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130534360165761072) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 9002902910864219226148) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 135254427238518) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502109321) (lf 9298122889031309770816) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 738665111048454152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 131955086458956) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 137997836746760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856716849) (lf 1062926485121794060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488007) (lf 3408255) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 9150503881753393463326) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 792723704772952100) (lf 8389369941) (lf 8389369941)) (node (lf 113039213253971786519593046) (lf 1062950677196406806) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 2617548809) (lf 864785697394393132) (lf 2617548809) (lf 2617548809)) (node (lf 1581247) (lf 8265060175009817395246) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 891820483057057819) (lf 7315693637) (lf 7315693637)) (node (lf 16980484285) (lf 9076843009546522525732) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1105927) (lf 3359023) (lf 9076861041537218084932) (lf 1105927)) (node (lf 8781505959783715651726) (lf 11677630510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 9298239987019668127816) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 101164197216264) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 738675560435449868) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 8707601871202370748430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 12080144436) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 7527055302971760164908) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 101166211096614) (lf 1827031) (lf 1827031)) (node (lf 140204310323383) (lf 7305658340891777351716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3154468875) (lf 864791188510081078) (lf 3154468875) (lf 3154468875)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 108862053679174) (lf 7449944167) (lf 7449944167)) (node (lf 17114833145) (lf 1044926379995037734) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 1144031961552699476) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1062968268442927112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1450121) (lf 3309935) (lf 1450121) (lf 1450121)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1062934733606715404) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727597867061) (lf 7305649324896429572116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1130537658029604902) (lf 1843421) (lf 1843421)) (node (lf 16712130793) (lf 101166076264484) (lf 16712130793) (lf 16712130793))) (node (node (lf 90673421238059478307602444) (lf 109964249694280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687899719) (lf 9372080995515052818484) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 138004547862608) (lf 16577781959) (lf 16577781959)) (node (lf 16712081633) (lf 972885283463266352) (lf 16712081633) (lf 16712081633))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1062957276547874884) (lf 1204359)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 918839882737614912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621465828) (lf 1130537662727225452) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7305703363693911605260) (lf 16040943791) (lf 16040943791))) (node (node (lf 12080816260) (lf 3539321) (lf 12080816260) (lf 12080816260)) (node (lf 136351858475188) (lf 7896071241543333707806) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 85222083919892) (lf 1826971) (lf 1826971)) (node (lf 1135041812513980596) (lf 7231862349700968775702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1026919682161262724) (lf 878301993499017246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325151) (lf 864786791604420654) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 1130538758212337712) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 1062939679261327396) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1108013064030961768) (lf 4630814725)) (node (lf 105015240155303) (lf 11543412780) (lf 105015240155303) (lf 105015240155303)) (node (lf 972888033719779464) (lf 9371954901322555981888) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792478797) (lf 828753600028393480) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215988393071165446) (lf 3539291) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101716973625493) (lf 14362001492) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 1044920334828765192) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129454063665) (lf 6051198666989325418510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819742003734659206) (lf 3539327) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 1116979577060229150) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 882795697320525860) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538391) (lf 972886381230080022) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7046750217) (lf 1008900885470511148) (lf 7046750217) (lf 7046750217)) (node (lf 12953526449) (lf 963865983540953134) (lf 12953526449) (lf 12953526449)) (node (lf 15906709733) (lf 138001863278660) (lf 15906709733) (lf 15906709733)) (node (lf 69826975227967) (lf 972874287675736102) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 9076861042636729712710) (lf 4764803079)) (node (lf 3288719405) (lf 136351119769646) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 1135019264605585484) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 1071957875511640072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 11437260579116744491030) (lf 138554572243056) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 792718755963994124) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 747675608838094862) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 9297969755648862617644) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1130512369261789222) (lf 1826975) (lf 1826975)) (node (lf 9372063017957968363702) (lf 8781397866791225835556) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15772000427) (lf 105558753960000) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 8855337974269622157364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 138003206422598) (lf 7986864231) (lf 7986864231)) (node (lf 17114800369) (lf 8707908129171172032550) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 12953460909) (lf 112162400469046) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472097464460) (lf 9150593984532266614870) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 7527055295275178770462) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 747682759824424974) (lf 136354476007624) (lf 136354476007624)) (node (lf 112434676557187077582389332) (lf 6494001592850987663380) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 9150593961442522431532) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 882802294390292528) (lf 942181) (lf 942181)) (node (lf 136905775325369) (lf 1098979475154960420) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95119232770189) (lf 112161125466188) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 8855301946572114755638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 135250333057104) (lf 1908841) (lf 1908841)) (node (lf 1144052860462170336) (lf 8707755012281399296048) (lf 1144052860462170336) (lf 1144052860462170336))))) (node (node (node (node (lf 1335435) (lf 3195149) (lf 127555697705040) (lf 1335435)) (node (lf 26941189316623) (lf 117658348077086) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101532530700077023300) (lf 9371864829330008408128) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1117024664621449416) (lf 972855593964519432) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887797121270128132100) (lf 3424597) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716799950764785700) (lf 123158724870216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1513271053890756684) (lf 138001058430984) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17114718383) (lf 9076590794773249785868) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 7527172388865490616350) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 792718756635082774) (lf 2056395) (lf 2056395)) (node (lf 69827109511271) (lf 8560027923010472411158) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 100617059360903) (lf 963877533244899358) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 9298023799943902789678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 16845832272) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 1044953871812460580) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 891820483728162884) (lf 13221568645)) (node (lf 131403519221903) (lf 136350985551916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044953874296242312) (lf 9298276011418640646208) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 828759097586614280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3440993) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 16912449620) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1071941932593037320) (lf 1761367) (lf 1761367)) (node (lf 13577312604388730732592) (lf 6125057700878335901710) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963870386419851398) (lf 13087522846) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 9371909846634584522782) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 138003206144036) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 1044953870872936470) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7046832137) (lf 1135001675037114412) (lf 7046832137) (lf 7046832137)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 882806693175001126) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 134154915053648) (lf 2617434119)) (node (lf 7583703087) (lf 105565196386356) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162573) (lf 9298167931624653324364) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 972885280778911752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171597) (lf 3195245) (lf 1171597) (lf 1171597)) (node (lf 11437512784544503480342) (lf 139654889193596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 1130511268005314572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 972885281181564942) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 13423370312) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 8265006130714777223212) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 138003206160422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 792723699739787300) (lf 2039929) (lf 2039929))) (node (node (lf 1417261) (lf 1080969474624847936) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 8855355988668131672116) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 1130534361642156102) (lf 6912794663) (lf 6912794663)) (node (lf 17114734785) (lf 101166881570864) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 9298240000213807661152) (lf 13624729743) (lf 13624729743)) (node (lf 62129856897071) (lf 972859992279531532) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8855220868584682405918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1130511268139532302) (lf 761883) (lf 761883)) (node (lf 112434676557187076642734132) (lf 8560081965106489327636) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 96767425773616) (lf 843811) (lf 843811)) (node (lf 136905641238745) (lf 8560172045895129923620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318390243469) (lf 1008918473160097827) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 8265060179407863906358) (lf 13490512007) (lf 13490512007)) (node (lf 8121098345) (lf 129756868862060) (lf 8121098345) (lf 8121098345)) (node (lf 1144050660901912768) (lf 1071953475720052784) (lf 1144050660901912768) (lf 1144050660901912768)))))))
set_option maxRecDepth 524288 in
private def p36281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec7cd8f1b1f3a3dec36b8053077a46dc0d38f51036646fe3698f5ea36f1a8c10d86911f3245e631085d70d0a239c478891b10ca232c41485850013002405c917890ff46a47c280571f2e3dbc8db8f5103663d7c43f807f23063e4c7cb85e11f32177c0b883bf059e1f244408885123622e443b8841033a089c76491bd1ef60f5423180e11d1546f621691bb8da6187238ac2bb0e2921fe7cb91b71ea206cc7af8f931f2e46dc43f8f50a37322043e4487fa326015c1df80ed1d1646e42dd8f7b08c60f5443f8874a3731b4c30b51b780ae0efc0bc85e721d606a40d38f1b05de0b9c7ce91731102246c43b8f93077e464c0a18ef1236e3dec8c8c5bb232146de69e8d3b07aa11442318e8b0082045c0889091003a02b28dac0b9011203b474551b38b6e185a8d8cf9909063b228d7c2ef035146b61de802d07ad46ae0b38318a3531e147b751a78b6e46928c8c3c5232146963668616a3471b6c8d0c7a90e1d467e7bd919d8b76186a8cdc5bb07d146660ed8350a32301248c851978bce43aa8cac1790351464e013802d1ef60f142dd9191885a0fa28c7c041220d080e2b884f083e7080c0f98350a31b15c427b518b8ae213d28c4c3d7230f42ec4404115801a005c15d8114a30b003400b8110a3070ed418c5147a28e21d28c0c5e90f8645048bfc5990d4145f688888d2a2f71664387511b90ca221c1fa43f3877e0fca272c3c7084a446a271c4e30a2213928bcc0cd1d9145de27b83fb09e145d62e2911ca10f0f1484351738bb613041fb517180ce021a183c5ef00d6101a182c305067a0c1a8b7c5b90efe186a8b6c5b90f02186a8b5c0590112002a8b4c70f051a19d28b3c03d22cb01ac0435163907e45864838826a2bf134c20350b9801e003409b42cd801a04e2164c2cd066a0b225abc54f07f61372482c07721711cbe2c2872f1196246c482413f86b20d541ab8b56827704fc00b813a8e6317442d486d70c0a234c48c89030e6145760bb804303211c661ba854121fd1c4e22384868ceb1c642c587128ce319d42c48670a2b72494426c8f91099309637786f1184921fe48c887f0f9145660e6822ea2af1b6c388515585d60b941a85153871a0bfa8a8c5a10049453e07d8138a29b161c2c486a0a297407c81186a520414216117878f210945262e090aca28f246443f83f4a28b03ec08a475d8f2a1e4c3fd47598eb2164c3ae41ab8be206aa87dc38721f5450e16d893110bb245442e51418bd21f0c3ab513f8f2a429289ec3c50b920faa47ec91b11f944ee0bd81d5004944e63e186a0a26f00642d147c98bbe0fd61df83f4847b08f43e486a0a26b0efc03183f691ff23b447f513385120d42898c049022144be0bc85ed0b4544b62a58486a25717b403481a6a253444444a51279b261d846cb51258ec237e2891c1d304914486259911f9246227e48a889ea23b0f14217911b807e0fa288cc5a30f2e1b7c291483b8bc2185a0c3c16f1076061a48fc373073d204e48f8813222f22f42b0491392461d9440ac81512254456295879ea2270ef41ea43f1877e0fc2888c91910fd443e287852108e51e863c687a08f3f1e343cf510d8f1a0d743d046dd8f2e1b72885c3bd0b56105c1ea510983ea0d4236ec6dd0a45441e07d8110a1ff43fc2b0510582960dec08f81589a130dcc68447b98f1e1c843dc510386be19143d251018ac643fe1d190fd9186231443750fb83a609ac12750f9898e22a441a41138226003c08b50f782ee00f42e382b9032d20260058809100d43d62b187bf21e741dc45d482b922a20aa878c3950f9943be2dd83e2a1db16f430c50eb82f20bb40d450e982f2179c0d350e78b72185a872c29106a1438e14483009a130d641d147cd8f2a1f32480c3c502ee012c01248e592322392407c80f1201341e6848d070a4543862e4804b07cd437e45c887c81fb03f41a8409582a2025286ec23704660d4286dc5332193111c2394831a19220c286cc677049d206e418881b1176158a86bc5c30cdd43561dc8f22a1a71e540d585ed0be21f32868c5f10351433e0bc81aaa19b040409b50cb81b6093a864c92d1175431e0e9824ea18b42d42b150c382f217cc0d550c190f242fe483882091c3241c47050bd8db61c3a42cc53308e5206640c8858a177246c43b50b98be606a285bc8e1120e21e2452c92d1149212e490884aa16b41fc45e48ab918a22aa454c815115120ee43e88b9107542ce1b190a2a0e716148398874a16321dc48d88d4a15f1bbc1ae87a2a15b189433650ab91ee1aea854c857122a248a495c1d30495187e2c387568c3b18742c3861e91ef24ac49688f2902f205c47b50a7a0ee2472852c17b02fa0d42851c1d3042942863c9836b0cd21ec284fc5ff0d79427684583a0a137422c1cf509986ce083a5b2c35906ae2d9242ac92110a9425e1e483cb0a454256152908c91eb23d435f50938c7e07b2848c2892119423e1ac8aa4a11b074c1b38350a11741fc434508986e60dc45c450878b8a0fa2464c3a7074921c640c8870900b20144648584a10b42043df5083845e4206499885191f22142427c92d109d23d647a907f9242247a83ec86720f724b44185079926a20de4628836a0ef24b4495507586ce0842839c9191191159e1d183a7925624b443343a5874e0c741d245658ace13e42b2507186e20e92837c44d0909) (ReplayFast.packedGroup 6 0x92029c05500a605e47a8490980121d847cd82bb07720c6a029c05500a63d4478d887f85da241243ece2f037e002241ec5f1235d0b8e34f90f080133e547b787851f2a0b8c204861d237e0b8c20480091c5e20f40358f9523ee3bc48db8f7b077a179443e91f3010d00260048f9505c6102443f48f180ea457a240c4810a45239e1e3807509b6101a004c0091ea1232e342858511ce246c46540099ede3e543c289091c5e3dbc7ca883d0bca0b8c204916d1f3601dc0bc81a905de3e7436b81a70436474c30e861b23a23dec35186910b6e0ef47cc8f970bae188434288e711e2246c43288cb10521614003800892133dbc7ca8785107a01dc7ca85e51ede43ac78d805305c610248b68f9b02f206a41778f9d0dae069c10d91b70c3a186c8e88f7b0d461a442db83bd1f3245e47cb48eb921223b447548e98a7e43d241ecf95235220f40278f85077e3e548cd8e2f00ce01a40328f1b1ea23b240b885df11d217842f18f991f3a089c26082d523f123a617184091f2a3dbc30e88e91ebe47d413d91c291d3466c7178f9505c63e14204861b0b6e3e5c30e883d00ca3b240348f5100ce3c6c02791d5043e177c0b883bf23f623a4478890710ca220c41f882907f2067409380baa3eb3e1441e919b1c5e01a47a885df02e20194764804f05c610247ca861d0d461b243678f991f2e089c31091f5033947ee31086a90d09466e41e800d00363e1417184091f2a103c8cd8f7a91bf246c46f483d9f2a46a441e51f9a3f20672246c4470a451226244851309191bf62d884b10df920f67c2883d1edd46ee7bd91a1807e021a41ed1a1107946c605c88239232208a8d0cf9505c610248dd519f920e23a241ec3bf05c610247ca8f5f233e47dc0438ef1004e00fc01c8f7b1d1621f42e685e70bc2178c7a88f991f3a088441e91a11e3546ae0f285af08c6471a8d0d1ab059e46c241ec171077e018407a82d5033a20f448d880722d6475a43ec2e308123e5430e86a30c3616942db8f9703ca118c8d0887d1172238c324862123a9467e7178f95233e179c7a881b31ebd467e7178f9505c61024207919ea3f3210c432888707f147de01d8086a3eb1a14421886511e146862dd8f7b0b4a468401a83d882bf057c09c51f380723a2a8f8c0cd034d217e496885f066121de204808685c73e5417188771ede1e140358e2f00ee3d447c9842710ff06cc8dd8f5e90ef0b8c7ca8f851ede21dc3c280ef1f2601a47a880651d923d7c10f804f0bbe05c4219887f033a47be16791ed87720c6288ed11d1ef521de7ca8f6f0f0a21da8f3c0ed042d21de43b8f92a327164430b48779f2a38bc8c982e31ede479c7a88f8523da06cc7af806d1d92013c00683b506360c6414482cf220e177c0b883bf1de247bc0ce883d1086246c4328877110e1cd47cc85e10d92185c2d285bb1ef646841eb51ef8436089c7cc85e10d92185c13e85b906ce0b2a8f6ce2f23ce01e47a881b301ce3d7a8f5c6db0ea946862dd85b923423dea8f3d1e71c5d47a68ef8734a3cf01cc78d800d002e050c8f2c1111de121062db86250d8219ba410c57307e90b8e1718e2f1f2a21048d48820a3c705e448251b182e203a40718e8b1d92022410f805b033a458e8b180b8a3131d1418248218bca10ac7b7916d236e187430d8f9b1ef61a8c2d285b7077a3e5c0438027007600e47788e8b0962118c1eb887d10f222e448388e3104246240f2911aa313192404f8621011246c2420cf952352210288dc0ef1ebd21067c282e31c5e3e547b7918910823c6c8cb8f51010e177c0318171235603bc07182cf1ebe3b2410f911a908321048c4c4331f25210603083bf010e0044013803f007600e47bd8ef11d1603d407780e31ebe3b244208f510bce06a430d916d05de16947cd8f9d096246248b951aba35642e2420c5df00c605c41df8089043e45ac408880d100e219445c891b110e210441283f7033a049c05a43e9878a0fa243fc5df00c60efc43f8842a3c30fd48efc0b923bb458444151db8bc6185a8ecc5190a261372344c6170b46076c344824ea3af038c76451b990ee246c03191b8a3ab1b1c7cc51d38bce4676218919ca3a317948db8f7b0b5e469c7cb51cf85660c6a8e6c2f10631472e15982a706a14726223848aa38f188432450738c4241ca8e1c2cf0631457e2f283c7084e457a8e0c23921d146f62b88436a34312c47cd51839f321cd62ec83f485c73e5417191a90e6a3d440d98f5f2306469c2c98f9303663d7c8c186cf0c3a16942168f7b0b6246847cd511b833a446c42151839f2e16bc7bd91bd1f251cd62d285e70c2e186c39a8f7b0b5e1b347cb4735885a3e4a17cc7350b450bd617a82f906a144262b8880090ff219444383f7097e13ca171c2e31f290f56211861885c746a443f85b705c617948d242e390fe47047c291a70b22179c7a88f9303663d7c7b791830d9e18742168f7b232605c47ce85db00ae0efc2db8d3d1a760b3c8e1821b071a067441e88431236219443b888707aa45cc2288f1b0cde0b8c1029108a38b246c4658584a38734f469d83b704fa0c6c10281f505120d441c885710ffd47062db85e30c2e1b3c7af81b31ede3d44177919490ff46a443f480f901e21f2481c919120521fe43f8f92a36f1794211919c90ff21fc2f283c71f2e109c203861b0c3a45bc26984d10b1e)) (q (ReplayFast.packedGroup 6 0x150c3dc4155829605520adc14b02b51e9e3c687a687a30ef41e843d3877a0f4a1ecc3bd07b105760a5815c82b3052c0ac41578296055a0cec17103390fde1df83f68f771e3c3dd47c18f1e1f023dec78f0f7922ce3c690ae8f471e343d143f9877e0fe23d2c78d0f491efe3c787be90e71dac87a483990e620e2430c8c510c1228646288c2912723144504865918a224a417c8c5105d2046432881090532194414444591721112406c8b91019221645c8884911723e4445484591f2211242bc91510ad214e490885290172484405489192422242311c92d0c45218e496886290b724b442d428791da0a1a44cc9071131207e48d881e90072464401462391ba188a2c2c8d10b0922c64678584915f23342c24505916e1412446c8b30a09218e457850490c322d4282485391621412222c88d08890cc6431833090172184198428790a60a1a005c80b0015200e401800a901b203400548119022002a764c5990cd91cd602e8734860f0f1c1834e8b82f244aa3e4c0630f9138be1e290ee9a7b01cc8754d3b8bce43b2082c14f02091b963cb86e483bb05ec0ee41a782f2069a0d2c1790349065e0bb8196832705dc0c9419582ee06520d1c17903450f961e283e487d70f141f5462f8f3218ba203c3c7080d0a560be8294895f0f2c257419182ee06420b2c14d02c91ec63c987b087cf0f141f343e3878a0f8a413c073104d0b8e2aa82e291cf17bc4734c3580e6465a486c06f2381242e03b90c292130f1487049058a6e42820d4c05d00c63afa029c345067e0c02004c05300123e140d4805d23ad23be0128595034d201e0bc813b0192068a004c00911de21fc7b742af904621d205ec0bd004908661578350801300247b7421384260cdc10c45838a16122a18bc6910da9002602988ef00d205e478d8009236a3e742e88f93121206a418b83c70be6241421481a7059e47dc0438407043603347788027007e00e425f8ec901ea3dec7458089077a02e4412882912362194403890d22d6160c30187329213014c477806902f23c6c03080591f0a3b242f991f091df014c7a880ef1ebd236e35286048b031414198911d11690eae01f8425010d0c5e02981a91ede0c5c3af842923190c5e00491af00a600240d483171f3a1744214806b1ea205e42f981a7010e086c01c80cd1d163b2404480b91052219446d8c34862f10a41e384d1060d06a6029911b001224247ce81a911dd0aa6312866a835316048848f6f00a600243b08f9b00ce1d7c69e8d3b02f20bb418c8317034606a41d583b1055217b471749099ede002402991b511df06d47a84581a2120024301805322363c6c4848ef11f263dbc07a91090ebe00247c285d3077e014c69e8d3b23063d4448591b51f2e22044428f9d123622e43b0880711de3e6c1dc917506363dec15a8035048a3e6407180e91d923a2c8b582230b021a12484d1a312123d448c1c1b5001124268848f6f0ebe014c8da89091f39442602980ef22123d7e00481b51ebd42461c69090a21300247c280531ea201a48848409081a46ea88ec8c510c509160348179225617b41218245230544267a880091f0a174c7b7890b110a22e446c8f93186b3d44029807b0012447430287871f2e3d7c0e083b7108a23e443688c10aca0e942b88c349f2f1e1c351805300d205e40048d3d1a761acc3568f971f3244ac2f68243048a06a4170835107621ebc884490b80a646d47ce806902f200247c285d3077e0fdc8b984bf1e360bb40d481a30bda242c7cc51b580d220f2421c865108546be0da91a39ebe03bc029518383520b841a8511d80a600242d285ab223945e62238476a2bf17a48bc50f1807e10bc8b850d18c4a41ba717c35104821222485c21b0276054c0648ec90e6a220c8b080ba90fb1544878482782f20bf486847158ef613c203fc51909cd014e7178f6f00fe015c0298f8480ff38bc0048f6f10fa3d7c69d8d3d036e3d4403f80770be6470c43f8f1b0286468a03fc07f1f25045610d80b880ff38bc0048f6f22be3bc47c285d3077e105403f84bf07ee221445c890b036e3d4443e8f5f076a46fc7ce91830e2a04547cd86d70e660b3c3c383188e2b457c7788e2f001221f47af8f850ba60efc20a807f097e0fdc4418907104e221445c890b01ce3b2438a821b23691c5671780091ede06dc7a8887d1ebe0ed48df8f9d230605e40d381a30b26161c16787330dae3e6c3c38714a3073dbc3af8908a2bf38bc00481b71ea205e47b7887d1ebe46bc8c18f1a80ff00247178f85082a06dc7a881791ede21f47af807f05da01cc0d1915f1106241c413887d1ebe002471781b71ea201cc0bc8f6f05da068c11c8ec923cb086c09d8153017501fe03f800d002e3c6c8d791e4a37f0bbc3bb831880ff3c6c7c980091c5e06dc7a88d3b1a7a21f47af8f6f235e3bc47c283bf082a20f47ce91731102246c03f85f70982201c8df84390092045c8e185ed23ab039c24451d3823602da8e8c4470909470e0bc81a9034e0b8486e41178566045a8dfc9f109de039c07681691d923a2c590811b22d546be0a18e2e907b05e441e518b8f0e462a8d4c8bd113b248444e43d7877a0f5a8d1cef123370acc089518385da01cc87581a30bda08e424451798f861d520d5c07302f20bf40d5515f8476460a87ac5bf23453e562e983f490ff05e443f405581a6) (q (ReplayFast.packedGroup 6 0x1a447680b5010e009c01f80390bce069c10d849f007613d47c9857f8bce3df47b891b522da3bcc7d38fa5098212c462544f580b23de47448eef1eda0224748916d01723e3c41284b10b6242ec1ec449f9e323c5c73e805d0112116c0d4d163017102d608e806911da017c4088009035201640438027007e00e401d80b5093e462c7be8f9f0ba60fd444090bb038a3a3224fcf731d0a451c7b543f39ec63d6c8a38e82816b01647c48f791d123bbc1de81c508b6022407a887510f2208c40190bf13e2027c09080b501de095c7ae41c580663bd20d4c06911da021c01f8039232d047608e80ef1d82127c8b58ec71d7e204475d805f00121f24441889901d239e40e281a9093a0b3c092826909ea059c60641c588a2116c48d8ec4823b127c2fb805f102201ec00480ef0bba0efc02e895b1e263d240748e8101120714423882f17f602dc412916111060fd41f9857f023a2024017814897f7022402e83bf023604844f883f31102220c4049161113200cc05c8f4d04be43ac48d495b8bba017400483bf1022017c24f80ef22d605c42ef87c91102220c44388991086256c074911b023e046c244819d0bc2087c0588e83101200cc7ad85bb1236186422886a309392c862d883d692b71f24441916100ba3c5410f80b9011220fe0748e7c8bbb127c8b58f4f01de3d7410f88111e320164004805f1eda03a474480891d2202e44118895093a1a8c3c2861c8ad303a474444f589ea2c8408f8bfa89eb04940908b10893f03bc8d7918b1ec20fe67cf81b51ea50c1e2ab838f02c9017e004830700be3afc03488ed234220fa02fc811060e3aec2ee800900be15a48b58ec7107e177c2dd891b08a2256c3c491eb09ea187476a855b0d4613041fc9129093d256e1838ec28ad342bc8b29092860f17747c9830700d223b42ee800912b600fc277856907c90c1e2ee8f93060d24662ef821f1231002e00580b89d23114422d8f79123700fc2dd83e6860f0c1c2ee881100123a4402c8f831f22430c07480ef123642847cd8089043e06d405c916111060fe42608faf0eee13ca7c8c5d50bbe3e227c1cf4f08223d522b4c5690e25246e74784111d110c1e408800900d60c1c46e90d3080e173448d8059010e00fc01c8f9d21ea02247c8822723e23ebc20b8f829f233eac20b8f80923746848d545dd8012246c2ee8eca9237246c01f8ef180d2021a2eec009123620447b891d71de23c742dd805901de03a47b08e8d011247ac2ee8f531f4e177c10f84c1017247741fc45dd8b7647ac02c8f4f043e17747c891f185aa24628f5c5e30eea186a2eec5cd0bba186c3ba8f90a3af246c8b2c03f22c93c7e7898f1f036a3c528e0c6c70c2946fe2f1876d23d546ee1478104a35f3dcc7a581b51eb1310e2588c428017458400551ab9e3e105c78b51a38066174c77a918707ed451e0198ef50ba6451a8cbce7d1e3e3c6478b85d300ba00cc8a38ef4a307226443c491b923601ac46e8f7d082e3e7a48ac915093945d62e09178a2d701ac46e512b8ab205927abc44b01293a4678f84111e312046004806722e2003c013803f007220447ab8139027a054c167912b01de3a4473c8ec51d82116c0d48c351d8506a60d48ebf0f92177c44188871132210c24e825f03393a4602e911b22d6209c2f381a7043602ec41291612176220c1fa85730bb63e0c748917388b6444a8b5c05d1d023d348848089016e458e41291612176220c410c821222544ae8b8800f00ce04e440888dd02d244aa89ec6c10c3144ae2778f869eaf019c40888dd22e200fc0048f93123520fe763840b1d8920467ab800922e2003c01f8039107e009c03388111d9a3b1c73c8ec508b63bd443a8879222222643e4849d1d7e447635b86ab1d8224b4768481180ce45c4007813d0272054c7ab8009007e00e441f803b004e1224077911d104e0bb42f681a704363db402e88110176174c8b0888307e944767cd805d22363a047a68f5501123bd415780b6a23701743e4888322c202dc05d8089043e3a0a7cdcf891e9e06d47ae4f57801245c4007803f007220fc03388ed21a604e409e838f0aae03bc2458251088e3d5c7668ebf036a3b027abcf9b22123d5c7a4822317453e6e88d81b5043e3dfc7cd8e8ea2373d9c7ad8e83044e3e6e22d8ba2907f019c84990f512b6022420388ed0b9a3e7402d8139027a054c16780ef016e3e6c8b0821f107e0672884ce8108b63d32881cf6b08b63a124adc95b1f12105c7bc50f59d1e105c74350efa0f60562875c45109394386227848aa1a717ac20350c39ee610447b650af9d9a104476350a19eba10447b150939d9a105c7624f9d9eaa105c7a64f9b9ec6105c7ad4f99a25212827cbc6b70d5e3eaa7c9c5710f0613d27c2c5b70c293bd622d910a92b710442058f7e90230efc7668faf1d1e3bd402e85db011200bc1fa8883110e458405b8153027203cc4ad88109ef717041f34f6f805e20227afc5110a32121a7a8c38d06013c6e2dd83e89de33e1c2088f9e925b08ec490c5ed034d246e7c3840b1ef9234628388d09233458c0ce49159eba1adc7c449078a961c4a47cc2cf027523b62f9840691bb179420348d18a16121a403c073100d233e025913c8e631d8439848cd82f2434a462c35f2125230e35491aa91730efc8b948b78ec2409a11ec6cb047922d63c691028f73) (ReplayFast.packedGroup 6 0x200e0df90690b7a30d40cb8f47056e08260a18f1080b70ac4104404f81d24184077900f1d6a419c81e805b007e10bc043804f00d601a403290571fb23ba40da808920d224643c491ee80b703bc8078eb51d163d1c82783bd0066116c76680e31dd2022402c880300d601a482b8fd90816016a401ce8b1e8e3ad4077900f23ee021c788803d01ea3ec40b781e11006207404f4ecda0ce03bc8078409085210cc82b906900c21adc38a4e8b9d6a419c077900f21e2413c745840908664184834845b038a1adc48d4ecb91321272745c0ef201e45c401e8e8b1f613b162e381969d8700f40434ebf86ce428a748c0a9055d21de01e88769d1f16f40ca4e8b837606b48348fd91cf330d481e42098412064269cc5e1238123e62f385bd11cb46540d3819721220652370c5c9032d176e19f82148af317240ca457583fe06522b4c03d032111ee2a791c888eb153c26e43f3a182027a157c4750a1611ea122c5f3019a069a0d4c6610da9045e12385ed219d045607d80bd229d03ce123892081770e3c181405f895a1b84082402f805e017c765409d82a605b202fc02f00be10bc76284331d9a002405d840900d203a473c845b038a21e444c911d093900be05d802f00d203a42f381a70436017c21884330812002404e805d1efa3a34044845b006606a204ec02f00be17dc2b4402f8176017c204809d07da017415791b501d200bc7d78e8f0bb602241fa888322c202e410d8e8b091100be004809d00ba017c20485d307ea44444698883233e22648b08881055e02ec03480e907da3a4475f842f232e0454250855b11ca0fcc01780f30c0900be2e980e90aea15e42d588f91a7234dc0178f81048a00ec08b411581d203bc08a4ebf80ba10242e983f51106458407480ef1ec23a340448ec301723e8c10d8e8a822b1adc48a8e831d16022408a483f8c5220fa157c00911ca017c204809d1d7e10bc7678f7f00ba0abc76880e91d1d3b46019845b0e2920862b0885311791c5624e8897112a42ec8888820855f0024472805f081202ec034809d1d7e10bc7678f631efe01747cb85ed0ae203a40d38e8f04360224019845b01720abc88985b10e2a3eb2767c05d0ba60fd444188991d9e127407491029d9f1adc7ac4ec788de0faa75fcebf1f3d3b0e02e87350446477a75fc09d00be017405d80690812174c1fa888322c23afc2f680e9034e086c05c80891d093afe1f68488922b1adc3558f6691cb02741f680bb00d224b4244457385120b0a24fc5f1034d027605d805f0812002404e8429093e15a40748e89038a116c43c8899122a01a449680eb1f1a3a24355819c813b3e1c02f80090176027403480e90be621fc0d3821b093e15a47468f1d0112071402c91b110e902767b680bb23c601a42f981a7071a086c02f8425078e03bc0bc840900120214074809d1a8635047bf8f631d1e00cc22d8c4b1f5215cc23e82430d2e1a7c3488095004a0a3c1a883b30f5e1ff42ad90db093619ac44b85a52176444a2b9cfab1f2e127444b88952176239488985750ae61a1204ec05f0812002404e86b71ed6440c73e8e84813b3d6c7418089038a00cc22d809c83b7076c2d14ebb8a2214642454eb791aa1812748c2ed23ca068a743d12907e93a0628b8521090d23e61118684910f164433543b18aae059215ac2b507620c6a421c62d107f023c0ee45698ad23e242198f868ad310a42158f9e833b071422d891a817702ec75f800900be03bc2b48ec71d82102441f81b51d9a10c476287c91106226424e845b033920fe35b86b50d5e3b347678ed113e21e1476145699d8210ac0da8ecc833b03a473c40bb81de017c20480090ad2017405d8f491ea610cc2178f551e9a174c35b85ab07ea220c888889911a61284302855b01e71d7c27840bb8ad2017402f84090f92221c42185df01e6087c0ce888322c202ec08f856900ba017c20487c9110e210c2ef80f3043e220c8b080b9011223e441f420381d23a0a079c56901de017c20480f31e2a080c2188f5b01d21f24440817100ba0efc88d8e83011200cc08d88088407017c20485690f92221c421888322c2177c02e80ef0406087c05d819d11f2047c78f420381de3d641018f6081e71f24440817100ba0efc03380e922363a0c0a98089229e04e477580f31edd23e647c80ba8ad303bc02f8409001215a47a48f4f085610947aa80e91e9a1adc8848e811cfb12748c181c4989716bc044803303ca027c86091128ad3002402f80ef18963e6c2188f791eba10242b4805b843e016c73e4c4b881210ac21280e9189606d410f805b1efe3a3c73ec0890066116c05c88251046207c44a809f04ca1272625cf5b1d06116c04480331ec6071404ec879217e0272606c15317f7156c0b648f982a623e40ce49f18bc216dc3608616805f42ec02e83bf1dda3a1c07a8089005e20224adc4592215246e8c1849c893f246c214849e92373e1c2128f7c908f1f24894849a905f16e42f1876d0c2d204622384708bbb0e441a842038f0e080a017c1c5005e3bb22bfc77d063513d62d386b10c09127e2178f78823b1b6c3b5915e816b14cc238405f8012204402f811d00d223b405a8ebb1d8e01840438027007e00e401d8ec51cf23adc22d849f1d9a179c2bf916f1d863b4c8da85b109623b541ec91871171127e0309146816b0024408805f023a)))) (q (q (ReplayFast.packedGroup 6 0x1bd43d3911f23d7129c25b42518d3e0936128833f049947a6066869104ea093a45ac529218a22d28f2c65d08e1477638d8300a3af014c12548578dde0d7c31f87a11246249442b884d2205474e1d387bca39f17c40d251c38a5622ca8e0c4ab020946c62018712a35701bc0d151a1839a066c115519fa3c612228cbc89f12454646340918b8706151c3df517f8bfe1da248bc9170ed145ce40b86be85470d6c0c082a2a2d7113c04a51638b8606528a9c59322fd451e29887a4a23b1d9478b87bca1b302bc86c511b863e0b5a884c5c3032508a60cd8228a20709940c081e9065e0a7a87ac6810f7543c60e6891d124a213c4268817045607a40d886b8a1d7239c24450dd8a4e1572866c1930b8e170c3d84eef8a7e3bba861c5311169430619382a0a15f1a44066848aa15719dc3df49179032245a44fc89f096d42a622780c1012942860cf9152a127196c32785a29f27150c7c9506d86ee1ef2835c35d0dea1e8a834ced5098d415e0529056a0cf074c13680cd0d3e0e5412750618d021efa82bc0a10049413e14482c6a07b144c23b445388a612ca807c5c107d13f6684d87a29f731c6c08c83049f63151c7794ee98a5e1d9477487a29f5f0e7c7d6d08b0f49219643284649edb0d747b687a29f57217441a4fa78bda06927d2d0770f7d3e8e0d78fb89f3b067c06282489f37228c40c82a29f2f21c448b4f938e421ef27c7c5ff1f1d3e4610785c3032d23d647a879e9f1f097c7f14f8d8802168a16cc19b05b13e2603780249f07198405482149f0342ac3df4f7fa2b607a27bcc3830f7a3dbe83c815a9edb42a41504f6ba0fe22ca7a7c2cb1e9b0d141084f478a5e1bb43d14f1d8c8a2b5a78cc7651e2f20544984f13913e12ca788c72d0f793bd609282da9de70df4777c7230f793bb62f381a49dd320544914ed5915624d2432c865124d3b4e49188150ed13b3e0248f7a9d6b011c0c84e8b810239b273cc1190e360c0a73bc5bd03252c862de889b807a06522c0c42b22d50f562dd83d4809f16e402744bb90c6226c25d43b5894e160208bc06f022d013e2f086c70ef2185a015c4b1164100a60158029009e39dc0798fd9035e0ed47d840f380de03ca1dac029009e39dc0db81b3207a41a480785bd076900ae015903c9c37010c0ca481d8b7a20ea104c867074500ae104906900563f6402781b71ced08260278e7700563f6410481af1f61082601485bd0412403c1dac6c9103908260278e77005606cc7ec402b809e39dc1da9069207a30d47a38209076a41a481e802b201e013c73b890d03723ec2486c0471219386602180f0903b1e1441d43f38b92012c47243b5809e39dc01581bf201d0b9e02283e483e717141f5405b83ba0d42015c0290bda3ba40278e771c36386411d81a7034a0054006802b0d9241a40de903d1f620b9c1708ecf06a207c431681dc805700a411d85ed034e01dc82b81a5009e39dc70d8e19076a162435083911cf241a402d85bd0b763ec4827802b207a0b841db827d03be07cc8308eb508b602241f9881c9cf300a411d85ed034e00340d2804f1cee386c70c81bd207a3ec417083b71d9e246413e43b5805208ec2f681a7001a06940278e771c3638641da9069037a40f47d882e705c23a2a1dac029076a20ea02dc04f1cee1024207805b0c31133e02382c11d8913362e4804b07d1120626784cd0a4511fe23f8480921b16f4478c2b7032d22062da9112903b16d48b94803851243321e9c4490c5d0ea614483028567011478d405b8b76413a014d06b009e39dc014805b20d20acc1d48eb500862072159c2b320790ed6833878920790ea602d9069009e39dc1d4900f036606e47ec903d1f6230d402382091e8d0ea602d9069004e00340278e7707523f640d78fb1207a012c023904f1e22200c82b906108b61f24440906721760ed43c483d3063612c415c906c901317943c484270c35200e0278e7702863d1c47890668753179c0278e771c36386473c8f47028640f4788906723860ed43c491ce80b700340278e77036e06fc0de8fd9207a403c7d8804b008e010c8278f111d6a106c02d905700ae0ea47a382ed0346086c11c8ee9011247a21d4c04f028639da02dc04f1cee40f40db8fd910fe050c7a34029a0d6016c75a83a900510ace0278e7720ce1e24159880320ad0ea602780811ced0ace0278e77236e413c20c90608053013c73b80291c36386403e8ed320d20ea47d8816f035e06e47ec900f207a179c4868c351dd23d1c04481431e22419c8c883b50f12413c18d83bd0566470c03b90570e6a2204441880922c2474a1d4c04f1cee386c70c85bd032e06541b38ed51e8e3bb47ec81b3207a403c0f883a89ddb01cc47c43a99daa3d1c70d8e19054a0d441d482e920ce1e2418c4ed5809e39dc0a1903d056e3c42769c04f1cee00a470d8e19036e06fc0de8fd9207a403c7d88ed300ee01cc03790571e8e3ba40a180890e6a3c4444082b7103e06440ef809a9da73b3c8e18587032e065415281f121ba0d4417381a29d9f07f415881909d9b17cc0d34e8b832e0654158891983e20d4202dc04f1cee016c40ecfb1037203b480748038826418202dc04f1cee40f402d8fd9036e06cc807906903fe3a3a02dc04f1cee386c70c805b1006403a02dc05b03fe06548ae85870b120a948e190dd002a06940ee82e706a1) (ReplayFast.packedGroup 6 0xce428783c50b1a166c6bb8473038a116c43d88ff0d121a8c337866b041e1e6c3d48d91078a35dc2d5858d032e17fc14b8a030df21dc436b8d948d13071443c889908b6105c24e418f8a42053c2878151031e1a2401283c51afe11cc66b83c51aee116c4b246899b060ce41a58177041e16740c780270b6e1484287868908e61b343374689885a0fa20c7cd8316a632640c78d7719ae009c29085171afe106434484271af6015c66585e10909332e2db8ed10d461e0c30b4689804e16dc34485210a2e32ee2f085e509092d4e013818f1b0610cc6bb85b719ae35fc887845b16a635ec2058a9896a720246b94b4f8b2219ca4d8c62508e619ba0c7c0270b6e012c01f8d2f031e3262344c6cd0c31063e0d78d731a96179c6c1842d0f12186a013c9b1004e063c6bb804b007e34bc64c8d83037a06bc6c38d731a9616ec21687890bce186a23cc1431a3d063e0138cd71b1626c419c834b042a148428783cd08c611e434481e71a5e360c0238d0f031e064c2e38d9109622aa20c7c03d1932011c19c8347031e2d4c20d840f1b0e35ec2f28809169e0b1a5a9ca99008e343c01e8c99029e05340a18d1f1ae642e409c830b09d205b25a7c40922de360a344c50f0a420f3423c802719ae362c23183390696085451a4027804e0ce41a5821513622d3c6e18689197600f4683850f0a4211e46778ded08b628d2344c02706720d2c10a89b10022004c34481bf1c151a260dc8d450b7a14841a583410366064c6b28da90bce069c6b491950b460c3431780f30d112d3e025803f1a8a06e465d402793620ce41a58215169e342c0138ccb0a1e00fc290847916a60794907803f1b75332e19c834b042a26c45a78d0b19962d4a04fc089013d332e0f2833906960854290850f08ee32b422f8a34804f0ce41a5821513622d3c6858b5303ca009c290850f199611dc65686b508be2db40788cdd1a92328c6718b63090632a420886c7196d338e21681bb196d33760f2845f0d6a16bc66e8409243533765b18483081632a2665cb530a42143c01f8479007e07946718a3496a7322c01f803d0076341c66781bb19d617845a98ce7086645ba5a9cccb199e337419c834716a5486e48d91129a17342c5a7921f037e33ac2f08ceb136200440098339069608541a081b30372334c667921b19b6069c8ca85bd032616641868688a43f06cc0798cd29adb120c0784d0b8a42143c23b8d0b03ca0ce41a58215146a117c0df8de89a17487c03d921703ca26c419c834b042a14840a7850f02a2240402385bd08f2488490581b31aa6342c6b6846309622da2910c1b31a9d487e90f8b4e9897118c625521f81e6487603d80f09ad30d1c28e883d1ad1486e1a3851d199e33ac66d85bd0bce20f490d48e391c6437c889521b8b4635a690586e4969f0d2c1a08b4f19eb03341274b5399ea0b2c258829b16a535266a4804b007e32426a4cca3007a34da679c2ed21712d3e6798b4f1a9235a2707c54123e935a66489217037e069c2f38d409a932d3c6799217037206ec0d385e7196d3336665814319992d3e6798b4f199e06ec0d68ceb21d2334a5a7c50f0a4226c401f847906720d2c10a8cf31a92341c01f86a91ad234dc2318b4f16da088490e8d2a9ad300fc0dd81ad146a118c6df90e91aa535266a481bb035a35a2679c33906960854290814f0a1e054448084792436371c679846303ca28d26b4cd6921d2383a90dc50f0a4205440a7890108f226c401e802706720d2c10a921b191606cc66981a70bce06fc675521b8d52079490d84630b5e230c5a78b6d11c6088486f9113243a325420c8d58a43b069c2f386d4a437328c0d98d53034e179c0df8dbea4231344181520f88c628d2477c17911dd341e683920f19dd341e0f081e51a8933de67b8223043e35a267bc5210a2e143c28e8cf70442341a4d8c33906960854290850f2422362c66b921b08ee34bc0f389b108be35fa90dc339069608549095219878e121a909c14f02a24862908d21306720d2c10a92110a42143c23b921b19a606b40da8ccf1d1e33aa90dc14f02a207944d88ce308be24046ac81ad001148660ca81770b1a00924d9c375074126c60a78151136226cc0124ce399c6117c22c8cdc99c7338c2318db4a42f485c0d681b91929485e69581b31921485690a81bb036a34aa90acd41035a3582909c33906960854908814f02a23594909802502ee06b46a2521386720d2c10a8cef0a42143c1e284791b8648549098d44a42b16340ca52118a42053c287815102f200941e2858d08f248446779215032a351290ac3c51b86484e0f089b308b637b2908c50f0a420f1423c92110a1e14841e2847903c626cc9098cdd08b2338a909c3c5242548462c683c5242207944d9921388c6117c6da5211832a333a907c1e3199d4836090815687e717cc03b83f2a4170ae40c952098c9a19642d152078a5642743d2520586e20b5c1d0885d10d518ae3cc862b0a45480e0bd8179049148060958131004947fe0ec824e8caf0f141e484708c97195c32585a2a3fb1c1438685a2a3f714fc77790f30ac130c629e853f18613bbe1be8eeea3f3146428984e0a3eb056c0f7c8310ac107ae0f7832103d547ce83b907b0706462c0ad8677015e123a03fc54f00fe123a1c4c389072e1ffa8f8d0471cd6103c82951ef818e100c244511f8a5e)) (q (ReplayFast.packedGroup 6 0x32546698d7e9acb1b3c6b2877f2325325664a8c9c9aff14846b08d49001a145c68b4d618df2328c64e8ca30df234cc66985210a2e35846bf8427090d34ce6998c9c99fb328c290851719fa3242695c52119a6122a648cd2b192232da407c75106111bf640786fc9a67353c0d78d329ac336940de8d329a5734ac6b081af1a8134ae0db81bd1a5532566d281b71a9d324664a81b1192135fe36785e719dd35de2e1820d032935b63ba91da9acb1b3c2db866e9ab304441654ca381de328c6a9c0e9004d328e290851700ca328a6a4c20122c5351601d81109a6f053c0a8817900ee0092691cda91bfe1be60a686f89a2f24b42454d0b815e121a67ec06f19f9334e11c806f125a334a67ec077090d33de03982ed034533ae2a3815a99bb460c8894cdb808e484a669c5210a2e33342424cc38c0a42c40e24c8f991e330c013807119b9333e83e83a0999b01dc7664c8f991e330e29085170d8a009c6618ca301e1330e36280c7004d32a66548d4b037e3582654c1b3036e361a651c06b090d323e290851709152d4e2a38fb120f24412404c0c701e11c0600c801b0bc21e020cec027033a031c64745b18b6e178489e419d815e03c20c7c6250bda0d041a385b71a8a27c489787390605009e0138809198606740c787011bd1063e2d8880902f2328c0ce8db5198617b4013814f0a2e14740a89195031e170c01e8197004a0f1c6e78d9d107a34f487b82b7061a37dc69184e71be6345c2608761096231b20c7c19d031e06ec004419d8b6220240bc8ca3199e32a40ce8411082e36c20cecca9199e202466185ed034e086c66686770b6205e46518199033a36c467e85d316a506760a8814f101205e40ce8025031e333c35b8cc3199a148428785b1194611cc013845b0d8628020cec18f199e1adc01388090b6205e46518cc30e0206746664ca9831e333c35b8027101216c40bc8ca319861c04666814f02a20f1c012803d19a606760ce803d1951334e20b8ca8999f009c40485210a1e16c40bc8ca308e6330c38080f3031e33341a5814f067205446df845b1d020f1c012803d041e35040f08a348e0303cc29085170e0133364048cc3004e148428b80f3199a33ac380c701090d33360c78809198603cc2d881790a42053c28b8151199a00f490c8024999b06ec6674cc390120d2c1a08d0b19b932a66df81bb1a6d322e1e384849203043488f480990120ce41a58901041e16c40c78027191633dc90a85210a2e16dc420910f09ca121a645c341069609244a385b11916328e0a78151078a00fc0124c8b831e0d2c19c8901041e009c29085170a1e11cc90a8841091526c6348824a920316c4290814f0a2e05440bb803d004a0f1c243880981c616c62d88cad1012063c2908517090a121c0d980f31ab116c6013818f136220246a485210696053c19c851702a216c42288c8b090a121c420820f120203cc651845b0366354a651c1b30372334c6678cdb121a30d46664c8b8b6211440c789b11012352401385210696053c19c851702a2322c22d8ca31202083c6b245b1804e063c4d888091a9216dc290814f0a2e143c0a88d6d191632a46bb8c91120211cc65180330816337431286c10cd6121c3d48cc30b62444c43a91110f9203cc64a4d7b819a03c26bbcd6d1012148428b848506720d2c0bf820f031e009c4d888091a9216dc36085e11082443c30c842d196535b60c789b11012352401381b31aed33f66e38d6d19f935de2908517090a121c4f880f30f0a353a6b6c0f31aa535a6357849c9acb21042424d4999d632dc6f48dd91a92104c290814f0a1e05440dc8d41120211cc21c8a989a93053c0a8845b1b7e2404671c1b91a8120260c789b119c632dc0a8814f078e20240bc8025037235040238d1d1a92050c6944d4990fe3692671c809004e338c380c5b7078e189489786c10be6148428783470a3a478c1ea89f10e7211cc37287010cd535160bc87809a173b34122824e9a0f05340b64cf38a8e3de2671c8090a2e1484122848a901333cc67180270b6e32744048cb28f0316dc1a3851d0c4a27c42d187810eea1b92679c02719c616dc0c781b31a9e20246ae4cef8b6e1862671c9b1031e32dc0d98d6099af06e469949b19362053c0a88cd71202338c20d841d1b69338e65684171945335e0c781bf0d1126c60c781bf136132fe2cc86729363335c65f818f0d5a26c46518c8b033a32b266ec5210a2e121266bc0270d8626c46518c8b0bee063c290850f195a11cc35b845b188e35b421c4b53811201748f049b1831e053c0a889010d1306ec64844798c4a44ba0c7c18f1b0e335c0a68689136235ec2e98479193200fc01e8d771a5e10340d88d731a9635fc8da81c519e6365443a8d1f2222018426083f688f306f40db8d2f1ae6352c0238d0f029a33cc23c49b18d12063c6c389b1193206f466e8d2f008e343a4d8cb530d12063c6c380270a420d2c19c85170682143c01f803d041e34bc0d88d4b0be6069c06691e91362122a66ec1b71ae6352c43f8478999706241074b538d12063c6c380270b82170c2df8d2f1aee364419c8347037a326401d8d0f059612c414d8a64940706f46b988f11a5d1a263448d828b3f053c0a8859f22a11a260c78d87029e0544344802502ee05e469781b11a951be62b883b902d91a266bf818f1b0e335c01385210696) (q (ReplayFast.packedGroup 6 0x3b42917cfb31dda3f8a916d1b7055d48ae0cd8bc0a4531c6c7685227815e4722912cdff126d488e1fd84889a970cf41a28d4aa44341e40ac4e799ae639e40ac521f8aae1a4406d91c8a43705f476350d9a3164364675501188c6404281ec507207944f634f913ca42f1e640eb8350a42b0d9c0c5870b0589484e33b80af08f5483e168822aa41b19dc36a4e0b8c7e07340f440d783161c2c16440bd81ae02f206cce0b1001015606c805481ab053c145908c819f03540674ee98dda3ba26f9c5131be5482e0cd8a52a40f1b5c3b086fca3c3085c368820ea3b701cc0d351d38e1e0b1a85bd0b70c9124661ba89191a55469e1ba8ccf1a5546961b9837515f923361b383450556083a0d5c1ab119a01bc67151a389d636fa08bc117119a01cc0b25193824a05126ecc6671bb1460e0cd8fb2a2eb0d1419b82c4819f033c012516f8a5e1e928b1c28d0dc91bf637e802a93730b141638047032926de4db89b90b45454631f8b6aa28f14c4556513d872a3b440e980db1ac2209c129487d8e7a21f289bc44d0c5d3b1e14580248e9f1d3c763512b8a32121288fc44908960772887c045087d076e85281db06a12c561ba837116292e361b98b8ca21b046487cc19905b92e361b88b8ca1d70e5486350b1851a0d4284dc58b0b0e1d6a84acdcf059541ae1a890a503ae168a645c3c919153d361b38f4ca0c301cc466502f8316084a816cccf2209246683e839c854b0d9c15289189f63007409e4f8980d2068a7c1c1d306ce050484a820e9f030cbc1154091812207727bcc18904253d361088f11854a0d42768c559072e1f3234dc69b0b453b3615282169d8f1d242d143d383ae0f4a705c73f05c5380e1b8909c9bff21c41d04df7871e0d426f9c1d70c5d15d602185749bdb18f48a34de98cee08aa6ecc3db0b9537562d1873903420c026e7c345042d1d0e15582168e731ce43a185a29b8f1a1c34585a281770a2405d4dc38a9e122a6dfc3fb09c536ee2058ed091d31e3c4744db586b2481a25bc527096d36c620891a29b530e048304d4f888e353a46dc5cf11b524061ae89009b4b1514906479184f23e0a122c0770489057e036815e856b1df415a46238f22188a143c175050d11161e084449ae7151c6b94d6d86fa35b26d0c54b239136762999178910300dc4404d958b8e482a1eac52f20d500d62f283d4805700d40154d9180ce453a45cc5bd032d018603088b89b17426c8864d87a05e1d848164d618aae35826c1c5c513e534de1e38d368af3012c2bc48ed80ee23b26bfc38320f641dc2a38d7302b21c6c08c84e09aef14a424a85629ae70e0c3de4d6d8a863c426b2c54306ee1c848e983a49ac30e4c06d81649abb14fc2b04d4fa2ea11ca6a5c28b011935062aa839701961f348758ce299cf33a46738522860f04cc1834d2fa1f20562168d0770f7e1eec28182d110bd34ae2a2812102b134a622385370cd211da693c5611a3f43cc3de4d1d86ee1a041308f809a3743f42b1408d8496093c0468f889a2f0d9c7a682c49a1f0d647a3481b8092403a39dc81b02b50be639d82f899c70e5c8954cd7807a3522235c46708d6148a16fc5bf08f10b7616f832705b927ce02483ea91b7169c46d4781829e05443c04689a1761a224e2c9c50d3e27ca654cdd51b76102c6f24ca3815219aa64ec01b226d326606f8486991f037c0134a03819a09223c0c17700860092380c5c1008a3b1a28ec3470a3a1ea437246898b56444a0ced0c50f49050669181410d9e067465487010df2009c03b86cf033a1c0437c8027195201bc34447018e02361c0de8d2e8e0306fc6714689833a148428b8701091d06763678ca3033a326465b86f90d111c063678ca90bda1c0469e8781037e06e46948d410b861be4013800d032e0adc0a18d1c8f031b3c68f8d87037a34bc2e186f9004e003450181431a1d1c066d281bf1ae51b3e36786f9004e328c0ce87010f0201bc07847018e0216dc36786f9191e35b2380cc9d19461b3c37c819d004e01cc3c08701004e01d4290851700da123a65dc30d0275327629085171976064c2db86cf0df2009c00681970036328c0ce817706960d041a3851d0606469c3c0806f034a093c31285a3192b1c0c37247819a9e06cc6b946f9808635da367cca3031e179c367819319391b3e651818f0d9e34bc66b85e7032716dc0c946cf8bce16dc0dc8d7303271e148d2418fa42e352c69781af1931050669181410a2e063c2f286f90cee1484242418f831e064c6518d330d9e16dc67e4193831e1b3c2db8d490402011c0218cd3032632543c08cfd8f0a185a3c0c6cf0b6e1e020c9c5b70402352466980430d9e064c3c0c591221e19ba0c9c5b70402064c6a48cd300861b3c30b8709221e19c237cc18f19461be44f887810f0a34ca3c0c5e10c4a1b3c2db8339068e05dc6a48201008e004c0c9866d0f0247f4163418f99fa063c37cc6f91c05063e2f3892d0476006c039818f034933f628b86771a55334e0258d48992b328c19c83471a660b1c1008e768283348c37c8ca3028232cc6fd81b71ab905066918cd3192a1be46a48047194605046598d270286346a669cca30a42145c6488cd319fa345a0a0c14f0a2e14740a68073104e0bb443f84dd028132566d086f99946148419c850f068e1be46b085c31a92080402380430096064c23982c71aca) (ReplayFast.packedGroup 6 0x99477553858af244248ae82aea707068434e824ca70304849668d2aa14f36a48538deca5670df49598acea6ff429c3d2537d84b6294a9bdc35105c2092216dc37b05b542b62db90ac8e23171c38853798b8e1c5a7c0c4830869057608c815c85b3066c7c082d8a6ef159c6b65375a116247a78bcf170ecd39ae0d88e6a86530e341944b7583022dd2150c35505414dce0998d60a6e30d541d1536f86b21e929b6c7370952137288cc5ef223147ae08691eaa567496c39182db906a217414082daa2a30e0c9594c5fa0fe37b214cc84b10160a640f44c5b98b6317c5bc864118fd316e62d863d22a1316e62d8b74a6d70dac1a853698b8619aa9b3c6530cca1d3a9b2c5550b461d3c34c87cca62f0e0c98b45838a0e160a980c37726014d8e25686e4a40b0a0490253618726036c901535f8f2e0a4c1a8535d8bfa0f3c20f535ba0f641dc86c4f6d8dea14bc0868f6ca6b30d549a9535787f610f29aac35d1bd9450e0929142a66b4cd4433535386ee0e829a8c86720ee3e4a9a7c37106ee301a9a6c4470476122a886cd61221a4c12926c39124994d2e37882a0a69317942d142318dce08c29a3c5370cba45e29a2c1990455450e1be872d228635b29a1c37507394d0610785c326614cfe0cf8248a67b0bcc124533b851e0d4299cc1d32146084402188b8a66f1a7c8755335a0f633aa999c1bd1fc54cc601e8196865341ec83b8e79068a436214fc10d157108c60bf829e845b08c4194822ca65f16f410950d987064362996d1cf1f4e1f32370c04b0dc14cae2dc8710a653085410880431d891bfe0dd81b91ca51bee0218041058515de37f85770df545ae2ab916b212e009234dc35703d11a5634a869aa64f0d5c0f6532586d24aec3d85323a20e4bca990c369002647f498fc2c7008e0b1298ec54707060562675c38319d54c6e01f82aea63339e443353118bfe4c447a35317874241f492d53158d224722989ced105e2338a988c6ed1da5316e3228c5a898f13ec263530f8ab2036c986c4470d3e122a985c5bd0b720b22984c3fb24af153c92b530581b64c12983c677015e0932982c6910499467e8cf824ca60716fc3364c2197ea308461b5301a44a1efa97fc1d922d54bf60bd8179049542860cf90a100da093296fc05525bd4bee40b86b8a5f315443e64e959fca3d640f38e94a5ef3eac16b4f6fa3160e0c2a38f6ea5eb06f471f52f385864b240ca52f185121c2c3818dd4a3331e648cc52ef8f860d441218300a5db150c3df52eb8d2e1a742d152e981f60b1a169d077252a1e3c1bd814b20f641dc67582d3015e217c0e5824ea5cf04bc0948024a5cb01cc12452e3858e4b861628047220d4b7e12691ff033e0092169c37d0a8e35cc1698158a1631e5c85852dd8082010c16452db849e092496cc5ed23294b5e1cb85590f9a136e67184db09114b563748804a5a7111c346848a9deb1c9477a52d18956148a967c357074537a60cc8de8a59b20d441581449f1b122c244844d1f19497e1c7925e9843308461485430e5a35b4253812520d1386e9648e1b058506ae37381aa9cf3151c1c18e78a59724747a34e79a0f641dc73c52c98586171c16352c78e36139a962c28925870e3c18052c1889a122a94dc0750279456e223848b0d0e4a6a3d3d15b0f4d37de1448df6a57f41ec6d252bd858a0d440bf81cb03d14aee16285c313714ae61af8f46a56f03fc08852b58a6e19743d8401d803a0442959cf93126a20dc695520f8702213c90752b186ee0e8a957c55302c94ab639f8302a1071a041c090831b51220622c8880a55717f435f52a98e161c0c6e352a78aae4722049c51f0126113402d529b89161a2c2d192090b8a11c2942c5e1250934be25385451a5d3e8e349929a9c6b38d47b18fa31c9138d671a81b7037a3d22952c345055a0842951c1a31f653d363c983671e9a084428782b90f6143d61bc90f49c6b38ac0d88e34a54304646b0527786ce062493b529f8bda1a8294ec5ff1fc54a6e34c91fca533179c30b5297837e06cc7e252958cee462a949c3fd09114a4625487370e06458a947d093251b44dc2d1528b8d3e094a910c3830a8e48848c54e63881a398a934c38324d1396614482fe9c4b396471282d51c6d4a263638488a50f20ec30b92858bc61f32941c3fb2503153c24252398a9e48e293fc111058548de33b9236a4fb15141c18d6d024e488293dc3811f2549e6155835080cf019c09e52778072083a93ac9f108691f0638d87c0a4e719dc8c58935106e496a934c1d3049224ac057867724d233aa938c18b1a2d49be0349194a4db41e46d4526b820e0b2a934d0792315499e2a18da8a4cb09bc931c1d3248d49861c9908ca48f0e4c923525f8e8a04cc18142db823e0b6a92ec54f07221d44925525b8a8e441292cc07300fd495e7af84dea4ab242c8d58488a4870a2490a90910f2e490a929c3710741045e2ac8397022d494614580fb058548ae9158c04a49f0d643d1524d8ea21f32925c68d0f9949260e983690cbe09bc3d882b90421491e34890caa48b0d5c51d52278cee489a87ac72321e9490e1449091071a1e646ea462f8a4218ba920c3671b9e0b0a91fc613087948f63308212a4770ff421b5239a256137a91bc71b0f9948d622686930c5d48be0cd922ea4670fec21b52318f56425c8fe41ab82fe0b1208bc1ab022e))))) (q (q (q (ReplayFast.packedGroup 6 0x32729f5d3f3091250a48cf4015802a003405651378e164b7200fc6d50ef21dbc306860709123aec07883c727d6458c96e8337015a44dc00f85a2a85718bc32f86d4a8530a24126838d1a6e42348ff80aca84f4a340494e459c8a06bc7da4eaf8a9e17942f18eae8567111c32e916b0a6e45e436a82b3088e1b542168427257e11c2725cfbf0366392aa12c53f0a8214f459f54238a2a121aa10d17709ee10e44678d839b060b0aa0fc28906060474163541d86ea34aaa0dc073229d505e47684889be728bc7798a3e8c5f0d9c36692890b063aec9f993f5078e1794a0b87fb1be64e9c1a5862ea82f18343b78779282d4fce28a851f091537ce36385830bca1b341e393f31be64e9a26fc54f09bd4aa61b393f525523fd2a0cc075080d20c64188562a7c317cc2d1517b8b82233c1f5917b27c14a360be928ca7d71dbc3bc916327d5502e6e18406a51b0d14146928c9f9f06f40d78fce9feb0d9c9fa8d17058e062ca054ff19fe2103c7fa53e9a7d23f822e5c70b0b95505e8b1928ea12b42541f245cb8316172a947c5a303ae4a3a9f8c2211db14f8e9f893e2a7e7197c1b386d30bca122c9fa850b089a48c29f1ce5f27e639b2724d3e31cda06d471d4e43a5ce0ec2720ce491c82103472154158b0e101aa09c3690f61347e68f85629f4b3e9445d5411889e121aa07c33d06660b12a06cfa7034e0e3c09783b0a8170a346e3523186d248c43d851018a7e0ddc88054098aca501e87e83a4a80706b40dc8e38a7eb05dc9fa53bf9c6a0ac46c48c9b036e35325c4c37711d12c969df8d749623500c5c4939d164a2c448fd8b26a80b145428f8484a80714ac552540182ee05ec8f053ff9ea63f829fec41b208937de0a68df6a7f713340ff82aea7f302ac84a82aea77f327c0df8da6a39b47349df53f7a7323f340d98e68a7e34fc4824840f20a93c367348f3b02863c329fac17b04214fce2068e64a7e3105420d904097e314a42938c16975330445f891fb18292e265d48b8923f62eb2502c52b0a4e2812958c35925614fbe2e18672a7db133415753eb8c0e18343bc86cd137205f41a2928ca45b430c52c512b888e11dc91692bea0d746ac24f83a89d5f44ac2734e7583c607847574ae7a61641aa260c4e31cde389c73a8e6509822b9a9f4ce51037e409a9f3d3cd0da945ee2df917b0ce54f962dc85bd0589346e29f8d1aa7c706cc0df8fd2a7c3012416453df86ae28fa9eec3771fb14f6e1d2886f114215849ecc53d15953d163928f44a7af224c43753d18a52149c5545095809642529e5c72314f54f2651291fb1429349e29f8d2707020df452351f58a8247d41bd837f17254a961b392a493f714a429389faa77314a48fd53a786d247f43d852bf8a0e4e9a94bc53f1a4d41ae0ca906aa39b4a5c8e681b51c6d473694b8e52a2d714dc238516982224bca65fc58b197d3d4e7a98e3b035a38c27a9c1b903663d4a84dcfb71ec206bc723506ba5e645a41644c038a82383c2b0838306f622ec95f8c02967b0dfc7884b29867a0b2a573cae7167a19145945011814e00925a7c5c3113507be2c38b4e82af15040f7815690e70d9c83547c789521d1c27045398d1a155429c93cb23911d6e2958527157d1d2680890208a7314e43468d41279114e634693cb0ab61f4429c87df0fae1d24369827504f21d6c2aa848b089a113c0ee848907fe45dc1fd8521191603bc21f816d19c603b43e3909b027a003c1f547c799c61e5409487c707d6163c8b547c780220f7c3a747498ab61a349e587df0e921d6e768816c8e931a3424487d70fbe1f442aa8c8b09161484226844f25260ffc1fd91770e9210ac36a80850f2a1f1c43993d102da338c8e6910705911d26078816d072e3b4467191cd231e1d243ad86db03ee0b223a4c2890e92474c9dc83670c1e443c05653d5819605b29e9d05120b210547344d839b060b129e8c1770b863b1c33953cf84ba38d27a7c3671e9d07de2d08043015a00941b381f726bd3b1e1b381f903123b1a9e6c5c107c52b8e0658bfa95c32b8457153cb81964f262ad87df02d92bce7078af2a78f0d5c1ac8a40906320c40ac4f118a8207bc0ac42b185623c422eec795051217729e2d3c5278e06c40de8e36a78f38b40db8f4aa78b3dcc7e281af1ca54f0e9e193c5036206f471d53c59c6206dc7a953c39f3e39b40d78fd2a12b0d9c022804921294f061a2833705954efe7d98e3f036e3f8a916d22d0da94ef62038593095d4eee3769114a773168c387817705914ede036806f1cb14ed624888b4a76714ac9274c1d8a5614a460e53b1a14a3b1e7638350a75f422c1d24fd58446087c7ea53ad8df64b748b485bf0b721b52802c22720094eae2c985870e1d4ea60cd8fc0a74f142c2424fd986b23f629d2cfc31ca206dc81353999ff2391c20c8fee95e74e64571caf304ae2b8a9d1c35707414276687835921394e8683f90c2a73f3a6c0f38f60a73b0dfc707539b8a5614a42938c56a7334e5c570c25d04c62b829cbc54106ea47d28e9c2c70db6474a9cacf251c8e050c77e52c9914215928e9d2c923a53ec600a8fb0a1b341dc83d81d304da0e3486c52ab89264aaa2b3c3770ace3e4a9c9c5671b514e461bb837516894e3e1bf8d2aa713095c9c444c7898e22ca9c6d2fb12654e2e0cc9268a343099434091a0a713073411553878302) (ReplayFast.packedGroup 6 0x4fcc92a93c30ab605b40a6939b056205848fc80a70ac214fc9ed8c30814f231c43883a50cb22a340928a72811f024c00f855b03ee029c065808f061a1e1c3c2859f0d861be4244919f0c9f33349e1459f803e023c3c28787061a0c5c36a82c19f4e0b02260c37d170d0b0672490011c8e06dc7db408f814e032c2ab855b012607dc00f85390ff61d741b482c1071e37dc1d8808f05da4c140ee884325810b060498319003d029e2ad816d01270ee400f4023829e4d7a00fc0230d86007c13c855b014e1fac0fb80a50126006c00b81111fe9029e00f827900461b0c29c855b014e07dc3fd80a50126006c00b81112551024e00f827900461b1c34586910125029e00f827900461b1c34586910ab61fc405380a9014a024c06383af239a005c363868b0d220d9c66691db1f4e0b0492b8111283d0b0614483672841029e05380f08047007c13c80230ab614e43f5942b01be07da011c01f0ab609e401181f70a720b0406f862e8583007c2ad8279004607dc05285390ff650a42ad81f701be156c0fb848927d62bca0fbd3d501e1008e0fb80df0fe2007c13c859f0d9a44ac9cd8367042a0d141d7821303ee031c06690e9015e059c29c864f05820f240118c8b250614ec09c85611cb222ec6019077134a265c77989a88583167c304939b003e062413c83670d9a4fd441f81f70182031c06680af02ce1fc429c8025251e0b048718e590db64ba2160c4ad0582458c38d8d2723ea1302160c4ad0582041408c81570981193e9cd90e9107e186c2f18301107e186c260815718060464757459f83ee037c00f82790daa18c40a081a90182031c066836728020ebc2cf91cd06ce33340d388ef20d650142ca8ec724a1167e00f82790fe20d9c2ad818923c20d148ba94212756069c9ff41f789120f1c00f827927e603c41d780a50142193c36a85e506ce4fd441f928f015243ec3f8855b199a45dc30d83ff0b3e07dc4fbcf53213520fe2dc92708c9f0d9c318864f0cb607ec0a08c9c80f3149c3b8401f8ab601e49ea801f0ab601e436586910d161b1c0b6940d23991dc629f8fa50ac10ace269941880f3007c36586910d8e2bcc03c80a781e6473203cc01f0d221b2c0788843075e059c1b086c311a20acc05180a70e26195c28a85170a9e0d449d882891f4e04ec03c42b3803e1a4436580f10d161b1c00a8093834e473200ec01d0159007e00f82750da61b4413d82550a72039c07682b30fc6024a237d4070ac1024e244855b22ee024a159c55b091233341e383ed0b0645e49f9816d0aae122c226844f03ba11bc1fd83ff056610fc2bc93c48567156c3fd8771258a4e6c4fb836f05664f1c41f49f7829a4e6c1d88119027a003c9d883530cb2200c41fd0ff0a7e4f62401c37706e60dc45c94659a73630c42b088bb20ee22945398a8d1ada13142538c2688df156c0b68489199a4e942ad87fb0ee213bc269830707620dbc237464d8a7e4ed2237d39b08de4f1c1d090ff10de14fc4508aa70aca124455a446fa73611bc45e85610aca14fc60a446fa85e29cc60980811c490ace9cd8c310ac222ec45e9077285e2a5c5398d6d185d024e66693a4803f0acc049855b08de007a307c377274511be1e3816d0aae032c078848b286a113400892dd23fa1ea42f286d4803f024c2ad801f02da0f9e2ab80cb2391007e2ad80930a721fec00f816d0aae032c24580f1089a50d489b8672803f05b42ab80cb2392007a159c4890196024c5fd42459cbe105c736409381261b3415993e88127024c23787f101be44aa049c6d5012617941e3846f02ce1fc43f583610a720f9c30783fb048a4a344dc86e7237e0ebc180939b284a2b8a1f3c6d5012611bc06687f105660f9a260d3c914510f9e2f28ccd0c3616f49ff409388de4afc049815f81be45e2049c6d506c20acc04986090c1e10dc1e28579251a360a049c46f01be11bc06380cd02ce0d841598027075e057c2a79239090a200c049415f8fd60ebc23780c70daa03340b387f1056614e4057836121d2057c26085bb0af20f9c0248f532729057e0af80fb001e0a2c97944c1a73639643ac8b1118064fdc9cc84c10832392a237c361056612249f980f1075e27dc31886cd02823b9c22380a3014e193432c846f1b86327421f88ed049a20fa773c9f70d9a03c43f887eb06c20acc773917b087d3b9e00a81ef0912101c6e193ad286527de24480f10b061fc43f5836113ed3b666f98ed91dce088476e4df39faa40147db4ae38ac222f483f88bb20ee2b8c5738adb150647ec56f4ae786be1e8a571cdf3148527de36a91b710224eb4056801d15cd0ace1598ae328610ace15986cd286203342ad87eb0fe227dc579cccd239927de27b84f108724a0c223917a856750c406680cb015e14e42ad86d50f06509c3fd917706d20acc95f84f709e2504c304860f0a9e4a0c3828c8b20de148494685a301260dbc4fb80df15e527de294852713ed2bce0bb8e0f15e63a544c95427a862037c1b086d50f0650c406380cd0ab6009c1d784f709e21824307854f2506322ca13543181e2156ca1887f10ef64b74a1ac16d0aae47242459433889e02b2a18c4890ab645da7fac36927ea1a1c3458ff4a4330f2490c4ff5a3fa3fd260acc1f09223052a17d07f151250b68618a30a85302a40d48661055e084c30984cc993b0f1c9d890b1080a)) (q (ReplayFast.packedGroup 6 0x47d47fa888507da147c28a86b11ace06dc65e80e5090d029e7fa8003110a3b2c03283ed10ee16a40798d0b038a21d443c911111321f2424e86b11acd000e7658ff511c6000c37c8cd719da33ec6858cc88007238c3518ecb00ca21dc3658dbb1c1a362467680031a0a03cc6b181b301ba32e2001c5af00ba12740538897112a000c46f90bb2222208c7f880b90af6095c3244dbb9d961b2c4718d9987da147c28a84871a1703cc66a8d0b1a9a06fc06e8c969a1706dc0da80dd1935335666c81b519a933ee1f6851f0a2a342a67cc0e1090d238e765806524c636644714cc3a3724012471c6a319f221dc3cb86cb1b1a362467d85af200a330c07988750ebe353488881b711c6326c6ba84bf21ee457c8934d99a4c601943518cf91d963fd443b8b631cfa33fe3af8097069a0cec12a82150f2e1e547068d050b5e40140f280f310ea2dc46b1911111c612fc390915f1c252d8e04b834d0676095410a83ed198638340f28b6f16c6478421a4cc38ba616ac6614cf980ba36ea47ecd0519f606d467c48d98a3e145492a48858f321e4c9b44807852e481a032cff507da1e643c980651b8216f440392111b89201e0328dc11b6e0fb43cc851f0a2a1e5440386a30d4e1ad46e48d79047f1784350823f090d201e76587110c6201946e085bd1b6e3fd43cc834d0f2e0cec0bb85e10b46004c0ca880719be085422f86c91401201e0328dc10b7a03cc6aa85751af206cc06e8ca48e230fb42d4c51f284501966db8ff510ee174c0328cff24e2221446c85a91af2335c6e284f50ebe1c446e68d99100e23f4652906b836e3552690c45f0939335e3cc87930b860804339480790ee335c6e284f50ebe36f41db906a8b5321dc0df81b50d6e36646528d5521ee01a441e85a91b9a1c4430240658ba636dc43b928d1af206fc0da86b71b3232946aa806521ee20f42d48dcd0e221814469911107e2018425f8d2105da201a946c3ed01ca32940db8d5501e65012938c05d1f29498e3618ecaa4ab03cc24352318bc25012912ce010df2339a90cd12f280940160199004a42319ac3609404a2070adc0894ecb87da50126e5c5c71b951d763c3875c91fb1e5c3ca85f105de1d5a1e8c5ab0dae1d8430288d5217623f488183d707a21bdc7658cbca3eb1e643ca823b253d23c602388f0a3e70eec3fe51e18f0e369a6e5c7970f261c3a43bc40910ee47844848dcb23e6104c2078db6a3e732bc2058ca49b9721dc20491e11212372c6558db3083237428f0c409099a3fd628f850d08e61be4238487790ee019428a8dcb0a3e121a6ebcdbd1bae102c6f34dcb8812372c8b38ff4832f0d3419d8191032e170c10a50f1a2e247dc0824dcba1e2451c2048dcb099a37028d6d14702ee17248cbd12b22af358c0d98d889dcf147c2868cd31dce11da6e5d0f1081210748ab47118ebe1d846cc87111b9545ee31086a50c91455e2668db69feb43c42048ff4a1e343c420b841b0812459c65750f1a28e43c465c840922cd451e0bb85bd21b9450e8f1921111d9256e016895aa2571e643cb83c727c13b2e31b800523891dde3cb87950eee44aa46bcecb11ad44de206802a8e231e5c3c98710a26b1adc657512b8bde13443aa51038b56106c8d650fd8f2e1e4c15c93788e2f0ae438b471185721c423aec3b90eb943c620c8deaa1bb1e643cb83c72691426e1e39118a0d715c43ae500588c6444a7fac4cd194933763cc879702ee0f142e485a28b5316ac2d48dca894711642d78cdd09453a360f18e8c811f125431e808e9fe3102c22c85af07ea00048894fed8bc21b1c30c4fd58eda455a7d6c34526793e966ae90fd24a53d4e1bb852b185d3bce34088e88b6b0d7c31f808e830f16d40c34ee783fe15e2471c5df2269230e231803311c6230a766d22520d92dd65ba8be49d8f15042b190f31ae53abe0c08f589a3f39547f281b91ee90f6629f8d1e830f061c1ec4e4b80d2069a721c0a904ee084a712c0ed055d362e1aa82670c7e362a6ffc11f06f63c426c1c367068a3b326a5c2812285349e99a83a4993b099c9674c2f86b23574613cdff118d3056489924e89671bb4298878d094e14f486e88bb117a227483f84b30f461e7c191845710c5304e14692eb1a95300e1ac82670c7e3eb49674b938e12504a588c6bb102e2302579c3a115c74b2443749a987063e4a4d2c3550741265e29e856091df0f5437a9196907f01bc8744715a816122232cc381252d18be7f8841b082a3fb21a5c52b228d0ce606992fe85a30a4c9b142c1869605043188339042907de12f90f0811b4bf4046419d86fa0b420b0c54723e504561ad9102814f102c38a409380da0452047c52b0339007e00f85390ab6024c047836704f207dc05280a1014e0c343fd865f27ea037c0b68557071e486472140a7811e156c049827903ee037c29c801f0126023c13c855b02da498c0a68557014e058436382c08b3f3edc0db900082c3156c29c801f0126023c13c816d029a155c053926303ee18bc36a820d0912242c9e140a786ce1e1c3fd875d2856197c345868722ee4fd44689230811f024c00f8539011e1b2c36886d304ea029c073855b061a1fec244858322ee3334a0982b92785029e04780e7011e1b2c13a801f01260c643c387730fc61b4c36882550a7203b42c191790ab605b42ab848b089e11340ee848907da) (q (ReplayFast.packedGroup 6 0x44ac070cc9b014f06d464b4093814e024c70083c71fea1e643cb81770b86335c89585a30bd60382053cff502ee029c6e285c319ae44ac072c0eb1af1029e2e780050d5621dc2d58093014e181446a90bb038a147c28a850d0a364892053c75f1b960f1c3cc851f069e145428681771c02381c2e1876122323822049c06b007a027a046c007078e00147fa88770f320d343cb834302ee38346e08cb90df2170c66b8ced2256168c6c4845b1ac617ac708824b0442024c5d1400790ee001c04680a71b82038c68280ef01d236246258cec814f01ac01e80a7013e36f2053c06b007a039466680a702e20ed6496819784724fca0b8c0e51c0a21dc28f85150a1a146c0798d851a06312c0748ce681cb001422c803d078e3fd443b87990f2e05dc07780e10bd6168c2e380e51abe35bc035842923ee310c68640e580d606d404f8d8481c335ac0da8d8e814f01ac04fc429010d023600383c7000a21dc3cc879702ee32e46608ca50d6217ac22c85a30b8e3314046809f11ae13d204fccb90baa174464b8cc700ee24b441e8b24811b1d846638cb50eee327a003c00510ee027c65c8ca5000e326c0468c8d038a21e444c86a71a41023633b80e127e5001e002809f194a11641de8cb90b9e169c35386770c620f1c7fa8877069a0d0c3c983490a36095400388c30daa2ec46468c6502e2092c0218b2500e221fc41e808d21fa04146638cc5056e0f4437a8bde813f001435386770c623fd443b809f0b4e029c12a86d501ca11644618c47085205c406e8ce882e3095433b834d0686093c6668bb1044623f2072c2550d4e19dc1a6834301ca03741278ccd01d706d46aa40e584aa18c41a6833b042a337c22f81e516d9029e43b80051fea03bc35386770c6235e436a8459188e10a46c2409f8c6200143538dc108b2027c6c4806b007a0f1c1a683490a3605dc6fe842921e2009407590a8813f19dc7fa887704aa1b546238093885237f2032c5cd0bc2178c2f38ddf1bc6355c31086d702e22012003c21b0442333464b4005800605dc7fa8dd1228e37ac0028def0b86335c8958d81036a356a002cd9f000637448a38deb012637d4003806503be36dc2d58c8910ee1e2c04f8d5b23c601dc16782ef1bf21b5c2e880051be224b46c086b30c0a234c4818733097e434c6f38429037e32ba002c5d10dae16ac1de86210d4a236c39888d511a61edc3da88df21764714481917b0c8e05cc00281750e66115c230879d076a0f5a04fc0031ba2451c6f580931bea001c318806503be36dc2d583bd10ee05c42ea809f0b0e029c6f886210d4a236c46a88df2176471432390050dae1bac6728df903fe1dcc36a8c70814f451c6f585ab10ee029c46a90bb200a33940ff81b51b01029e2ea87990f2a181435186b30d4209b46c0409fa28e37ac2ea81710b560ef41e388770f32147c3cb834f0a2a14340bb911911e2168c6fc8d190bd61b5c01590731be1024e3cb87930b8e1c5c6cf4065800637448a38deb1fea21dc0328ce5012e37bc04987111be9024e0498d9e812f1e643c993ee8127001c6db879308c6024c04b8c68812736dc2d590052176235446d8df108c6024c04bc7871bcd024e5b781e50c7e36043658c6280cb000c6e891471bd636dc7fa88770df2010c8ae8def032a0a5c2e38df5000e367c15b8d19096200ac37e806510f61b5c47f8df90aee1dcc31e863f16dd01962d5802b0dfa42ec2be8eb6800f1d846fc8d9f0eee379a001c87707da3fd40328003014e37ac2e985ab0af637d40498def000e025c672915d1b3e0adc68c91372176235404f8d81037e06d43598caf1ab618148da9124813f0fb428f851519f1025e7fa80650006029c6f583ed0af637d404980071bde174c1df8877012e3ad415b8d9e812f16ac80290bb11aa437c2318df50f2634642588b6913ea315c31c88b10c7e1ba4302409390ee1be42e18cd71b0206fc0da8caf1b3e356c01e91b511e2065c6fc88071a31001e0ef80650006029c6f585ab10ee37bc04b8df10c421a940038ce508c642dc8024007800637bc0538deb012e37c4352862107da3fd4032857b1bea16ac2e983bf10ee05dc02181ff1b021b540df81b5195e367c6ad91b51bf21b5c3b088db11aa234c85d91c5222200ac003893907ee018439a8d19097e34940498d00812f000c6f783ed1fea01940538deb0af637d42d585d310ee025c67281ff1b0206fc0da86b3195e367c6ad91b50bda37e469e87611a4a18148be8060812f000c6f781df00ca029c6f585ab07da21dc1a6851f0676145404b803308c6401410a887924aa42fc6ad81b7195e039404f8d008af716ac43b851f0a2a171c3248d8119ae15d46f78ce508c6401443c88e10e22077c8bd8df124aa356c0db857a8e2336546cf4649837e15ee65790f71b3d029e1f6940507da1b1c3cc85e10a3e14543ca80a680070fb43cc851f0a2a1e5476580030bc21b1c053c6a1019a121a001c0650006116422d80a71c1a1be467640a7814e3b2c032800308b63662053cecb00ca000c22c845b0d963fd41f6851f0a2a22147068cf119f23662001cecb00ca3fd41f68877000622140538e0d0af616a46c480af0d6a311c21c80dd19da33fc5b1457b910a38342d7887723ea358c38880e1198633b2053c0031fea0fb443b80a70af6311c21c80e50e2115ee7658003014e) (ReplayFast.packedGroup 6 0xed445d9077127e462c4c848d5878e0f242ab80db090d234e69589fc918718c40a0484782e2211a442c3591bd921ee1ac90fe90f30d5492948778a7a43fa423c7db17f520c62958dfe9047317c434480b8a4e25aa403c3c7078a201c8f8840d082b105472e4807878e0f1481f841b20a520161cd816c8f9304847884761872a1d82014c029203d1ede7b588bc847f0f1c1e48555047d1ed609c83048f3b000c472478b8302098c7ac45af8a6e16ba0a4c08102911dde38d83a88ec31a3c127475d9f2e1da2359c3770d651cd61e383c508711c5e1ac91a68c930d8432447118e121bf61b482c68dd30a241c892ac8d931bb47ec46b386aa4d449a9464985120c2c163464786b2494a317c28906160e1417f46219aba0ddc613460587021dc22eac973024224fa2e8c377252d173e45e907f07a91736879855c8b5f0f241e291e48b57152c00983c707920f1424380e3086e257a2d4c5950b1a185a2d3c26b216516960dd81ad1fa515f67fb8f5d03ce3a5a27ac3872245004e27a84090036004c043457b881a3fba2bbc1e11d6515d696489268a1b15442914187806e061a27ac3c7078a13d472f8e65081639a227ac3c7078a13d42098419208113d61e383c5208a103c828449d8a820dec41844618a96322a22bc3c707920f141e585710ade15ac6eb8ca90a45106e20d8e6287e705cc0ba880a87af098468443d18c2e10d20b8c3c70792155c0b843b58ac214f42a0853b078e0f240b8899e847f1a3424241978f2a153484b41718196121a075c039221d038607780e91d5a00240f08ff8814f161c2c8866e812f01a48fb40938c5e3902046c35f0c7e14ac3d2402983763f7a003c40b23722202002c04b000634dc1f94003800a000c6f3400580ca367c001c0050006038c2d44003800610948b34005800a000c003808d0052024c8a391ad19a63832049c00319ba37746ed8cd30bce35f40d98d56805302340018007000a00a46ee8cd3012500a6001802902ee000c2e4912b0bee0384046c003000e00142e48177197a32ac66991472256326c0538cb8800f000c01483ed0f32000c1e287970b92486400340658ae21d72003c00319ba025c0038c9b226a1abc65c85e11981001e04b80070d6e1abc0328003011a3372003c0970d46001400186e110ee3634442845101d6001c6c440eb9a9a1a8c3c987951aea211c3c280e58ab61fda04bc00310ee025c0728d891a9a1f244418899093a361422880ea81cb000c66e809701ca05c4046c5e1011905c602b800319ba173443b81b31ac635ac1fa8883113235a42288d5f01d710b448440e587da48c465c40e1800e1b8204bc5f700061b8400380e080cb363c0d98d6a80533b9c467400780f60d341a78343164a06fc9df4005800615e4467851f0a1a18c405484768007000c0328ccd00ee0ed40bb800300ca44ac2d28029228e001c0028877012e37046c4802d08b2444c35a891a812f05dc00180652256171c2d291e30052451c003807b000a21dc358809712b642ec46a81bf1b262c941778d970ba21d843024097800e06fc6bc4065800e000c8a3806522ae06dc0df8d4c80cb00a40019147000e001443b80651b8200b42d78459222621e444c8da70f261e5424d849d0ab61a8c1db87fc80cb001c83580050052000c003887712b642ec46a81b71aa243f46b7809709ea1d8403240978ba201966b887771abd00a60019147000e00a47068065036e359a032c0290006025c70a8077125a019204bc02900060d341a18677012e359c6668cf50052000c04b8d67199a19dc0cb40978052000c8a38e0d036e001a014c0290006451c0028ff502ee1be42e18cd72256025c22d8cd519d9025e0bb80030b8644ac7fa8cd7228e03946e040299fea00a46e28cd700c900a60019147000e3fd40bb80291c1a170c66b9196811b06cc6b14029800e00b403d8003228e0014046843f0b56442c85d88d50006001c0028ff510ee01940db8cd71b56359c87e877700ee24b470b80291c2a17443b086ab0c0902360019147000e3fd428f806519ae38340db8d67199a17cc03b892d04721c52032c0650006451c00381771b1236340db85c322563532032c003228e0f1c0038ff50f2e05dc0df81b31c1a358c44280970be6424a001c0071fea000c0328ddb011a377466b8093837e35f2046c0031b6601946ed85ab000a001c03d8439077a3fd443b851f0a2a1e4c22c895b189227ac43a90bb036e23546cd8d5721fa49546f08ddf0c42173c96a88da80cb001c0018db3005a01ec0028ff510ee1e643cb81770b7a024c6ee85af08b2444c43c88e100ca077c0468ddf0bc203ac2d186a313da20ec3c18436811b1a9c8e34065800636cc00280931bba1164003802d10ee16bc88988750b7a0ef43cc879702ee39dc74780130b4601946f082b91b35001e0028ff5000605dc00385bd228e36cc04680931bba1164a0280eb8f321e5c2f085a30d8e2802049cff50d9a2212046c003000e451c0468d7d000a3fd435186b5110a3772046c0070006451c6558b2103be36cc2de80051fea21dc3cc851f0a2a1e540bb8cd70aea377467085af08b2401443c88e1011a1a8c353823f1bbd02363cc8797238e377c2f086c91402168a003c003000e32ac07780031bb635f404688d9280902360da8d56800f3fd40bb8007011a024c65e85c319ae)))) (q (q (ReplayFast.packedGroup 6 0x33966ff8a2e8a2b0d2400182c50a3e14543c987950e1642bc3fb4ce18a9e0fec3894ccf999e056266fc78d0a5e214a66ec645198d336692b8489023219dc9104cd784b2247a66ac5b92179334e34f90fa99a314f4645474d8e9a1d1c28d4cc98d3e136c1714cc786b23eba661c1d3198533160e9846104da330e12490a31296083a660c3cf08c932f69668158982b1bbc60a4caf824234ba655c6990d26146a654c2ed1f1132960fc820b06a1327e2f18618992f3d7c5ab4a05882212648948f948b23164418682890b26161c5024b4f8af22d3c1574c9383a624ac1998210991f18942f5851a991b0d6413493429917149c2b04c898a8e31c61c1907b20ee33ac3df80af0cee3682634c3591e8e422c3234c65894e14f42624c138aaa1134349848a8027004c6094873802621ca631c013251d317e00993a698af004c90d4c4b80264ec2624c01326cd311e00992e69887004c9b24bdf80264b7a5d8c01325e12e8e00992ea8d2b004c34a4b6f80263e8a5b6c01322b52da60098f8c96c7004c6e340558026015205ec0130179033e00980ce83b7004c0ed4b118026490a3a7c0130e9d0be600982f88f03004c3c04479802611e216fc01305bd282e0099092940b004c6ea473980261ce2500c0132401192e009864a93fb004c90449fb802647f24e3c01320ad2716009913a8b47004c897451b8026168a012c01300490ace2088f9924e10196032851b0566271a39ac52b0a7e1cd2477c57123e5236629788ee8567271403282b311b201944e2940505670d0c1a485f30566450a4fac03f07c927be24f8303034527b61ac8e03249d27ae2958fd8938f000c69a81b11aa127160328da293471de49954995800634d46d6829b1a2920fe00189951a6233640f38d8c8a37146c032883f1b45001e0038d7c907f1e0c8c64807835a35422fac6cd0cd9146e0328da6836f1a2c2fa40658a3601940db883e8a37201c41f80650006146a403c83f100e01940778003133f35340d88d308a37324c0d88c96836f06f400181b71a59019628d80f30a3e14540328486933b4e84434451ba80a019603b88ed0a2a146c43f883d00c9266e0dd81ad1ac5019603284e0932b000c4cd89951a8d266e0f181e119e126460da8003037634b2403c83f03760194403498b837e000c0dd8c92907f20fc0328dfc907f1e144c5861d132220fc28f8515215d26560f28cd093231e1430e86c727e5262e3c280650c3a1b4c6c280031a7e06b46af40079a9a36046c680071af126060018d4d1a6206bc64d497b80260e340e98289212203540a882c10df600949db933e92e70e2c97c496b880201fa4b2c345066e0b0a4afc76f0c3907ae0c081ea92b7004c051901092b3098c1348b6c9297004c2e18478928b004c3c08026859b003c166493f927e251475684591d51251622f8463208924fe82d8eb308b6412a49cc0c902d924b613183a492071c8483648fd83a608fa478c2891cf121ee1bb853f0a5621ea29dc0c9072611860e9826d049d0f261ac83a082e31e0c3fd4013802611840b8423f8726432a0b8c171047e05b21e3d3970e32088c3b8423f847e26041e380130912033405783c9090a155429d8167127e26444a5926d19d5237e1c288de91cb0c2c87148e38a7e36a2470c3811de5211e1c3826b1255175608f849c8b9b1734777423f8baa25ec3f5823f00260f1c4c8853f140a158445d907b091205c4057884691bf0c2c1d448db870634aa46bc3bb11ab0ee47f14595a35e16540dd81ad1f89234e066824c9187079c0f08ffc908f33ac49f4807800634fa39ac8130f490f461a683d08caf104420e8e5a8bab004c23045af8012500c72244578a5e129c08688ee878b06e40d681bb1c79004e00983c502d625ea009c9590026115a2d5c003041d115e1e2897b02d216ac33b845712be13a44c883770b5e24d441b8377127e151c2ea81588b5f462c3df8543133d16a67a58f59036638b22cacfb303623f8a009c68d00250f160b88595078a004c33b86910b5226744ca85290c0916a62ca853f078a19dc1e383c923160e0c49a883702b602bc243854f0ee214a44694595802608fc4c8447184aa0e921e5c37d11d10f161e483c5079611c4009823f132219dc1e3817111a224fc2c6c0af1edd0f2e0b880130cc218c42d7823f0cee26444c58945127e14ac1af8197a6fe462a009c1710026165449f40138796004c4bd8197078e0f242aa869f090e05c44fd80af12ca12542c645958796004c4bd8795078e155434f8713015e252c1bf8e0f0a4a425c46186568b1b268c9ce89c68adb039c647454d86ea32720cbc3cb002625ec42385950b1a0f1c1e48555090e065c30a80e3100e257a0cbc97b0aaa0f241e38487032e038c39a4197908e16a200dc25f213d004e1e580130a9a0f241e384870036037c2b6819701ce009a405c0a921b5166e5888564879716542cd86a111aa19dc1e383c9019a121c2a5897b0796202c4bd43d1800608421e5c93f13220ed61c18770802705c41da85950b1a0f1c1e283d10cee16ac4bd80131336150446b88bb20ee0f2c8c5837f1389235e00985ab12f6158429389ee879741dc83d85ab12f60f1c1e483cb0a8205640ad918b023202bc26f84870aaa34ac50543b58b5625ec33b859b0b2a211c35085ab12f6235442383c707920334243854f1016) (ReplayFast.packedGroup 6 0x83c4c6878112a20c2c36680e9119925464c181671aad25360bd817d0f2a0e2c1a8478186c60c443c0493b930e09540bd817706c6083c9fa8631129a0d7405489610a621e9449388a102d625dc0b38d3f127513d64c9825509ea4fd41b58947901e255227ac4f5132625544a88cfd128d269e3c9936a92a3197c40744f592a2264c0bc817b02ee09544aa8363134e13d24a8c993043605ec0be825526c2203c3c9836b27ea18c40a08351072a25424d5c39506a1269e06f820e932709540c789af04d209744dd89ab26c20d0a2c6ccff1365092e0bc817b04950d0e0c789af1336269c4e0899302f205ec1a189bd1ab60e34125c24b049219dc2c643439a6226d42a3817902fa354c98b8ccf135a04643a283429a63354c8d34ca399d6088c8c5498d8b3a163c0bd8177041e328c9fa495182f2251c49d898d071a03344a89273049933f6130897c992f165c2c78cfc941305e40bb81ad8b5206b40dc8e3693a719dc75d48c984c223224d0c281054125be18682c489bb146423e84dc8f9713a46df47b587f6325a1d6c31b06320da46fb4343871a0c22174c33302f605dc8f3859d0b2e08f40738ebb091225bc318826d075a0dbc1a18341066609542c7817902f605dc07787cb0722274c3da86170ffe4f142a5857105d2455427083a510ce41ec83b89a1127626348c889469193151c4648da88f6b0eb4136896f0b3a165c11e80e7091203bc3e5858f02f200640108a09032618643b783fb0f693476340922094130eb40bc8177278a0c3464c816c934326846958a0893a7270c4ef899913ce151c3408da9126624d440b88370d7218044e983fb1aa91f2e2ce858f07321f2c24584470cd61f3c4eac5970b1e185c0bc817713930c649e2496f8c62039c136859d0b2e08f41d6838f072e155c0b4848b088e251c0bc896f13be27344f389dd13aa12540cd86811fa125be4be898d12c225dc24a8d1d0a7e25da4b3d38d2315250640789c890f705a409c480f901e26341bb887a901f259c4b78d6f101e25044a8487b90f634c44c14d6f90f6260c49d83751a61259e4c3835912ce469c49d496782d2261c1ac89770a56259c4b791a7132e24ec4638871074a0e8412a837326c2251a4b3c98712ee3d4c4c6835902f205f44a08951101e0e443a8893b06120dd408c8d6e928321ec4c183711a6121ee4c3896712fa1fbc4bb87d7131a0ddc295835902f605dc6ae887b0e6a231c12a89410c6221c483a89a5129935c61cd809c99ff219c83d90771abd267e1ac89b292cf261c6b88c9904d20e94434907f133e33fc9b7852f12cd267e1ac8269074a21a483f8ded12c2219c83b907b02f605dc1b380a90f02083c10b830d04da18c44a8894726de13e46d49105131a267c49d4d71930e0d640bb89771ae209541308941128e4d8449d83750a82023c4b080a91362084a6b8c9871ae225346b389669ae3261c4bb852b06b205ec0bb83a510d241fc6f6936f12c218c467f80a906ce085a4a0c263128135be2a08cce9ad742d44cb489f820e227a6b4c49715c5359e67483271ed9358e2a09104937f264c69f89be933f05344cf4d5f99d64c1c8c54d5b935a264c5a989c09aaf24ec4a88b531319355669589d89aa70d5c4a04d519912219a6a6c0cb060d203e1c7817902fa04cc4074d47a0fe470a69fc5411a6b14ac2b04d3192ce42744c34d2f844e088c7da4d2d8a7e1efa692c78f039a1a0490749b18c6236d24cfc795072e42924cdc39502f205ec4d849818a82201e1af808e831f0ebc0c745f59eee3fa40f1903a831f0ee40c7817902ee35d44038d34800f165c2c7861b0f2616740bc81771a6226048ce842b0bea001a4c8c17902ee26444cf8d88932305e40bb89911336350a690c7bf0d4e158a0c7c18f076605ec00c817d1aa60d420c7c17b02fa0ecc1a8817702f2063a68cc0c9049134560bc81771f523f5c0d690089a1b3dd47f281e11d4d342e2d48d059c7e06bc7d94d0382f20064010817d02724b0c09e4d0182f205f47a84cff930e18fc4a04cfb89260f3c82349a786ea0ddc4d34cf9a3ba41b267ac2811ed933c60bc817d071e04cc3a2830899db0ddc674c84707a9235e46b8966993305ac0b489670fca1f643f7894d12aa24ec4c3898d12fa0f541aa83750a5e1bd49ee93171806098448e8951128243644a348d7821a2532466c17902ee4f12423c92910e226923c0c011004205f40bb927e8a2b219c27c90ee88f31d4417143478d1e1f32069c06d00ea2342037c14f02a200942b6920280270e1c1b081d3119a004c1a385170a420b04161878119d23262009c515070e074c1b090a5211a01bc0698012841b3ca478081431c9d034e1c38361119a01bc10682c903a642c42df80df0087093c23c8248802741d40c58043002501be28a9091070e42340e98361041e06240378c5701a64b6a037c36103a6083c1c385151d7e170c85890a5174643ec0378846919b074c28a8361070e235c46682c106a133a603880770491235e1c385150082035408846ff8dfe235c97a8f588dff1bfc7b98ce7837e38b2387c51b191e178421a4515870e0d840b581670a2a0d2400182c50f320d343cb87930e1e1fc43b58ce707a2328c1074ce78692000c16182c50f320d343c9930319ce20fc37d918f01be04441d4801725b5339e3cc8941146e283c51d8bb10a4e)) (q (ReplayFast.packedGroup 6 0x63c6db831b01c603a415a8343074a26ba1a1c18f1b6e0c6c0bb824b02f20ba471a899101d20ad42ce858f0b42165c4db807b10d621bc41588a1028e04641a183690ff6338c4df4343831e36dc18d813702f637dc0b642b585d205ec0bb909883cf05dc125817905d238d46db834301c605b40bb824b02f20ba471a8019031e26446db831b01d21a8c0088087081204dc167817b1bee0c1c15a8369005e36cc3fd8da70f661f0c36183af03ce3a743988e9e86871f8c09b818f061a077c0bb824b02f20ba471a89911b6e0064074802706860e3c1b643439b6e05b2125c1371b6e0ba46cd89c306860e344cd936113ce092c4cc4137831e36dc18c81370fc61fbc17485131b36270c4e689e513ba4d842958dff1331144e0c78db7063204dc3f787730f0a1e1c17481790022006401081771c6a021c0718513066605b444083b08a2705dc0c78db7063200443be8313004205f46ac4137802205dc0c78db706321df4189802102fa04dc1998d58875f0ba40bc81771a2a3d940d88fba826f0d0c0c78db706320ebc4ec8136875f063c6db83190f0a0ba428989910ee60c4c0a68ed1214a0da40b487fc86870d0c1d74513831e36dc18c878505d205e40bb8955075e144a4aac18f1b6e0c643c282e902f205dc1a185139c6a144c4aa93611b6e2766699816c92ab00640088087031e36dc18c87730f0e16742cb80210d421f640b680e319c622063da813c8a2736dc4aa4137831e36dc4e683190f0a0ba40bc8019004205dc09b8999023e3c5479081b11e4d0d0e6db8512831f0ba40bc81770b2a063c3638db706860ebc289cd9b04ca277a0c7c513031e0d0e174817902ee16541a187831fc1144e1748179049a038c28943439b7a0ba40bc81770b2a17dc2cb858f0032008430b861b1b761b34363899b1a024bf4649836f070e0e4c09b83430a262204131842b0866138c4ec4dbd85d205e40bb85950b2e163c2d0876f0c2e1b1c6dd899b25fa0e343ab4dbb9102063e174818f13852206174851302f205dc2ca85970b1e186c21884090c2e1b1c3668f591fca3f7c7f388811fb5270e6cd89c29b6f0ba40c74db385d205e40bb8f691f7a06c48064dad85d205e40bb8ffb001206c47da4dab85d205e40bb8eeb1dee06c477f4d9b84c60eba4e1c9c304ae0eba6c2c73d1da127861c0908493b3279c4f08d8513b135e6882907d20e134ce3f2880e9a0721c464e49d586d20c6a1d6c37118050ba607780e7075a0eec174827d1a060e4c1c6816d13aa1f944a34d03875a0eec174827d1b3634cc0bc81771af235840b487ff1a06325c6d64d798b2e163c0bc817702da255440787930fca429430b836906364f12174cd7902f205dc9e283ad05d205ec0be8d33134e0eec6d588011b5b1e1c9e14dab84da0eb417480ed077634cc2ce85970a9636ac8e48d9d0d42081489f4d7984da0eb417480ed077616742cb858f0c2e1e1468183b102da152c6d587d91af134ce0bc81771a66325c6484d038b2e163c0bc8177278a18643c1876f0f6a340a6d5c17902f605f40bb8dab1a66269c4a34dab8b3a163c0bc817b02fa05dc64b8c91134e19ac10b836719320c6a6bcc6a123910eb613d83ad0fd2251a1b6c36d21490eb61d6897784f605b21d6c0e704f609e40bc8177029a0eb407781690d961b4c9f993c512ee0db46bc831292ef007c4bb4da78ff64c4c18c43ad81de1e4c13d817902f605dc36987e3075a4f126d1c531198d367e1af90c30c8a3dfa6cdc17902f60e549454515823e1452682d07720f6151c68281589b330d9c2ee4d97a03240d420b90249b2b04649634d938a56331a6c7d07b20ee4c74682cfb91ae516a61c989a68a2705e40bb85a90a2634126c6c5370f6136163908f171f250bde0c48c5685e701a401e85c70f39016617b82f306a1002e02c80890015360614791c09afb2f7c59085bd02ee16042f2842b0c32186c94889ac923701dc47c488188b22204353891a9af30e3c8524d7584de428a489c52b0dde244c4594d6f85723b12030c00f001a04f2015c061230e00aa6adc03d1de10b8617682e10209355e1af8267275e1e9228ac375193a14546014cc5944e0f5450e4b25829e271c16045a38dc20aba014c02900110cee13683d10f320e3423081d304921e5c2d185b7067633140748b249aab311c6b04d53871a074c124819f0f260dac6a989c7029e4cea6a9c36b0f260e340e982c121ca33126a1c0af0232495a504cf0302863942461c8c31d3127061c689c0937b0c344de451384aa282226ec51309b932960018ca49a630d548d349038a7e240a67fc14d24c1106e20b841a99fb0cf47d6495184b6254247cc00311f113d613c84f498c71b048564347872a0d1a472c38511c91ba618686e8988716e47ea4bdf8b7a4cc21e8c33b07a10f4e32a83d29763000c6a1429986b60a625b4c38d26f50b661bc82d896231e3c90749c1a5fa2f7a4dec38d176126ee2a78b68833b1e3c0ce49b5a79a42524d6cb6318c5264e10093fa931b0de48d0498786aa481211cc2392699260e1c88c4292c3004499042a580060a924a8c35f1c1525361868b108563000c158429185221b9249dc54f2629233619488668f03309c2b044f5815248f21d7c99302f605f412a84f506c64fd431881410f020ebc4d3478192760d8c12a93f50c6205044a6817b02ee) (q (ReplayFast.packedGroup 6 0xefe19589710aa2107c4bc816712ae0efc432897f092a125c4b1895d019627943894865883e25e443287d70fa214e443489851312351c4a743bf883e25e4195897102ce255c2b288c710e20efc432897e877f059c4ab832b12e2107c4bc80cb060e15944a988c706e221c464e83bf074921963e8925d1312191c4a94853917e1592410c78d08c912d60a583c107861e342958853117a34d2232c3c307820ef60a5882086570ef44b4432387860f042b0832b11760c941918862865b14ac6b588b286570f0c1e0878106560cb441043bf84c211921dec3bd083e25e21dec8650a8612fc20f83bd077e149c44788ad1b7236bc2778429096a3282456c865111e149c2a184bf083e0efc45684ef1ba6139425a8cb0915b219444785270a860efc45684b58ac20ef41e183bf117622f4452889d098a050c25a48ad915a374c2178ca6915b10842128cb089cb01aca0a84e48dfb0c3437e488f8a4e150c3c783c307822082432c865083e0f0c1df8979131e24f429e8cd111762294262888d823222260658ce285bb066c16e44bb821a12ea432c41f07860f040a585450242273445688a910720564196888d0a4e25e220fc41f02d6255a25cd3d7097112ee37884b8883f26cc25d841f12c626fc432886710d2322483f898f0fa626241ac8f4712d121964c287d9131e107c4b189b30fde25fc6448867191a1f944c4441f883e12ee4bf89690fde26144ee84ba8d4b0f941f1800d282912ee3f4898888cb25248338942883f26cc228886512c6107c2a389890fa6263a20fc41f0fa6262220fc14b09760ef41e183bf078225744b4898f092614b43c7886110c624d4444888f23161194352841e90cb277c1ac84bb077a0f044ae89631bda18f42498864897712ec4d9c169127922ae455886e935321c440c90c10739229e144925e8fe70fec26f923924ae12a425586c71f020ba41ef80bc8987113c21a843d007e05ea25dc4bb0fa6130c4c7400784da001a261c4bb0fca27643f989710f1e130c4c247f38a8e0e0c3f0c9a9015e056c67988370e3624d494a83fb0f97476494144bb931227f425d8547131d12ee4fe87cb0fe61f840a58985097625a2261c3bf0986229a3e5c9fd0f9626cc297896893671e340a583c30782218c433899e8f9727a40a583c3078227ec1c1892f106635cc0ac8d2b0e3604643e589da8fc3052c1e183c113661f84505883319be275c1ac89af86ea333a3f0c9b307361fcc3f089850f1a052c98e922122a220cc33b89af13ca14c44a68962936727640a18a01077227640a18a01023e052c4d989cf13ae04344ea89cb061a278a4d9c78d02960f0c1e083591366219c434886319be14c45038c7113f1282e98e815906ea27a2500c3bd077e406c80984251ca1229e0a583c30782151442988a7139927f63ec87b30fc20dd44c2909d12d127ee66f89d693cf1cf45ab44bb8f1a0ef41e183c10a5e1bb425d49e587f625c24efc53112c527761de83c30dda14bc8908d0e93530fec66c44c389863b544d449d58a5e27524ecc4e912e215144e688ad107250744ec87e1931e1f844ab49d98a8a2734456883911b527561de83c307821e343768f13111927361e183bf0242131225ec361226512e625c84fb097916962aa924a87f316941fc49c78dce41fc9d940cf819e05924e1c5e5091126fe13483a4937b331450949bb85da0bbc8fc49b7a0f641dc65146fd85121bf24d7c3c10786214a261c4fb09f21c8426148d987aa23644938501135b228464548f78d7a23dc8c5499b80e223724ccc5350f61230e73a88c2932300fc2188f1a930701848b841af9ca206bc7b8497d90de2284433907706ee14fc2958d211b2525ee1ca826d1255256e064824c92ab18f46d1494d8a9647424a3c6e50a12146423b88ce928316fc3138020800f001c6a948d7800e2c92440c0071aa9203e0038c8e8efb001c655474d800e1d32387c0070e1d164600385908e9f001c4bd4739800e256a398c00721b91a5600389ac8cdb001c62f464b800e426a2d0c007189116760038c468b2f001c4c1458f800e26f228dc0071745144e0038694875f001c5b7436d800e2db217cc00713750ba60038b6280ab001c02a40bd800e02f2067c007019d0ad6003894c8497001c3a741e7800e0be20c7c007141505f6003873882f7001c5004179800e192a0bbc00713f904de00389fa804b001c4e34021800e146a00cc007004900466528194800f092c09b818f1b6e0ba42cb817b02ee004464b81930f0a1b1c18d9075000e00640b68df706d2032c6d340198022063c00c8c968023079c00880198fd236dc4a3401185d226440c78db703ce0ad418d813702f60db4125801902ee05e471a8dad0b3a165c07180e9004e17745b486a100220ebc289897c8023063c6db82b5063605ec09b82e90032009c2ee87f9002200840be81770f523562289c24b05d21a9c358900a86db063c6db82b50636092c2ce858f06ce0da4407866d135e277c4f2863f075d0ad609b818f061a32620f3c019002205dc125817905d238d44c88137031e36dc01081e701d2009c0b6838f214a0ad4186810f11ae36aa15ac18f1b6e275440041e7831e36dc0f382b504961df46d987e3026e0c340bb817905d238d4008802101c62504087816d1b5633c414d802e868718c490642b582ee092c0bc82e91c6a) (ReplayFast.packedGroup 6 0x2a5a6efc6411bbd335e1ab8cd686570d641954de187f636aa6efc25b0d7503461fd80cb01a24a246804b8394e62a4c2e6c53f0b992e065c0863d17053776948870b0041376e98586169bb31a4c420866c9baf242c867868b091137568a6880e9a0b33346824dd38cee488a6e8c03d0076259493b4dcd807e0faa6e5c11912b9372634086049b671d146d94d5987f63a046ac4ca18042194c6504dc79be63b826acc3fb0a9e488c4688f5f1ab1262e4c58c9a85cb1d2c3a982e49b8b18942f086c10d41370604a82f7042d0a5600782949aa71bc459c42b18562083a172c2e51aa536fe3a888e48a1b1e542864c8f876204ac410844f191d36f62db932e820b0d1408289c49b7719a448284cf042536e62a8924c9b6f10f421b85bb107536b61fd8e81077e36b230fc58b0c3d36ce3a887f69b5f295c52c88b31489311e2a7924d0ea2311c3be429189520a421dfc54f11a212242438f5f09ce0efc3a98d589b5b153c2448f5f2302139a468c3fb11a136060968d809b57153c244848723b211346d542918e960a426d5c5e92271138e27184a922810fe61fc8f611f6e06c48004da78c4a0be2658ccb1200d368e3cb8b9d07a106be0d78fc29b3709ac0e983631f22169a443c587110d362e011801881fb053c07e4d758c4e370a6b5c90b23563e9c0d191cf24b1262e4c58cb89ab318ac3504d578232254a6aac2150b86083a28fc51f250601925d9c52b0a522eca6a9d217004120661ae8a948abf04342af829d1032231a6a3c68b05d2172c1ef85c49a671bb45494d218eb62a5c54888e11491345624488d118261a641d7866d127a194a687c70925c21c42680c435007e10f24dac2890e8a0e3418692e3075117be2f785e3087917161f185c5136933ce1fd923899e31a643be8b9d205d337e0c5870b0c223762667c5370cd922b62a888ac998b149c5454cb19dfa12c47f745a983a616a23f9c35915bd03461fd854f0fe605ec0689410995741ec83b8ceb244e462a1e9c03f1ef502ae5ce80ab09060abc1e983e1004123ae0a792d08e0f0dac38388ea994f063c010818b2481328e21e84370b760faa650c1d7042926ae3ca81d31355255e1fd92832466255c21e4c3f9c9e3f040d98fde8d971b2c768473b8a821cea5b4cf5f09cd0efe2a883be966f2da459b4c25826a04b400c4bd181e6325a5e5cbcb17a230fc37a8c22979730945e986ed17950a5614a85932329229e18688a6993319dc3b84743868a1d0a64bc28906112e76333865500411dce5f88b8723f62e72156c2ad134d1dae3b58773058d324e0019278882b47c420d8415207d13061c084c0991f04c40bd89c50129182e30586110041033e1c980ce91b3043446c4c7183ae085a62fc4a90dc9312624491770e65311e2548b5692d7197c6ba4637851e269a306d2910b961d04345896a8b97063c34a860d0b9511962eb936f2766191c31b86eb08c92e8e0e9826f041d2dbe27584b885b31c8c16c4b6d8502066c16b4321864208aa5b4c6f50dda2c3243ec68f10f92d8e73c88ba967f1bc43b44209a0f60d541044b258202092257dc10d07810db622386dd06d9282e1aa8a66940f04340a24a0182064a6a25bc6f1021a12da257c6df020612ba329c6650ca600824fec6e7075e48a43b249fb8de2043415046858b163b22232c4650d0927e6562808d147122c683f89ce888b1114458480d901a22c24f4cac727962b2a4f2c1f103fa0d424f1c35f131d277e297936e93bb1e5c872497986ee0dd459f432392f2434a005c323001522c619188b08b0b0c8c2c248af864622ba406c32310191cbe191872e93b707542ce49d986ea0dcc57d49d79b3a403c86d49d5a20a29ea27fc35906e60e74434878d180618fc0e68d8b09fe0a6209ec0d5212204f24c2c26b1309273e4e78ac691970d7404746d799162ada2d6c32306be22ec45e907720fe462c6b98ae70f4a1b5c2eb85ad0c72232a4e7c8b314cd1ede29587b71a7d27362ff86be922f17fc48b82a29397237ca0d88e485b70b6c882498986ee09849c94101820226221a1c52b0e6a0d0c3b849b3902622ca4c7cf47216a322a4c4c07302792616188801292ff09841d2497d880e25e600b84ae92e325f49584969906624bc6b9931d0e36046446f496382320ea24aec75111bd255e2dd877c92a71d1446f494f8e821cdc010494983b216724a1c5ff0302070a49ec4a922c523ae33287b0915b1d441a3488f8c7a0984663486587f6111c94043bd8aaa0ef2423c4ab017920862a9817b02c91f2e423936e8f7f4f148e682790af11cce8fc8dc289730fec3df87bd0cee1c6c3e544b58c7e355a232c8eb0e65107e07687a90da90f0e23f84e687830d5437884b907410efe3a8924d08fa139a1dec7cd0d1a20021d1c34710010cae861825926e90c9657189a48647107c4bc8865083e25e4192853f0f1e0f0c1e083230656059c4ab4323883e25e4192853f06450cae1de893c864b263c19289570656263c19289570746107c4bc83bf127a150441043a3883e25e4295832b8faa2622192c41f12f2263c1df893d064a25fc19587d113110cae2a084b4864b263c20f8979065615944638871077e24f420f89790a9a250c1ba854120ce252413083a3064a2194232432b931e0efc49e832b12e2107c4bc8495092e258c4ae8ce1015e4e5c432c52712d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1e26085cb0d0e05c406887e300fd089e5938bdb0a822fc203fc529092a12444018b23174e01fc6278359044e0f1c6284227892212542948c4d0a820d648168bfd19d23c441138bd680ff2e9c3e78c51272e37fc78883c70ee217440578bfd02320d5433b871b00fe2f5a2e5c0d10d0e05c4260873d0fae1f8c57c83770fae2be4248853f0b962d9429487808b97032c183853f0b962cd443788a119162a6a59ac9a517b2191c5e34af989222a9a39ec0d102e2069e24a849115410346343852902e213041fd84eb01a21cf457d8b350c2610d468083eb0b92161c3f181a7272e350c78841a789d60fec91f861315f6069c29f8b6f126a24dc4508871191637e457c41a7969a2c14192808315e2069c5d44b3595f613ac2948495183a02bc70784eb169214fc25c89351142322c59a4c27819630769118d590bd21ed257dc37306ee0dd458246878d0e2fea401c37306ea2bfa343c1710922130460e86870686032c40183072112124484785290f0214fc55348038a52306c56e80cb060e200c2948c1b15be42745604687983a05c424886870fa2032c1838aa30a522a9c8fd8a748d0f30740b884c10fa214a460d8add0196488c345868711a20c1c2948c1b0fa2200c3618ac10cda0c540898a7115f6043422c8f06983b156c4008171092a1244550852902e212542608c1d01960c1c91188030cee1dc456c4c1d8a5205c424a84c101960c1c60f8c1d15a9307e1b88a7e983b0fec0659223183a338c08c878107421404434886b113a20ac0a2810710a62aec25b8a6a90a7032c671854f07f6121c227817b010a488c34c8c1311a2379c6ec866d10a610e260ec35706aa1f0c51e8d1514d5306e1bb80cb1932488a604c52b1811305e1ba8780981f0d645594c0986b21e025dac37306ee2ed25f8c3550f01183605781190c192ece2a0911689832a240b884c109222a1a5d4c27907f11dce26e88ba8983156c260816c8e7b153c1fd84eb26da1cf44f391a323b21ed4255928300da1a4c3058d0101820062260c4c101a313ac0688bf089832a242ad84c102d913761c184dc898305c45b483430196130460e8307244619dc54b86050ee52da624a8a908dd30e042ad86e88f83153c5b446e98ee2383c78886590cee02bc08c86e8898313045fd44dd87f6153c83d907702b60564057811924463d7c33b87c109cd130e7078771015e374a260ca8909ba05c424884c101962a1c2a983fb09d6184c24384c3261113060b88bb3092214a406583071752032c1838bb30a52488c33b8a9709821dc226ecbb302e213745fd4b95823202bc1df44dd89ba2e5460f8c1b0a7e238c49a88a11916305a26ec553092212542948c0f187a032c1fd83071ab2488c2438bf70bd2137427591fb18712fc60658de097df3c447078119015e36b25d9c7d102e22a4424a8a88970718f49b744bb879e12ea03fc07f061a33348c446e98e363122151c6f1021a0a8a1dfc3fb1d020efa26dc0af0912242c69784da87b30d64613432586e6364a113c1190dd105c65fd817101960c1c192822717660f646fe8d1b14b50f660658a5906860c1c52683591bfa208c52a432582e20c941ec8b8301960c1c1ac852b1bde290c1958ab497070f64192817101960c1c113939b278e37bc56f477b9bc22a921a1c39701960d0a192c17106e60c941ac8af2864b0f6411381710ef62b8c9cd837301960c1c2e583251bde0d545374325864a2fba571c55b0ff51dee1ec8227273605c4065830715ae09844708e071811172e06592910b96122491184011a81172e948868b1a8e172c1f280d189d6034226dcee31ffe122410f890b1fa10f66113817101960c1c1ec87d715c6380226ac2cb0c62373a1ecc0cb09a905c60b88a4886871a3426d85a482e3089c5f88171152a2a5c29f8a31116a2a220b8cd2104f22fc406583071706089c60e855b152a2a5c1c088e907b219dc38d84891d7610044858dc702e21dec1a186d51032063c8b18a5e9a8317142e54d2197e2089c6904bf19706089c5448d850cee1f5c54a8565152218f4460881704be1aea5c1c22701960c1c5f88c1d17052fc6065822709ab156c1cb8ce3077a1354400868d01a23502113cbf11bc6089c7058a5b0a7e29340658307148e1f8c52a8d77118e21c413490709c172fc46f180cb060e296c52b8a4d2772291a704c8c710e237e2703cae320e137be5c491010cee0884111848912163b5a6f1cbf10fa2089c6fa80cb060e338c08c8565117e231c4158871028a37bc0838de697e32fc41134ddf84c250225f8cae31bf1089e524822701960c1c6ef87e317e1377e6ef8a8897e32fc46f14ddf8a522e0a113ca490aca089c54448538b8219ba113c39701960c1c2a98ce320c2214c3e888c1117e205c4158e0701da2a44518825b1bbe3b6c1138fb49c0f1f4413e80cb1c07338c08c921d028d214e1cb87cf0aa6032c67183070232418442983150aca380c9d48bc49c0722ec42d8a7316db0de45b648538196338c08c8de71c0620ac4294de79bce0e5c0658c8f03120c1c3e783191c0b49043d482c89c07041c0a24d9384b219146c94e019c022b5c3238a7e9c0309841eb9071150537f652c8647148d37e612e83a49beb29545158df184ce50226f7ca4710f229126f5d42d1529379e1cb80a50142037c4104de39522238454b4b839706) (ReplayFast.packedGroup 6 0x191439a401f80d2125400f8a55003e01fc3b9807f00d2007c4f384910a520e0c2618a4a803f01a424a807f003e05c43ed80e515b105c600f806900fe059c24a8a2306fe069c2948bee81cb007c034807f02ce0e0424a84910a52288c2618aa0803f01fc0b88069003e1fc403f401f892214a400f80e50fbe2b7a072c167144e0e042618aa4803f03940b382210fbe28a43ef84910a5215041bf8b3d1c1e158408c80af117a41fc8e18aa715f229c4911862f003e1a2c72542218fbe2b72072c49102ce14a429f8561117a41fc45d907701ca3bbc8e18221142a25ac50942218a7e158445d907b07021dc433b86590e362cf46758119015e488c53a88df14c1039655184dd144901a603480e513ce01fa034c07f00d21f6c072822702ce13ac29482210ac614fc5144221917641dc514853f070212e2034c0e500d205c403f81670aca22f483f8a27144618f451293bb143904d651388531bda288a072c0e500fe1f6c11085290a82158c45d907b00d205c409a830f070a14a42a0856311762c8c26dc2891cf2296a072c07f0776088429485410ac622ec83d80e50269055e1fd8160826b15048828a4681cb088429485410ac622f483f8069044e05c403f80e50aa236e41fd84db023204d40968157015e3a04243844f0032021407883b3004a210c2ee830489b71d4446f8304844314a42a08563117641ec113837f0e7605640578119044213ac9844221844e01a4294868680d3089c0b8807f044201a44f3422180fe05c411380690442059c3ef8a28844301fc0b8822709b608823e0c0e3003d136e0b3806912d6159445e907f137901a63f8806909b61dce3ef8a5a89b701a459a85290a82158c45d90771ae61c6c83d931d023201a445e88df171501a63f887df0ee614a426d85410ac622ec83d837f02b2046445e806920fe2b7456f88b314e11dce2a085290ee6158a113c7c100fe089c4f347c180fe2bd411387db14b6089c5d285290a82158c3e088ba974b14a42a08563117641dc6b9871b20f64c7408c807f02e22bd411387f111be2c8e2a08a5514b2232c52249e782ce28423e0d07b24b6291a113c07f15ea089c3e087db17491f0603f82270f82279a113c7c1044e01fc57a87db0a522be429488e102a62c8a5d2c16714511f0603f87f115e9089e03f8af50fe21f040b387db044d1f0657a807f0e8a0c3c2948b3d023246241bf873b015e1f025c5d07f06092dbe32d902e96cf289c8618a0e96cb059c51342218a520e043b8867704f60ee46b5822101c630fa59ac529163d136e3ef84db0a522be66ff8a8489b714a41bf873b04f61dc433b84da92d70c2c1c285290cb20e043b8871b0cee23941d491db0b26161c00f80e305f101a61c2830b051239644f78069003d089e4b58a288443089c6978edb04423b5a577c5ed23b5214e1ae8a12898318f43208aee860b14a46d7417180fe1fac42981a700fe13040b88af914b6059c2b288bb20f614a4514854106fe37fc39d8159015e04645428745061e0c143e0cccd0f812be657c852911c20e040b38565117625ac5918b3502c12c8e294896b1bfe29fa57cc1670aca22ec294896b16460e0c57c8b35861e3412591c52912d62c7e6ff8a468983214c294807f02ce2c7c2608491092a2e9c3748b228983214c2ad84f70a522c7c29f8561117641dc83d807f02ce153c260896b0cee3b1c57c8ceb1afe1c6c59a4b49804a194c10a821303ae27140c68020966b135c0578732963f05c44298b1f092212546284b279be64fc476e4b1f90a62bd62ad84f700fe0ee480e485390a61f9c03f485380fe1fac4294161a0ee41ec2a78161263a2bd46b94af98a7e158c45d907b0a9e0584763931d15eb14646ca485380fe214c57a853f02ce14a42b188bb09ba25aa57ac4950a7e059c29485611176137451149e782ce25ae2948a2311c22842429c17114b605c403f81670a5228a4343c37f17dd172e09b916289831dc48c583811421088e82e8ff904463b82113cfff1fa2087c77141718faa01fa068cb2d092e2c7a03fc07f098203440b88ab31ea62ad20b8c1710ab60d0c0b6417197f601fc0b8846502e201fc26080d101960c1c2e586872736488c33b82268d0f156c23283fb1ebe214c40040d18d0e1f8c0684295801a0a52008c5c3002118961dc862480ff114403f491ba2a6375215ec2bd19251d0e1b38742897b0e1425e485389d6279a40cc35510311db61b5896a89cb1094272470f8eda335237fcd371235004e13580128b230e342c8462587761bfa1a0c6250e1d01be1a0806e8e9f0d9c3a740798d0201e2068c0d117f5200e0578ebb1afd1cf61b5865f0f61034603f8ab1098201fc06886870fa22ed42ad84f727a2293455a87710cb247ec33b871b14ee032c09987328d0f05c403f80d108c9172e1b983711715119654c8497155d03460688bfa878f0dcc1ba8af681a301fc26080d10fa24f4460d8ab481a301fc26080cb244619dc0688bb527a2089e3b88ab481a3032c6718119060e01fc2608a4d155e29dc554826120e221ac4158145020e04344298a6280ff05c4260868701a2172c03f83c7044e14fc24887d715f61d7c2948495097e183457a8bab174a2ecc645907f0ee21744463887108c918362948e091ab9089e3eb8afb0a5212446298bad064a2d9c3eb8b27044e4e5c78885c50c19)) (q (ReplayFast.packedGroup 6 0x69e24b856481a30ddc1ba8b3280ff22b4400406986ea40b200fc3a7003e01a4232807f034e0e4c0648307255e04c45578ba7098628d423c886920fe03440468ab50f9e2aca068c069003e11940d380c9060e01fc1c992af02622e9c261847910de228429f80d080ff01a403f8a8888cb0e9c3f1801f074e21f4034807f156a4f4429f8a8906ee303c3c043a7803e01a403f81a7074e2da423244c386ae28d223cd25307962d62232c06915690e9e064830717520e9a1e5c3a107960e921d3ca89156229dc51a83571dde0e9c9a941a797f601fe0b3806900fe069c3ed8ab4834f01a450d801f00d216b4138807f27a2069c1da8677022a11920d3c1a727a214fc2b188bb20f6441453b41a78a7e0c3c19488bb01a3322c554407f803e033426185ad00d2069c5968b330d3e1f54669811516622b94068807e834f130c03481a71bfe007c53b847915691a1e69f90b50119130e00f85ad00d21a1c50d85ad00d21194554852709851a1e50d868715622d4c53b468784e22ac42b288bb118241ec83b8329174a21146af830b03322abc5318a3504ca250a2d6c7f100d216b43ef8ab48b5b059c3f5801f04e61a8c03486870b59130e1c184c28b5b4e6c10d8b130e764e6c29f8ab1146a2d4c2d6856096272cbc8fd8b128e77074c9cd853f070e1cea343ca1b0fd64e6c29f86870ac127460c081e88b5b30044e885ac974b436450d455d81b615725c5c64118750f2e1338c1e80d30f2c034801f16d3032466444a5894a218a247c55301b610042474b4786b60a04086934a879701a400f80c9060e2d1c1e58ba916d2125456c8529147a0d5c7d28a7e96d3007c0348b4707962ea40648307174a0e4c06492af02320c1c294853f06ee2e242b186771176231c42d887116d229fc64e8a2e96d32e2c838819904aa256a14ad2af025604c40128307029a0a521e5cb4700d2059c5b4806902ce2a5c00f806902ce032418385290a7e158c45f882b14e60f2c33b8115150e0e4c06492af023202040a34bab916a28c25d4c39301920c1c9578131174f074c13692da852b269c14a8c8e974b290c1ab8a8506e22bca5c5c37705ae0c7c9a94b4780d2007c064830713792cd61bb878095d72bac3228b4696470ddc64e4af587720eec19449cd871a44ca4dec69104ea03348cf455f86b606040f4832f0abd01a60348bfa930328bc8618a828ee70c343a7476d86b2289a345c69f0229175624a85648b9b28c41328a90822b03349114069822a01a400f876d04e217343f38a268b9b1f6c2e683870ee60d143f3854115ae35dc45d907b0d16441454145cd8fce2b7a2aec691233d0456034801f0eda04545118a25144e0a8c3ea8a2885471254294853f0b9a157450a88c1102e03340038a0f02c3190444541158eda01a42948541022a05842ea82a31bfe15845178a7f1182190424a89808bab15042ea87d514862b6456e8641092a35dc4608981902e222e13289cc8bab2b7c5208ad71b7205c424a867704ca166a0b0c529003e058414c87d515f10a8e2948ad5150212542ea42999bfe2a0a0b0c9bd20ce2b7a08ac5410eda007c13883870ee6260445d88bd118222fc83d90771116205c40a910519d6357c0578243022a2a0453f849502c2488c1f68a7926ba29d208ad0771ae61c6c138907b1abe090c98e811919d602bc42a81d303960e0c3c7814b11be0a641518af50c82045491182652556298208ac64107061e3c0a588551096045257aca2d0bfe1da43788a368547074c51e8a6b05462aea14cc85510962b5451f8a6d0c82045613282990229279e06a8f4d0c6219940a08f83216200940628042937b033400349818a8225ae29485608edb01a43b688cb8fd6289a3b6c7df00d21db4403c7eb15bd1db62a080690a5215842a088bb20f644143b687eb15051db600f868784e222ec1dc83288b6b001c06f876c80d31a1c034801f0fb609c44038a29144614fc24a808f0b6a214c4c28a0e900f1f6c2a088cb12d641ec8828981061e0ca456c88071485260653f8807145d25ae45d891d1aee430c51e48cb8a821f6c1c381d3130a1dcc56c88cb14e11dce2a085290e774d6c374c8bb0ac11a2e1878e788d0f1fc4034464d942615d646c8a1c80d3007c03485750c9a419c3438a23141e125403f46878f2a0e1c2948d3f1bfe22f483f90c3238628f45178a2d0c7a36e4144830b06c20504977464da0ce2b545128981147d15d62ad879b0fee01a63ef801f04e201a41e180cd0d22488c26e8a29141e193450c44dd8a5234fc6ff88bb117a41fc86191c3148628bc516830b065112e60e9838726b62be453884918616004a034c01f07862b740348a3e87870e1c0e991e8844f0de40cd938882bb153c1fd928324464afc28c80af02ba0f0a0b8c6411e3903963228c8480b709fc02d407f8aea023200fc01f149a007c072817100fe069e55a87d5273505c60b8801f00fe059c50d417180fe05c43ed80e5003e2ad20b8cdff02e201fc00f80e5156a1f5455941718a82158445e8b3d003e05c453b907f23860464072801f00fe2ad43a888df14c505c600f8ab081cb0394293801f155103961c0807f02ce05c400f80e5034e2cb2072c171003e2abc4718935114203920d3c6810ee105c600f8a4d00fe1f7c00f8ab500fe1fc403f801f27a2059c3748a1a81cb15042b0406986be) (q (ReplayFast.packedGroup 6 0x158445e907f026a059c28787cf0fae297c54893551529143e09a816714be14a429e8561117a22745498a8b0de247aa1e8c167151904d629483d1060a1f6c09a4305942e0d3c5244135860a14a429e8561117a41fc3ef87d502690c16294853d0ac20d3c45e907f0faa0c121e8c3d112d6150458b87df0baa2cea1e8c8bd20fe2a343ed87d5159214a44e74161917e205446088170bfe006c91b87668177007c0b080bb0a520f44565853d0ac2231c438892d14850f4629483d1159614f42b088bb118e41ec42d8871283a11c45148a5b150a074c1c980c904da0dc4092824924a6066488d44718a7a143a1e8c52908e20a24565853d0ac222ec83d941d0a1e0f443c98a2919fe296a1e8c5290a7a158445d907b283a143c45e907f051228a452d8adf04da33fc1ac87a50c620f422b1c36703a616ac67f450f9c12158226ec289071e05344d381d506ce485c26e4471959611c4294853d0ac2296c45d907b283a231c4388a29137e499456c44718a520dcc565853d0ac2231c43889a514e102ee0b0850f08e216d42948d5d118e21c42e8872d0176183c51740bb8a523574463887106ee18349d182890a52174438d84650e7618a43c983690ac61c24186931f141e28ac05d89491bed1cee2948d5d117641dc4718a3c8c1b14a46ae88c710e2183c30686298a5235744638871278e4d4a306c7e30ac714a42e88721147d143e2388161003e14fc39d8377274628e2192ca39064a2b22238c161003e11c4287860d0a5217443968d5d117641dc1bb87710cee18a452381d304da08fc2b146298a521744390872d1aba18a445d907711c629fa314c7e315011836294860d0a7e14a456284951aee2e2447088bb0cee294483d826d11fa275450f460d8fc627a42e8450f88e216d40b0801f0c1a143c294860d1aba231c43885d10e421e4c31446fd8ab61ffa314cdf9137e0e9412a8a550ee62b52287c7e30a52357446388710ba21c8413c850f1bf2295a306c5290c1a1bf44df8ac48c1b09e46ae88c710e2143c6fc8a508a1f1e4c848874f0a1e4922238c1610c1a007c23886288cb3276c05d44718a52357446388710cb211c42948d5d118e21c41bb87710cee11943dc88079aba22ec83b88e315ad18a629486fd0c5226fc63c46fd8a5221bc4508d5c8c1b058400f85290dfa119413c85291aba231c43883770ee219dc30687b986ee0e841ac8a5911fa289a37ec53f0dfa1cee43786d791421b5a37ec37707420d6456445b582c2007c37e873b0b6a1ee42948d5d118e21c44df8a6a8f7314a42e887210fc629b239dc53f06ee14a45f846fd82c214a46ae88c710e24d6453786598a5218a61bb8c2e8b9b0d5413181810d360cbc14e45b58a52282c31045ad9bee0c3431490d722e9166e38486fc8abf117c70e43a78e5a41a2151c8df11ca0b34039914f25e507ae13281ea82c30e9c1518161152d13761868709242a4c7c0be859d07510586294801f02ce509456585611176230483d881715b228a424a87c9069e369457c831d14b602bc0478adf0fce001c56e81611485127612f8fde85470e9c294801f0ab614fc151816d151a158445d90771ada29cc294853f0ac2230440b814d071e2a4424a88e11492032424e8a311756190454a879311162a4c26e8369051237dc1868591233207644b0888089bb28c42b088bd1096297c26e82550abe2a2a26eca9109ba08fc33b85cd0b3513760e58a3106b617344e8449d892a14a44708a490a7e11840038677152a23a418e808e854714fc294816709ba158445d90770ac614a429f8561117a41fc2328a23092a238450880cd093a283c45a8a27054614463f38a24893b1244003849d144d13760b3853f0a522b1450f84951aee238445d8a5120f6441457a8a7a827b4b9409e449d90a637b223cc52914f6047c24e849515890f0e063808301e10e9e294801f074e0f0c3f88c3108f2158445e907f24ca28c486184b98fc62a521e1c3a704ea14a400f83c318622a5c5468a9308f2158439091fb0726032445d88bd117e29cc83b907f102a1ee433b8461047e256c6f58345066e06840cf87670eca17dc37386d502f212e495d82ed107a059428886e4897328c452f831b22120604757802f19cd0f0e0b382750a520f0c5658a2915ba12e426e88068973265c45d8af904ea16d425c832d15bd0f0ea1282750a520f0c2d684650ac2283c45e907f2186232a2d6ca1f158e13743f58ac8874f14a400f83a70b5a059c6188a97151a29241c086590ac21dc439688bb0cee29cc452838f0aae032c0b2848902320fb46328a8a8b5b14a43f884788ac711946b68a1488f32a5c5468a1708cb0e0c3e443a78a52007c1d3856308f2059c54b8465151911e62b18479284a158445d90770b5a454493d8a108b5b1fac54645638ac621f21d3c529003e0e9c45685630b5a1cea456d42510fa158445d9077115a2be451448ada3f6291c93d8a7a90fb295c563834f144916b629f91fb0ac222ec83b85ad24f6059c5c345ad82ce2fca232c46514910e9e294801f074e16b439dc167152d16b629f85630ac222ec83b8167151a49ec524456382ce2a4a1d3c529003e0e9c23ccacb14b60d3c51443a7874e287c5088a2508cb1c8432c43a787061f245648a8d14a234fc32c8b3d117a1c6c08c907f11be273a1a7c37f0f910ad615a834f0ee5) (ReplayFast.packedGroup 6 0x1e54047801f27360df45558997117622f4463907b20fe21c45598a89283a286c0a683d9060a2abc04683d7146a42445264305811e0c9400f837d15562a249cd8997117641eca0e8a1b156614f4604846f06e609541828a4c87b32acc5318d6715510e9e1868289029a11e46cc81d7242a1c0c2cb437d82ce4e6c00f808f064a2aac4cb88bd20fe0e9c1be8ab3143602341a78a35092229321d3c01f011e2aac192808f07b21f6c558437d8fbe2aba192c325011e2ad2192c325011e007c555808f14ee0d1e29f837d0e5a0e9c27d9296864b0af42948325068e023c2cd838f0b560da4144830d15124f4468787770ba116ae04793d1132e231c4388a8926b2298a2cdc53f0b56166c0838a1b02420e0c65e45ab94362a246988a628a530c9404793d1132e22ec83b8ab112062a22192c16706490d1e9cd801f011e12545558997117a0d1c559907f155e14a4544434782ce0d1a294c37712e24dbc3548770874f35b409283a6893b21c49ac4495a7a21254047801f093a2aac55a85d10e421f8c558449d981e2aac55a853d16691256047832502ce2a221eccab3065a298a192c2bd011e4f441924347857a023c9cd8325932e22ec83d8a1b11b62ad215ec01f011e2aaa00ec04100390a9613a80db8d22270206bc6f523d502ee1b3814d071e0c34144904f263e0b1490b9215057a05f432c408f864a023c06b80bb0a52007c15283470a7a158445d88c720f62294438941d19ae0f643e880db14aa12546fa43d98fa20e941338a22868f1f4456284951be10a962948a39132e231c43887d1137e28f206dcd6105c61a7c06d811905490c9604780d7017614a400f93c707b20c9429e8561117622f4463907b20fe21c4a0e8b6724a6260439f87d71da21a7c1a3837319ae43fc238c26114790c969e3839b0ab60c945288a391592430c494887124a61f5c06c8a7a87b3023c06b93c7073602ec294801f0ab60f641cb84710a7a158445e88c720fe21c49298981093a0d1c06c84b384ea0c1224ec3730f0111c61cd855b077a1c6c2948ac715923054400853914cd0f669e3852907b214f42b088bb117a41ec83f941d16cd0f6650f83c98a82305a1a3d22d14550c162ac83470d1e03244ad82fd19c5023e06b80bb003e023c29483050a7a15844638871137e0c14294853d0ac222ec83d941d0fa2288c89e847114a90c16833830514a212546ef43058fa22b12047c0d7017614a400f83d9011e2b2429e8561117641eca0e830514b244f451343058a5214f42b088c710e225fc56b408f803e02ec06b83d90a520d641e4853d011e158445d88bd118e41ec83f8871283a4ecc32386e7093a12cc1828a23227a11e45c744b38736156c400449d8a5214f42b088c710e222ec83d941d06b2023c511913d14aa0dcc4d28a6a8793007c05d80d707b2419c5288529079221a483f8b8315890f261b983c887b3127456485390a5214f42b088bb20f650744638871144e44f452c83d914dd127624e87d70a72419c294853d0ac222f483f8daf06e6302224ed0670fae14e41ac852914a20dcc1d088b110d111e60a68d99061a143c8ba4453918e21c4541887914dd0f661b989a4860b15841b983d8828f0c2c2b9413588a6218206bc0d70176007c09a8a8d0a5214f42b088c1102e051c51887d11522125432087cf11162a4a0a3c529028d04d60b380bb01ae04d43ea80bb096614a429e8561117a41fc45d88a520f62d9c0908da5015e0c142d5413581ae02ec3ea80bb003e1f7c09a430585c61a7c152c4890e360fb426541478a7a158445e907f1bd504f6533810d156d04d650f8ac50a8235dc45e907f13f22b2206bc305026a11e41b380bb0a52007c5fd849d151a14f42b088bf105629cc09288891f62018409e826d022e051c0a2807b020e0a9406b85b50bab07c44b245b5872e05343ca90b1189601d43be91d4854b0e5c0a682a50b3f1e1c3c293c2827b0e5c0a687950b3e074c064813c8b3f045c2948a8d0a7a158445f882b111a051c03d859f239a1e0c7f081b31f85167e03d87870f0a39242cf449d8c1a02ec5fd8559072e14a400f855b0baa09b408b83190c1e14f42b088bf0b6a20ac092862900c2051c0a2807b020e03b439d849d27891cee0c5820109e20fac49f462981ce338a307cb99185630b424a816182c215922eac0bb17f60e5c0a68795003e17540e980c9027a338a2eac01f0c1a02ec5fd8559072e045c54685290a7a158445f882b063216d40928147028a01ec08385d48b6b2fdc5c385b517f1183629c80ba8bab473424ed2851bb511e60b380bb20ce11e4259849d142a049400f813b07723ca424a8a2289671f7c05d447982ce02ec00f87df08f2287a24ec529069e2c7a182c0bb0f2a156c09a8289060a124467f816c860b127409a801f151a14a429e856101760e4429c84b30f9e0c142ac8a4915222a4c2dac49502c112ce29c85290a7a158445e907f05120d9c182850f1522125454a8a8b0c7a12cc3cf8a930dce25ba182c5290609143e3ca83671bee07541c88289029a485c0c58189049616747688bd119c5127609a850f061602ec13b87d50fbe059c2d58a11093a288a2d5c5290a7a1f241a7831d14b2023c52a450f826a0c2c05d82770fbe007c5288ac5093b125424e4135826a419c05d43d181be338a09ac0bb003e04d41e885290a7a)))) (q (q (ReplayFast.packedGroup 6 0x8240b3805a89d70e4c064814d0aae358422384eb04a508261048a3a8b5b09941dc8eae84130824510432fa4b620dc49a8b5323222efa104c623041205b43f38acf16a629f2104c16d06ca16b4144830b0fce082413886230652243c31b832f1b1a1b9c227d17f159d0cbe55682650c823f92104c16d065e188c33187e7089e4df4104444f91b6454483c844e841314dc3c9854714a62b0c22381cd0d02153c10489e08f730464499862f10a24d12331c16d0b5a188c3f38acf06160a241c291511cf223cc529825b0a8e294c5568ac3039a1a0432092ab244227845ca8a9e8c470cbc56945ad82da16b4534827102260a7c1dc82651df516b60b683bb077229a4089829f26fa3bea247c12124410826057820882930524300849322e620b223bc017001a45a202dc05b151d0cbe02d87d5151d016e5668a3b00b60e6c3c98805029a16b423b80c90c462ab429b832f0a3a198c24785530e9b111c23d85230952146a197d34f072603245698a7d14d2352c64e8ac310d64abc415832e88ef16b4922862308ed1c9e28e86518196155c393447788ee19444334727a392246c389465184ce2b4c5298d2514f9188e31185370b5a20143c986510d77032c0854651872e094a311c05b155916b6402805b155a14dc2d685fb81920c1c2ab8d61088e122c09781290e261ce4869833921920f7444045d195a62b0c6b28ace8b5b201402d8aad0a6e16b42e6c38f0196155c1d88447091604bc09487130e72246c8bc45ad900a156402d8aad029a0e6c2d683690bba13963c98537029a447c29180cb1a9a122c7af88432192139413e80f08b5b294c5348cd710d620ac1c787b88a3b2e4c3ff450d888e0822275c52309ae1c4a247c3930a6e1e4c129c55704a511de9a78c9c889f32049338bbe84a7053422380cb0762148c5008f5e841323ac0f5c54f08f61c4c48d8403013107061b485510a6e1e4c223810b11d603040638739003245e42398d4f0092194402585d10e9a1f343d48b288217154429b8793088e472438988eb1826100c39c84771a9e1df43a684a90a3a1432084c555019a4c3204cc73922f101f63318cce80b72b3451d805b06ae1904133820900fa4d3c0848ad314fa032c2ab839f0cf6219c434886d1586224440b8d2514a60e4c55c809907f6042c243844f104102662968d610262032c54f849301321aec2208677091e1c52085c4eb07f602143da876f087904261ab8ad314424c5c53e40998926330203ec623071e082402d84510f2620f4064830700fa0da41448709061a16b43d88d0f0a0e059203ec2670c820d5c4ba8ad314d22b0c1bb93710a864c04433886910da19dc33c867d20ee212c42a88450f7a1c9c2e681eb0302042c08480990d36072c12981990382070c03e85fb101920f61ab863394a62b4c4c4854310c1188e104805b2722188c144830d15a628843198c9d071a4c62311d39104ce19041ab8a21193a25d45698a6910d2151c311884b10aa26bc693811b0b9a07ac085800a879713ac60e42098f9e016a056c37514d20824561405b959a28ec41e83570c82099c02d934f073e21b440b8acf25564d3c1cf886720ee29f45698a9f0e4643d433d87bb14a61964561405b959e11446b8883d1442099c3208357079629f4433886910da21ac1b8885b10aa205c415881525562a7c53e8397029a1e4c06583b1182621f4534836911122b0c7d8806100b63bd48c980ad0d3e27f4701827f020e160ca098d49059522260658c13072e0ec42ac83fb25ae234424386990ba219b422785b70b8205ec042843880b729f45618fb100b63bd243ecb47157120f651d8acd159e099c41e8d7115a628846b288619a9a2b0a41ecacd147635c456782670c820d5c1c88793074a21a4435884b1056205441e83690512288406583b11bee04640e581e902fe27f49358144907b29a41c8883c90a73534510483d84ce0e94435882b14421ee606583b1065f046414f814484130824695430984ba0dd49b8886b105621a442a8867109e04344fd8145065e09fc08c83088eef0b14467825d1fb63f9422c8fde8ee7151c980474f8e423c6493d4043868a0a34021473b919a0e82354c0c700311a3e298863d04d2331a33dc37726ed196633b81148c6f1ea495d463394a62b34311d2451312151c510460f83ae48d2306c39121c60ea457787cc8a2709b40e9839506d6001c06f80c50ada428c6aa89dd0ca6144c0d0897a8ba31a4c1d7877d0b731d3449e444383aa42a20e8c4430cf618cc0e8862282eb4a1423c861682e705cc0ba885e85b31a0416c4135829615142538134832f1a040cb42d992662144498885d05b112962a3814b0f1e12946bf45b584da428a125c24b0f9916ae14482ca8b3713a49194529a54a4ca223cc36b0cca16e43d8445383a60e3431b430588f2023a15ec16727a2114a047c2bd273614a404783051566265c4638871011e191c5444305811e0c1453b452982ce166a229c08f060a14a21bec32508a61f3c2298305011e007c1be8aab14c629dc1408a8906e221e44338ab110b63bd2229d39b0b360c1404782bd132e231c43881671512114c3238a768b370c14047939b0a53286c6ff8a7686130e443e68de906110c161828479864a023c00f837d15562a2429e87d1155e09a49e8846e87b3298c0868aa886fb1f541924305864a) (ReplayFast.packedGroup 6 0x2b426e87e3013a1c240a6836b0f26041c07e940f020a0fac07787850f0e0402082c0ad00361c2402d82010f260dac003814d09ba07d407e940f0f0a1e1c08386310fc6027401d8049020310fc5568acd02922a7a07ec0fd23960444006803b03464f143c181ae818702947bc40bd81ce0592056c05b000e006c091865f015a1c143868224815b016c003801b02461f4452980ad14fa0c6413c865f06d61cf468b85070312030c163833d068a0a2c10a80bd01420594410920b0202308412e8fb28187006c02d812314a602b418c865f04f2345c155801b00b6197c13c836b151e1ddc55640ad800e053400d805b06d61e4c144838f1bee485c0ea80c3026e02b40c48d6f0b3a0ea42f882fe815b006c003838f00b605341b58289242e030c09b87931bee075413c865f042602942ce80ad02ea04142b941758bce17b420f410580361c343828007071e016c3e882790cbe05341b58c9705ca457c8df86d4815b0a2415d8111075202b417f40c38f260dac6fb81d5071e0a2413c865f0e7a14242838145031216740b280c3020a0adc4f782fe828b084c7a780a5039d048e003809d0ffe05140918319022e3ecc9058a7c8247001c3ff8389029a006c02d836b0512143c90b8123043a0b2a091c05b00361ffc003850f028a05d410980a5024505d602d87ff0c6216840038ed10cee02745478acd159e0e942ff92fb10d9051600387ff01da051408b83190c5215641c4805b029a006c14a87ab02ea0b540f882ac85ab3814883803b27890a563ff80070c520e240a6801b00b60dac14a8189040207c40ff9413134e142c145829d817a034c6e04295800e1ffc2ac838900b6006c1b59251058a0b24088803b014a1d0c3d68175278905163ff80070c520e2402d814d00360dac144850f242e051410ec7050e1a165a0a2c289023202741658107028a20ac43583a5151d073e88380df02c9048e88383d0800f006c02d836b0f2605b413b800703a6004c1c389e6800f05b400387e70fd61f5453e812315fa2d145a182d91681048e5678b5315a5001e02d801b000e05b413b830b0fce0dac3f585e30faa048c5a08afd1f1e2d0a091c01b00b6001c18587e70fd60dac1c2828902461b9c5668ad3089e39e4487412386160a24324931f220e044431788df015b005c24f40078f2609b40039091018a235a04ec3131736097c619401b813a059c3f3809d003602b45e48be716162d4c3ea8bea815b006c05681ce8037016c04e801b0a260e1c0e98277000e031446b836b08a62b4c4ee8b49034249a4510401b813a1f9c04e801b024629a43ef8167039f073c569412380360274056812317922f945f58167065e2c2a091c01b013a048c0b381cf8f7a29f200dc09d0fd6006a091c0ad15a5006e04e8167015a048c5ee8b8517ca2f9c5f58b0b22a21a045f19221231604644998935102e20dc67580af077e2f54249801a824702b45678aad159a294c5108ad322a2151c3408ac31b52488449789350232227441b8ceb015e0efc54f84bb157102b63ea809d813a073c5e7805b04da074c0918bf5015a30dc0b68d4b01920e4c61482950491073e534805b013a048c53e826d03a605b406483930492066495089868247016c49c8006816f033428d824c815b419c02d409d951e29a410e87e3043a02b404e87cf15a61e3c3af8355171a2b3452989a513121a04130886710d221ac2819077109e21541f9882b0f7629f45568b110e521cac0e881cf053e0a041aa879b13420a742d98585115e20a447f86f7140e048c16a80b70459089613c80cb0d2a0ba44e186d4843b0894056831502da2e344d2886700b60a7c13c81131df6344c6888a5306aa032c75c821d061108960568acd14a60274510835504c2247c433831502260a7c3ff81171df2044c130829f1df634446898355171a039c75c82250613217c1408a7c815b02b404e805b0cbe0dac510838f04f2032c416812f02520094109821501e200f44e240ad951e02740568acd14a61ecc13083a510ce41dc9338309161635345f1430986aa18cc51040ad815a1f3c56940ad951e02b44298a6909e2044c14f831b1e0502b656780ad0a9e2ae45698a5314d21d4418440ad815a0c4e1348acc85b343d412f82d882f302a4694405b9476016c3f1805b0fd62a3c0b685d1159e0d5c42183770742219c42d805b14fa1c8c0bc8a5304ea44320bcc35706ee0e84433907714fa1c8c3dd8881043619dc189805b019647bc6e18ebb0912160c6eb844d080219b40bc81370da2458c2688b2691030ddc1ab83a110ce41dc7c98ac290fb0e0c3908cae901b09d434888d2816702fc8ff40b1816602c440648618a9e20f647587388627016c3f583128f7b4acc5104313947629a4547805b0f7a29f4140831302260a7c41e8a5304ea098c77d483d86b6335c434885503020a723dec05b0fd62a3c02d87bd0fa221845bd82750fc60ddc5aa8355063620f439d937315d1218602d87e30ba3016c3de87d102da032418382630ba11ef654787bd0fc6016a3dec7bd1087016c3e88ad2907b2d545bb86b316e520b606583b08f7b2b3c1bb924502da0e8443390771f261ef46a68b728f7b05b452987b304b235342e8405b80b62b323a6c98d21024642331c44722d5188e066854f0e99178e185828927ca185c94c85e311c9082629b872680b7)) (q (ReplayFast.packedGroup 6 0x29846b483d6835f023c3eb8a6c81a70c9404781b114da29c40d78a67068e29743f180d283630dcc0d2c0cb0aae47245378a710cee06920d7c5370f26154c06584470e2623ac20181eb0e724d1a0bac0a90cc24fb427a408f811e06c41828175035e1f4452a8a4f0a4e0704528853d04d211ba0d7c1750736156c52d8377149e149c3108357145606bc0ea417594b20d640ba8a510a7a079e4c78a4e82eb05d452c81a9148e31a452741b1860a023c1cd8a570362294429e81e70a7229541048a59020a34d452388bd074e41fc0468a2a83cf06c4528853d14b60d1c52380d306ee1f8c6048a588363229c9488a4706e206c41cb87cf0fae296452a852b180627b451586e7022106c64538a4706e2296c52785270ee219dc065847a81a70e3c06585570ca21c4c2e6882d239217ac069812928321a8439c862d055e42a41ee859c8223154c065871308022e740ff40bba20e006c01d82af01e2199c13e408f811e0c1408880bb073606c410481e70361082629b83690ab20e5c3ca814d0196472412983af0bba241427241e7838202ea0d8c11103470e6c2ad875f100104c62ac839701961c4c4168ce111cd044629c80bb864a02ec0d8849501760da40d140bb8ebe0e6c571408f81760c140478179060a023c3e793df0fa20dcc088821d158e14f40a290fe82230704047c08f022214e41cd855b100204c4104852b074e0dcc0f38a7f020a2b12104c52b074e0e5c1b982250a5629fc6da820913d9079e13089eb198e1b9c31880a90ab20e5c3ca80cb088e20b422182530c1e1c4c2458e9127f2142406990d307b6315c3be81e70dc9089e04081c6844b09844f58cc704131b9c31881ff8152032c9fc8c8e82630e9c1cb879515ae2a0c130907110de22840988ac9132e149412941318aca032c10441118a7204441b98adb0a5628fc6018ad48223023c0988373043a07fc29581110a7a28e46018ac483ff2b2429e811082630dcc6c28677026207fa10ec25908e107fe1b981ff14822b5c64e886710de213c45091590aca02bc104c497040f338455241ff84b209845bf4131872e032c4168ce1025604c439c839b04fa03c4043803f13620aba0d4c397060e36e43a8813317a102ee0d480ba83ab14dc334851c835f197c13c80c306d202a448284f50f223a445b78dbb0e0a0ae40eb83e9194e18240d741b18736156c10441a983520e6c2ad8209060906a61b48305034714dc95a814d0196155c1b6417b8a6e0db495a40bb83460dcc0d8830515be2b74295817b1596265c08288bd01762a120bdcadf0a5602a41cd855b0aa6229c5428db513da18c4373817b019647241e582af27f245341f4417ba52202a41b382790f222dbc1a281d703aa253c01081a90bd605ea0f4c1d51ead05ee2a98367042a030c19f882102f6211c27341b1860a06c42958373039f032c2ab8c99239106c61b9808f0a7e032c2ab91c90cee34b449a89ad157d06a60548661055e13d413c81a90ff6181c3b78779128e00820d7cc990351068e18280cb06e64a9c33b81a31482290c0d2c52b0ee1068e33b837319ae219c4379077109e22846968adf15ba14ac4cb8acb114e089c54241898a4e2ee20baca591ea6296a0b2c52b14dd05263909296828b149c55e41378a4e11ba091c25d0cf504469e3875b21fd02ee4e380ba820f322c5dc41058a7a0dc46044101815219842d184f481fb17e433e896681f71bbc3b2890f1222229483f84c6819f1e9c0f440938776024c54740ad9252027643889be812729a40038ad104aa0e94434907f07aa2ae202dd0311eea06c47e3404d848a39a2015c08501060062003c05b02f2001a00dc0fb2261001e02d836b0f26006c003814d0056074c136823f01920e4c2d490b11986092406a80a5004a17b40398653019e14a428394128057001c0b380ad00b6006c00384dd0fc60274384836b14a629f40cd804d01fa00ac46783eb0e0e19942838211067e0512015c05b06d6006c056800709ba1c243f1809d14a629f40cd804d01fa04140838101121606948e785e703463e24039809300561e1c9ca402b9fd23f6c7918efb1fba00ac7f5410182023eca083c111056e005c951410580b60dac00d80ad000e137438487e3013a294c53e819b009a03f408282c90f0e1e147db890b1f12024c21d8a9e820b044400b828b03460b14080c7871f6d03f600680a50312068c1078fb3068a1e14165803b1c69013602d8007003602b426e870906d601345c9850701fa04040f881ff119e041408387870f0a048c4858f8908764f8c54f412380b60dac00d8007015a1c240268b930a0e03f408081ff09ba294c53e81f1119e041408387850f0e066c077843f127e38ec0408c44820f006c5c9850b0a0e001c02d836b0e220cf4145829d017904164678a5314fa066c08882b7002e068c7e38fbf1d26118c55641018202441c16582c901da360a080c0bd067e479a07ec0ad0036013402d800709ba1c241b5800d014a06240d18217068a45d4165803b0b3d013602d8007003602b426e870906d6080407e82cb067a01340d180731059013600d80ad0e12016c100836b01fa0b2c14580070fc613743e782071c0a1e1c19e804d105a04048b88c2700cd040602d801b015a080407e82070b3e3812026c82d00c2309c2e280ef009903f602d820103ea199431880070036) (q (ReplayFast.packedGroup 6 0x7c2ad87ff0fee0d841c38271077214dc14580cd00fa14dc146919f23c6090c28d8e8121610a2e1448361264a1c141458755034218bc166932285170a241b082a283b70a5c00f81090ab60a2c14b801f0ffe1fdc138853700fa188c066814f03820bfa096c28904e20e1c1b088e511be06840cf812d03b60bfe39c802680fb161c2c4807c851b0934124869d0d2e0d1414642e58512273416cc003058905d61828297003e487c0ba42d58826415215bc52b10264452156d1990b1d0aae3bf82c8853b155c3894299868a0cdc98f4175852e007c9878297003e059c2ad81750ff90a5601e8e18851b18dc33641758f2605d2145c7950f261fda129c345164906a613681d306ce332a0bac537029b17ec2754127824e3d1200fc01f035202ec047814d0fce05d40d4808f0176007c0a687f10fb61f9c0f58997117641dc5149267144508863ca855509190536110837f1a560d3c41b89350a4e1d6c3f587d5029a2b02116c3bb21a9088611087eb03d6265c45d9077045a289493d8a28845b1f7c110c221044a08b2110c2210a56265c45f88151446287451286ed22fd08863ea8a2684131a3424441758eb60d3a07bc867137d007e00f808f035205d407b87df0fd6287c18280a90cc22b24565903d1a7e06c665588ba81ef02ec0d4801f02ea023c3f58a1f0fbe082451c896d15922b2c07b87f1158d05d605d808f0352007c0ba8ac50362287c182820904423724565422184120dfc22385551c1e3c446ff80af023229ec24587c311bd06c60bc830482eb023c05d81a9003e287c2a08175158a28e4564808d0dae249a0bac37f0fce2b1c5628a39039a096c3ea8acb16a61a044718a7b0f7248820b0d07f1765007e0b081a9036202ec1bf87df003e1fac3ad854f0a82383c2b080af1176338465581750fe2150456f8ac10442278c52141b18176094c295801f03620dfc0ad8f11015e046423d86770c0a14ac3cd855b1bfe1fdc4a98a8484a706c400f815b015e073c23d875b0cee181456f415b86fe15040ad8e0f106e149c49a8ac123222aea0d8c37f0516007c2a787d50eb61f6c2ad8e0f1e2202bc08c847b19c2257427b82530a8237fc5178a7f036229d2145c7d50eb60dfc788811912ba0912129c27701521f1c67842458eb60a6207bc35f01ed07fe0ff8a2282c306a405d808f02c21fc43ed87e703d608b65148dc9144505860d480bb011e289400f81610fbe08b4514853f0fd607ac302867710ca05d4117ca0f06be263c50e422d803e1fac0f58b4d0c0a19dc3e0847a82c3288c122822d003e07ac1b08a25141e289c13b80a905823724514838b0aa228743768161092e28646708865078602bc33b86990d2633c42c5828d0e8e12a485885b916ae072c11785610a02094c3188ca50f3e0ee4491889f12c9094e13b80a90582390c15780c305721e74217842d239908be37688bb117a213c83f8f470f3e0c7435a822e82c337240b08a28845b0914511822d144e28a408bc35f022d08b612d81df003e07fc48e8927109e22842b284971432338443280af0cee45641168379033236fc50a4245848a007c29b87930a9e111c0e788eb018e1ce48bc8669141d09163ea8a23039a007c12d81cf015e28a429f908281ef07343c6837f0a82052c2b08f1123f64a5c3b8873511761c7c38e86830c86217c45780f7050d08a60e68257045108962938a1c841314ac56441ff941e023451341eb8a56149c59c40ab8152110c223847b23de4a0400c84010155065e31f835f032d07a6054821283cf030424341d58a4e2aea0e7c54f0f2614dc085850c8383153c8d841b18a56023424b90c4820f149c52740bb948a023c05d81a90fce1f6c5088311020e14ac2a08561036222ec188838509b5041e2a08bc3020e41ec6b18b91070a23c20d8ca1114b220c452340bb811e02ec0d44189876a484c70740bb94ae284405d8189070a0a241858541149e296c5b18c8a8313291c5a98a5a817728443ea8541031237fc52c8a4701760c743e48f111b962942083c8bb020d06262958188835f27bc31741a9811e2fea098ca2b04ce295205dc1e714ad023e0b380bb011e2922095c1b1060902ee0b380bb011e297a08bc63f0e69034e2ca8569239902ee069808f02ce156c18285390176045c1048800822f0e5c35d811182620ef205dc3050ab2032c8e48699072e20b4223848700ea304c3ca80bb06ce02a40f483a702225064129806119be14248838c570ed632543be4111a522377408840bb8f9e14e40b380bb15222a545188a8b151a023485a8cd081770c142ac80cb23921a641cb882d088e121c03a8c130a72059c0d4929119c204ac2698ddd022e1df439c80bb04fa03c45a7808705924c6c0c983f8834b42c45ce40d3811e059c069417b8e422a02069c3250ab6034c54a83250a562a5c1c081ce829b0e044718f9315a9034e29b8369029a032c2ab817b0e4d023e04780d31489068e33b83e681a7023c1be81af034a034c04781a314d6299c130853d026f04dc53241a38d76068a0d7c1a501a60e6c3af86fc834b069404781b106f90696047832506e605340d28a710a7e032c2ab91c902f619dc1a9930081a7023c1be80d3035e023c3e78a6c835f034c04781af03620dcc5378a6b14ce1d6c1ac826110ed06c62ac80cb25a506be069808f035e032c6708a6f14d6) (ReplayFast.packedGroup 6 0x2743eb83c3034e081e9878304834f0f0c1508305013a032c3e7875b040e23645278abb06e60f5c18487cb10de28dc31888a10152265c8bc8ab711a2069c54d420781960c141188ad7043a2b240d382068543027415b87cf02172a5446c8a8a813b0a8404e810b0fa22b52085c2a1064e027419683050f360424065821d02162b1a196c2a1028a0c9c1aa8305013a05e451f82670e322892193c2a1056e2a4a150c3c3013a1e6c3ca83050a6e05e419682a106de0c143e883a30d762b12150c3050fa20cb419385370f361e54150836f86de0c14065810b156d0dbe182814d04390a861aa810d0de20a8428084b7114622744d489110d6e2cfa193c35515e61594a048327117a21544fd8a3704ce2aea196c2b715160c1415b83a30d762a32150c52706aa322c3c088bd064e215415041118746287204ec305056e156c08883b506de0de446c8c6d0a5604144cb832d013a231a1bcc8d9056e308a1b7c3b511b20adc2ad89130e362a2c1bc836f07790ed656d855b056e0c141da8ac902230f0c1cb811087872fec15bc2b7077f042418243bb877e2b22196cad7065a2b5215bc7d5056d0af62ff8a56856f1f7c15e801f0776023c05d816514d6284c5378541069e0dfc53387db038229b40898a650d0e37fc70786ed145a297405782b704ee02a40508d8101e218c4197801887771f6c0b383bb11b22af43db8a1c877f2b1c3db8a1e8777007c3ed8adb022619d455f810d0de20ee478443b587462afa0bdc17b13d10ec6071802e875f14dc3c99347088e070443043a9819a24ea1d3c691101a0334a0b431d821a2a2a0bdc17b15ba1c94542421d811e041429e8305043a15641cb8231132e334427d80cb0e260ec452783ed02320dcc26288ab134908c61aa88bd118e215443889a5074a0c9c1b98255026229640548230843b023c1aa853d060a08743c0852707ce19dc9808ac0846319a41098231120904ae054866906d616d2082c3a70fae0ebc082812b0a7a0ea42958561117a41fc1d387d100260ed43e4831d0f461f7c5e543b58fbe2c1a1d7c105025614f41d4852b0ac222ec83d8013283a284a1d4c3a70fa204140098a6e874f04140958013142629c423283898a4e2992122ca1314e24544536412b860a0914082c3890fbe2fec0b383890fae04ac295853d0ac2231c438832d07122a4c08289a515020dcc2598a56871304ac295853d0ac222ec83d832d07120e543f88a2511b62b721cac3a90a7a1584463887108ca4d6450b438982ce04ac295853d0ac2231c4388457060a487c0a48a97043a26920a4d359151504ae0a487d10256289c69887df152904ae095814982920e2425c87eb15be059c51383830eb61f221c4c1490a7a0c141aa8d310fc62b7c51381a3260105261ca8149074e0e241d4ca971a6228a21d3d21f06090e8e29e8c8b0a4e1bc48d491ea829305241cac7eb15b62b7c8a88b6487130e248a88d3115250e2650b86b31449052629e8149152e0d5410e878104d7149c5604149897e09ac1c08149028a149c3598a8a829314f42b08149118e1274549426b84d629221becaff1606221457b4379934a422c8e1436d8dba0b421a9c0a10d510d1e1c691d6868b0d842f14337868a14a2197c039263508a61bc8228862b000c4f240d78a5e035a189c5930b950a2e1ba828a835302940d441c1818e070200fc297003d0286050844286230d146e0430984c213fa16cc52f0d910afe15f939f03ca3a3215fcfa10aee400a09ac78d0dda04d2158c64517150a8e31f8c6a851b173c668428b87060dfc5d0426b84d602ea139cebb12363d7a135ca510d66295a122d21f011d08761b9837714b504c610e8130845f029c7c2417b8e5a05ea10cc2d92579076e5c08b7082eb111c8574161866e474a096cd331515045e8ec85ed250103562ac83a2818b0afc10c407d8a562b6a021c795072a03541b3826d0152010c16089aa80870d9c0e9826d015202540d482151aaa010c00c4013860a156c14b801f02ea01f40b6836703a60e1c009826b01520b04158407d818a04b408b807d052e007c2a0852b0ac222f483f88bb04e61fc40b087df06160ca456e8a4325722b020b0c7eb0a8214ac2b088bd20fe37fc53c81db0dda2a02096c11700fa1fc40ba87df144a05d4514853f045d045e03e87df022e01f43f58297003e09cc096830b0a821d6c2b088bb06522b7a096c11700fa1fac122411780fa1fac0ba8a2680fb01f4182408d8892182a03ec1750ab605b4046817500fa1f6c145811714462b5c56c852b08ca2b1208bc08d00fa1f6c56c817500fa0a2c0468a2307062b5c2958dff1e22355c53f408d80fa1f6c145828d025a02343ad8a3908ca290a046c12d051a150414581170eb62b7c04689271142322c4cb8c6e822f0a3403e83110516150414b801f0eb609c408b83290dd1045e08b8244825b0a340968a430a820a5c00f838700fa0c440b082891cf222ec6458a3682c30a2c3ad8ce4825b0a3403e9291052e007c0b085910e8a0a8c010879902590586145875b048a058404642a386c21c2c4da428d82ea0a3450781750516045c513428d82ea28a2145c07d0fce03160ba8bfa817f41f42a6407d80fa0c12051c0c50ad902560ec80bf0896028c04a4043818a010a03ec297003e042403e41db8eb609146ff8ae7145d01f60ed8175052e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dca1e8c01315850f360098c588797004c61443c9802631da1e1c01318e90f060098a20877f004c59543bb80262c2a1dac01316310ebe0098b408753004c60c43a380262d521cac01317cd0e260098be886f3004c5f5436f80262d6a1b2c01316f10d6e0098ae886ab004c5b5434f80262d7a198c01316ed0cb60098a3a864f004c547432580262b4a18fc01315590c3e0098a688613004c55c430580262b3a16dc01309310ade0098bae8543004c529428d80262ef2135c013173509160098acc8463004c63e4225802630da10ec01318c1081e0098c8283d7004c5bd41cf8c3e327a0d8c01314fa05ac0b481cf14e606c450a41d58a8e1f820e7c01314fa2a143f2801314fa05ac5398a8102d228540e78a47019a454453d854903aa1fa40f5886720ee07fe6bf89d3231507ae0098a7f14fa05ac4df8a7283ab004c2b88a7c839f004c53e88c90fd229fa0d8c153073605b40d881cf0fb22a020e7c375213a29e20d8c7d31505069e2a38375023e4c5c882831f25ed0626514941d159505960b281bb037a326a0b2ccb9037236220adc5b7055105263cb87990041051619985da827b095468681e303ca3a1209bc013153d04ae85591c8822348dc35c410b81523672083d09d153504160828b090dda2c3a082c6ef1aa502ee05d8d87206902ee37388b71b0e40da026c04d0176416420c9048817710749fe409d966e2d2a03ec54b0a4501e631f863d16b9007e0e983670ac60bdc1074013802601e400f807d01760c1203ec07914d6041452f807d02ce284a03ec07900fa059404e8a7108ca041a082c07900fa29bc04e8a7104d225c203ec079060a007c03e8a6b017704141d48a6680fb01e403e8a5f02ce01e403e8a5f142602ec083ca67013a01e45388383060a0e240c440bb80f202743f3824480fb01e400f8305025628b429b8793013a29c41bb8c9d10ce03340a6907b20ee284c6968d2b0cee11ec5334079817614fc03e8079060a007c088810b02ce289c0f5810706ba1cd42b08631117a04f483f87f103fd042e03c807d017604443ad8079017601f4088853f02150446088813702ce089209bc13723f6059c288413782ce2852088c111060a14dc3c9801f029a0892088c3050a6e007c3c9853f0ac2231c4389359029a285a05dc0bb00fa0c1429b8793003e027409b407d80f201f4088875b1bfe11940ad8a7a822301f403c8c0d0fce150404e81490222056c2938a7916a605120a4cd4b22a22a02088ca7b13d20b6a03ec07900fa0274542883115bd01f600f8305025615040a5809d150a290c1408dff1ac60dec08f835b09fa20d441b8331135e21740e58a9705ae0e1c1388199140501e603c811100fa059c2ba8a26827b02a42d34107944a081c513407d803e04441388079020e14fc09e807902a6041c088807d07761d6c0ad407d803e09c429f807d027b0c3c19488bb0eb6158203ec46522a201f2088c079020e14fc3ad810b8216158203cc01f060a04ac03c87eb0fce04440b38a1d141e2894511810d0291044603c801f04e20c143f583650222044c29b812b020e433409e815b0a4e07542d68a3682b70e0c0c48304827b28e409e9387158901e608881070a7e007c5fd9373151a0ddc55b807915190446083815b0fce069c0b381111449069e23291510289056e1828537003e17ec04e8395198a34c411241078176027400f83050256290c56081cf020e2a5c3f587e715b22b740a4c6f1122d04de0a68a28820f02740d3801f060a04ac521835b0a6e0f242fd8a288177027456088d915bd023e38e8444803f007c0b38107013a0c9405d8149003e023c0ad853f14a20ebc0858c8b149d041e08280bb803e059c0a4809d064a056c29f801f011e041c06583e70cee04dc40c9301017504de04e832503622942083c149020e0274192801f011e04dc4cb8a490f3608c2085c8c710e24d640854149803e059c04e832502b60e0429f801f011e0f9c33b8d2d126a24dc4508871191605220adc01f011e056c46c809d1581073e0868ac082b7007c0b3815b013a0c9400f8acb15be032c0d8c3af039d056e04e801f043a2a5a03cc52717e1007e03c8a1100f2007c326815b00f2007c11283810a7e284c5f88dc9142e232c511415b80f20274514407980f2056c083838303620c140c48a508363041c3e4415b80f2027452d407982b601e400f852b08ca1504182826b14ca06c4533426b8a5611942a088d9156e153c65586e882b701e400f809d14e223645604079803e09ac03c8305020a15040ad8abf03622b220adc37f060a19743f58105075e1f8c331813d156e299c5468ac7079a0f0203cc26b06fe0a3403c815b0eb6201a0adc305013a073c057815a80f32b1403c8ab6851b11940908d1d03a909ae04e8adf003e0274538837f0a820c140d3834f1c1e2fc456580af152e1fac0e742078a5614fc4d941b19916153c0d841a7813a09aa05dc0bb173e23645cb4137817629641468a4e813b004c04e8137040e023a09bc305021204dc04e80bb056e069c3eb8b0c834f027405d82b7034e2c3c1508373213a2c2215bc54105420dcc60481a7013a29ba150c1a7026e041404e82b7160e2f4c5e6852b026e027415b8dff24ba2f120d3c7d1026f0efc04e801f011e284c0d3801f013a02ec5358541013a098409b41a7813a0adc00f8a5e813b) (ReplayFast.packedGroup 6 0x21ac40a886920fe0a3444283c715620b64554428d95b617fc3b3871b0ae21ed4552861d1d1507fe1fd8db7244507f60d881f103ea09dc5448a95152618f429885ff025a13aa0d8c1f1036207d40d2816901de039c13c826d04ee09542b8856b0fca1f4c0fe8a491512285c5498a970bfe1a048a888f7151a30742498a8683fb26fc433886d20ee205c0fe8a1b1422289451485ff0d02499c35e8a1f0926307450c41fd937e219c83b907b283a07f452881ff14b507f64df886720f623240c48c1d03fa36aa100ca8915262a2c54385ff19f507c60d881a501de039c13c826d04ee07c40b48a230ae21f943e9850b15b2307466c81fd8c3a193a0f8c279034a05a4511825504ee09b413c81a514aa06c407780e706fe2b5c548835912322b142b88dab199a0fec5508abb01020b6456a859f1ca107261b38fd9198e1b9c26a41b184f209b40d88a55034a09dc136827901da039c0b481f5040206c4548857104aa288c55783a510ce41ec9c78ac51b560fec484893e836307d40d2816901ce09e4136827704aa15c40d88a4d151205fc50d89bf10ce21b483d8845271e07245558de1153106c60d281fd040207d40b480ed04f209b413b825503e20a340d887d3053a0dd44aa8a58853b02b41be41b195f6255452c87e513320ae42e382bd14ae296c50889bf072e2d4c43392991b1e06c2146c1f104da09dc52441f1834a15c40fe81f1040205a407380ed04f209b413b825505ee0a3454a863d1a460c4414e902886232a5c50b82d58d020e0431e922112ce04843008a8702ae2a32146c7e513321f4c15c85c706220dfc16a85f70c0217fc1468c11188219dc0ab9221024230b216ac2d5072f40c480f845f1d490c4658d8b1d0bfe1a04815804f204d0bde0bf82f70fca26643e986e706220e9443688450392289450c8a290e9e307450f43118fa605fc1d288c910ce21b483d88450392062460e8aa685ef0b2c0bf8373074a219c83d8d2b10da21144aa81c90ef62b2216ac4c70c390b2e1b98955144d0726040860103910a368a5828d20721ac4819429d8fb2106a146d14b051a1aac818428d8d4e452a11ec4111cd901460288e870a6d085e0048fcf1cd638e2102c41d05a907d60d2853301de039c076827904da241c6d090db0216353c0fa8201040a195448d877d006a33342a58c910bd6052423586e3047a0d420d2c27702da0ef414682771a0e024c1b380e7053a0ff42438397042e07d40d2421784ee341c1de828d01ce0a741ff80a10126121c1cb82f70c520f9c223836701da3894188821707ba0f6c00d85d50b3a1df416587030631121e13b800704f21ff21dec28d01260d9c07380ed04f209b413b899302da155c1f387130bd60ef43288c710d410ef61468277012605b41f380e70aae1c4c2f580a1000e304c1cb862911ce50641de8821252237745ce93f8851b09e41368277000e095419383a510d241fc2688373090e0d2c146936e8a230d642884537882611c2295c31b06ce16aa286c2cb05120c6220dc3191b320c6a125c3910495105628684150836195a294c547214d149e46782cb0b8227ca28ec1211519144e80b902108b63a9a18ac48127790bde17b83148a23208c646450d882a143420c840b1ccd143673084132085142e5488ad5158a0ebe3af850b0a1a001c1d7871708c914362858ad514460dd4a0e907b106e219c49a8f9315b21f4c286450f94d6043455d450d933e2b5a285c1690489141e39083771d9912560128dbc84b7096c1a782610929096e12d826704d50d960b4813686432144190432d800e0d92113c069141e05a4196415789d20752034c32d00d205ac518406980d228fc2868a430a0e28b48a88b53147228bc2858a3d119228ac1c685ff137e09a4433886d20f641dc422931d1ae6046438d8c9702ae06641138a328a1728fc1ba832d0fd2142a286c32d147e0dd43e9850b9482427451b4069865a01a43ec8a4280d301a4516850786ea0cb44d2886b102a28dc6768a410fd21f9451e8a3f0de245fa034c507147a151c19687e5278e26240348a2b145e0e3418682891cf203da284c5ff0eba26fa283ca370a0e28c41ba832d0a1228fc84e87e9148114263f7832c8a0f05ac196450386be1e9427fc52f061113f6182824510ae0c3a1cac33103020e52156c27105410a8e1c3836105120ab416241db8a662042082cf2f1e0e050c72a409d820a0272072c1db01ca190415140e581ca319a27dca350c7e2aca260c4c115ca18fc598434995d62cb20b8ca3d02e22aba161c34900060b0a275ced30f3d139e1b286ed06611396363928285730ae42bf44dd88c60cb4150832b064d136e1b2834f0c8e0dba269c3970b491346231831f054209141a5888e851b0a3431e82b683673d540d98e32898f185c41d929283d302a40f482ae8977004c66341e9899a07a2251c4190945004e00991a4853f004c14f40938026024a003c013000d12e60098a048567004c15944a38026128a25bc01316e912860099390893f004c62d449d80264d3a24dc01316291266009922a892f004c5c6449580262d42246c01315f9121e0098bc088e3004c24d446f80262832232c01318fd118e0098ad088af004c62e4453802627fa227c0130941112e0098a7c8893004c5ff444580262fd2221c013180910ee0098c06883f004c62a43f38026)) (q (ReplayFast.packedGroup 6 0x19c9378ca902764b644c1814f020614ec0b48435003e001c1228275047e1b541a681ef02c611aa0a3cc3505da10244c18046827b0ee48c1411d85120e140d7410f8fbe0c92082c361028d033e0c286f30c86033a062c5471af102ce1ac835f069d028e298849d1f5e19ec32281ea80fb09bc8634047a7a6081411e8e64800705ac00140278bfe1d8a001c07d02ce0f04013832503e2000c38d8d73005324bc83f80c4804f000c3e287c30fbe1d4439f879503e2011c1c3827107660ee4013802903a624ac87580a305e900a61dc8007005244240c880b3270a127a014c3b90c4a0ec401484b7072a17fc069cfe30d5e40ca013c00718864a1c2de85b72672009c7f290391eea12dc3579020804f034c08280270745041637785f5044d034e198863f0461025629a800680070ee4023816b061e02540b5800702ce09c40018347071a011c23183c1048a034c19287951b721f343ed83b307a2145c27e83050242089c2ff86ef03a601644ee8f2d13463cc2069c27102d6059c1e0800701a6118a04ac16b000e059c13887df012a118c1e0832501a70ca448e80c587aa0c2204ac16b00fb011c187406f827a3a52029cc5f05a204e2013c3890c7e29aa001c27100a6009c1d98002809f14cc223807c804f0e347ce400382d6001c0298271008e000c007806f004e013c04a80b30d22127a059cfe5206206ec0df8f75007a395204ac04f061e1b1c73b849f1eea060411340538486014a013c2710006003c39c802700de011c04a938504e20e3412489dd08a205ac00380b300760cbc042803f0d86318c16f8137018a180412240c59b2e3f8c80a8ea51e0a3dcc258829b03c2061a059c27101e10256001800f0e7201bc0b5800704e2011c1238095055e0f741f08fed01a5025663180d280df0e3413881d311ae00944ee90a3041e35544a580b6800709c40238003051e043c00c8055012a33f403780251b3501be0b5800703220c3c027806f0422089a037c04f020a1894363849e809f1b0c338400384e201bc0b5800702ce19dc1c6804706020c0c1238243023245141a889dd0f2a000c19d80b3132a268c02780e90c4902ce1dd922106f1013e16f883f044d011e24883610616090408e88e511be011c1218195099e013c312803b220d011e08e88e50342067c0b382411396237c0b5800704e20c2c1448361071a02cc4b980c5184a1fdc37d8047004e0a8a08ec491023a0bf41158226832b067c14482c519b60b9208ec24102d6001c0b3827106160a241b08491071a396412d826d0f86076408e8d91059a0b140ca87f70ede47320cac7c30fe21d542c5819483b31f0c1c68e59000e1d143fb86c7239a038c01d824903b23092136c27105120c2c0b3824104b605ac00390a1018a36cc8a7425b8bd21d4c850914e84830d8414482410ed60c2c0b5800704d909061b0830b05120b1c2b982c302d6001c0b3827109220e3447288df033e06849798945059a466425e858f048625cc3fb80c582d6001c1448271061642841b084910fe203141618573058e09b44a288e5097a0bcc70d824101e103160b58007051209c418590a102ce0d841c680b3229e309437d931f008e00ec013825b11ca18949f280f102920904062425b85fa1c3c8e6422b82d6237c38d822b06be096c3f883051dd20c22136c28923a5096e0b58167078205ac12d87db064a25a483f82450c7e140a12dc30b02d6001c1a287f712ba09c412d83c90786099494e425b824213c4795422b82d607c2108c0e9027a3aba0fec1a504f907d6232801f02d907a671793e6839f187c0e783e3009906de18e8a5e83472a945438a9b19da2a9a0ced0010af63fca0c5c00708c6032c183818b061e112c67a83088317062c0c7c01f0489062e1a1801f048a032c0ce9265060e059c6b581a32522062c30384010e8206da0c5c0a1034a0d9c0658695031e062c10880c3067e20820d1c0070ff5067600f8245033a032c18389bd054106760b3832701960c1c19281fd03ea086c00393c702ce07a4433844b09ba06740d1831e83fb073411341f582ce0c9c06583070436001c24e81f509ba0c7a0fac00702ce0c9c065830703d2219c42783e70cee097411541e999ae136a0a6c78f0f1a081a095c00708c6097400393c7064a089c0e68cd70656219c18f81a3162104261ab899d0741007e0b38327003e0a840f8812b06e618fc0b3801f0212096c27f8cc68257089c084c109000e1a8c0fa801f05420dcc268410982ce0c9c0f88359003e0a841308d0910d241fc065855703d20c24318916e803f042419281f1021207d4095801f06ee1a3c18f401f9ac20e4c0d281d31a3201cc29d869d0142155c06480a903d2368c00f83250c6205341bb85250f960c3a095c22703ea042406481f1064a0ddc5918c0310ce13e41a590770aae04aa0fac167064d04260f88167000e1a8c06c810920ce0c9c351849f06964dbc49488710c8e112a0f8c00708c507a60d280a90e2603c4748842503d106c630e8e8b181506960d881f103ea06940b4826d04ee09540fe827914922a2454a8a170fb20b5454b427984f2286c52688c90fb22ad213cc2790596284213cc51114b223243ec8ade83fb06c40f881f5034a05a407780e704f209b412a81fd074a219c434907b20fe0a3414e8885144e5074564429d94365074555428d874a) (q (ReplayFast.packedGroup 6 0x9e61ab891884ef1b148a442738b7634e20f3c54b03cd08561b3821484df1024238426d8812113a131c40907ed096e20483f484a710241f840438c02010a121c4190085090620b8042847f104c021423d8822010a118c40f008508ae20680428423102c021420f87de010a102c41d00850806301804283f717f40214135912604d2000c41100010476185811c80a3104c028407f833e01fa0f2c1a5092900b601684a282b71b040ad41e38b320c4a0ecc4d9095d073e3e980068393069446b4095812a504a0d7c3830e7504d62988134835323240058d2683430f440b48a1e833f1f640cf418d8166091424d818d125221c4134839e833f063c3ed816c833b038c4ab418f803e1f5c122418d848a221424f89df083d05e6260834882c70a8412e832682c305a40c74145895a146a00bc00f002e021a069ca091e55017e2f985e7028d0136026843f008500ee7928f3b0d5e3d0a008c1a5000e004405287e900be1d7c0a282130cca058401d804901a5058600381a50fd205ac02f875f02c20c6c2b88fe11e06143c13481b682c3069400880a5000e1fa402f875f028a084c1b5820f0f524f020a2c03d031a012c069c571028a010c30e804c80bf0dac00880d300bd051621f923b0c2d034e05281a50352428c0e993411af5017e00381690fd21f4c02f810714ae2b5451288c915b9017e003816b0fca2a4a011c4930085004600387e9034a008c0cf80f1035e1f4c3f2809502c2017c1b58163028a1ec40bc80a10cca00ac32982d101a60a4c160875905d6004426382ef034a0fe20bcd22307f649d20b1c58707fa131c21a40d3800e152c0d787e50fa602540d28023033e03c402f80a1058205840b587e906d61e4c0a287b10cca06842638523086a11f4285816301a6407a0b1c17902c63f7a0bcc6b70d5a408a0a2c2c106d61e4c3d48213028a0cdc2e38ec50e0a21ca02fc19f00be001c0d787e5008605e401181a5033e03c40b0816b0fd2021c8b8806b1ebe067426f850b04d208020d0cf5f034201ac2568018835f15c400341a184e6146c75d419f800e1f94071800706a6069401182c102c202543c9819f028e11fc25581a10ae210fa0d0c04309e601320cfc0070ae2001c0cf85e501c605843f484370c39067e01181a51b7a001c0718353058205843f4809506d61e4c6508615095a11fc8de419590fa2a2a0bac45f0e91008e06f802280bf001c3f287e9012a11e402f4023800e0dac01187e5133205843f480e90ae205d40cf90e7087d05d600387e50fd2025402181af08f205d2011c0e9000e1f940118631028219940b080a10fd202543c981c903420ffc00c80ff08fe06520e4c0df035f010c02f8174834717844e14023800e1fa40b086650fca008c1a9802503460ffc0d041a38086017c07481758ae2013202fcd3913861852011c00702f219943e987e50f5207ec3f4836b002e017c01186530346010c27980e901be05d20d1c00707fa068607491bc80bf0684074859a80470b44011805f05f61d620d0cd81008603a406f8571009a073c69c82d105f1067e1fe92930bc2051a0cac0070cca1fa43f28571098e10fa0bac04d11ba34e4244416182f2058433283ea82c71aac7f3416186d6001c0bc81f313310426006800f10f5000616d84b9112e000434440eb8cee4bb206dc0db18e61bd45f640db8dda1bbc5f040d58a9605d2064c57d01923a240f18eaa819307840f28f8a80c305a40c580611ac102060408042808f10f4023804280c303540b4806109de007c12284f10c26058c0b38275000e0324094921f0d2223f418b924701b6122c9829383197e250414a82ed05320c9c187878b044d01860b4801f048a0e9c03080d582d2007c12282750ab901860b4801f048a0184309827501aa02140758d7a81ab05a400f824502520a92030c169003e091403084b302d2001c0b387fa80c3059c0b48007003e091413a80c90726094c0309107032a1fec78180d50ec20584084419582d2007c1228067101906469e38463063e0c94113834b06ee19141318fae830f144c75084591d45051e21c8415008504de1e78042822f132c28084c8818706940614109853e0c3a00ac06b002a2022083c7e5000d010e0218aa5026e041c3f28aa2820f04dc0848107153a045c8a88aa6820f04dc0b58117154e0d9450c8107026e2a1c1d28d2710ce02bc83d9077263a462c6b981190cee1c6c2b88732820f04dc083814704d22a820a3c043154a1fa409b411780862a943e9813681f7151409080fa808704dc021810782d62a1a034c5430a0d010e0348aa7008629d409b81690f36423c50c8547022e2a844c48a4b020e2a8c1bb839b1536068c2978a61180628cc0d282b4822f04dc08387ef1545041e0348aa706ee041a034c1370fb22a8c0b48a1906ea041a021c06900862a841b887d7020e2a8a034c137154e01a4084c169143101a63cd908f262d010e3cd908f06ca28640219317154d010e084886920fe010c53083d51535010e1b28a19022e2a641b880430a2a01a2021c1370a66010c0548a4b04c243240858a9b1036133429781c88213045c54c8365143221e41eb810914c2010c525411786e214c44aa8c0304c228cc8338a4a82131534519407386ee0422033cd3d00ce17cc2f8811680cf21fc61a8067087a051c17683650275019e61a82ed00e6) (ReplayFast.packedGroup 6 0x47bc28f81c902ba08043b4410f860a112c5a9810e828b051418f800708c60d7c0b383c1021e001c231915107a2153c1848cab2595051600182a1039a001c231816707821f7c19290c3123a41fc4b489b7061e06046cf4135803e04ce225811f078104ae2ff825f245d033e2a580ed01ce033a091c5c11b9900b635a802c823b1764357802e822b152483d880319d5041639b83fb26ae182c34b906e80ab01540278145129901f65d1833300f903f601a85b1102100be017825a80af00047b0402fa25209b2000c571020a00047ae842901fa38d466691e3000601840b6400180ae3d6c00480fd07da051c08a802f023a03f47b1845b024603cc48a8000824703f47b181c510ea44442e981051e92018c12d411d81ba3a0a08ac05701fa0fb40a384bf1eb600247b181151d8201746d88202822b041425f80fd1ec6174c06e8e83038a21d4888825280af3d643c38105085e10847ae80fd1ec613c402b811501fa03cc71a411580123b0415980f10d621c047b24057820a10bc71584211eba015c07e8f630ba612fc13188831132002448a826c820b03f47b181051c560814004410581fa3d8c0048241047a3d6c8b28f5c81fb03f47ae81051c5610cc004821113223d6a082c10500110436894826e820b15c40828783000e20041dc8f58820b03f47ae823f085a3d6c351823f00ae00b41368f65112a1b048888f670bb2096a07ec571084e1e0c27b40f982d6004a06bc35f0302043437a8f9b01ad0366026804901a5033e8e486c51b3902f62bc80b50df22162059c2c7256e458a058cac705b22ada051cd51268500c612a864106ae0ddc0188141139a08d405180c51a0623ea051c0cd00c228949118919158d00c61bb878f04aa19041ab8297059e00c40a58547014605049d185ff01fa222c4e6886710d2259c0e5907702e6212c33c869b10be4c9c6b981850db2117422a88af10c603e414340a386ee23ec43893a28127008c149403186ee19041ab806104aa05049d180cd139a21b42b38235102e287c91180c48037219c9a1401383e2004c122801f100a00c2009c01b061214bc049803104aa09d405180b1002612ec364864508ad02c613a80930062006c099832b0541028e00d8031000e06943eb8190812706941134031812600c4144801b0612001c0d282550146091424f8671003e02c41a7832d06aa0d6c1388361055a0c2c29780b30fb6155419884e70c1a17fc3cf875111ea249c09a83f2816709140f58681232224bc83f879f0dce26e48a690388163001c231829b034a006c00380a3093e0c24297835f0f4a24944268245003e024c0188289043625440bf832706c20c2c1e0810508ee0dfc0fb811d054619dc6dc914e814709ec193403180620c9c0d28031016207c405983090a5e006c0038255017a091413a84971fb2331c06780d90c8a0dbc27387d70146062c1f940d9834a006c05881f104aa0c2429780bd048a09d406780310166125c36482b70892115c3eb821d02460a32067c3bf06b60cac24640bd83e2001c00f84c10936331a058c0b1017a00c400d830904aa0c9c0f8835f0a5e0dfc10d81530656247c25d8fd90d92114c22488670c8618e4375819b20f6213c42d9389023e069ca0e82dd0bae1cba05ec0b102a600c400d830904aa02f413a81f104d6004c15b852f19b903160118298817b001c1848031034a006c24f8671017a2a54400852f01620d7c3d28925102e24744529077088a0ea40fe824502a6095408f80c50086033c0cf82250cb2462a067c13b1e5e1e1c7a040c58d7e1ae40118677019a045424483cb07da129c2a284c4817b00c40d2801b000e07d40a98007031902c60d28031069e0dd4196836f0612095416c8331033e03140f5405b84aa2552018c01b0612001c0d28255055a09ec122849f003e0f041bf805b00620cb41aa836f03d6066c34091910a520c84499403181b200c42978197043900c606c835f039a05341bf814b0a5a02f40cb90c31b3e2314237843b019e24740fb8031109e074442f867f01610366221874d040d02f6424884d20ee24948c890c3040d016e0d28007003609c413d849f0ce20e2c156805b06de066c05e405b86120694003801b04e209ec24f867101b2024c12a82ad039a0914297835f0f4a2494426895102fe052c3c6837f123a217c13f838b1a460d840fb86770aaa4cb43e683b700b620bc10c40b184520a0c14280b081b30e2c24c80bd8aaa4cb41db8fc68037001c23180d9048a09ec193825506120364122827505420dcc2978cc70c620a9407682af207a0914184852f04aa0dcc16c8fd90dce09d418280ef034a15e404980bd00360b2467b859e817b069431480bd071e04ac22542a581b225dc12240d9834a036431f8226853f421c16440d9834a089c06c801f053e0dfc1e0429f81b2069413e829f061214bc3d2832705464c443ed8304854707dc3408324853f0364184852f034a0dcc14f40d9803e0c2429781a504aa0ab4151848d003e0d6c003863f076a1a8c663849b01b21282151c1a5061214bc14d8375053f300c113429b855a0c9a14cc0430d7d0a4e0fd86be826709d413d81a504aa115c1d484c3056e247c433885b114a04cc10e8567051b062c1e6413384ea0adc07786d30c521b2c08c871b104e0b74224813305e20f343df811707da051a13ec35f044d)))) (q (q (ReplayFast.packedGroup 6 0x4f34117804c822f18740408ad5040203bc73641118ae2004a06bc013022215c406b41118d46043e07c81fc81af1a8c07c804900ca004c07680ef0c3a02040218cb7036214cc02dcd4f0c45012607780e7002613a40ff401b80b6012413a80eb034a095406780d70fc6006c1138a1b14220cac51340d7834a016c05482551232095400981a501d6012413a805b019e1f743f48a2706b224641ac80d70ace2bc4582832b1665035e5808aed06562cba02dc0490026035c02d87ef0221035e02480f900261f7454b405b823e03e40ca404981d603e406b8a1701ae03ac02d8a270092069411384b50a5e2872024c3af0091035e0d282550036069402d80f9152a09f4024875f097e142c9888a8a80b703e402d810f152e045c06b411f81d603e450b4117a2a20122087c7d30025035e07c805b01d6285a02dc04901d606940098255015224642b3811e809304bc077810f0026049427681a501ae041c024867100b6048425f80eb022e0b3465d83e50201049625f810f01d6035c02d8121020e049402480ed025632ec0d28671205204be024810f020e030e0d280c2825706943388e7f1e763d0422f80e5155e1a9c910405189da10da024c01301ae0494087810700b6048407581a501ce03bc076804900a202366ce82771b41014627682af10b20134342808c8093114425f90db099a01241668cbb220e0a7a024c4bf099a04ac78d800d0092237409781331e6e389c75e820f00a104ce3c482aa825f3cec3c4820c8257041c09588ef1e7504ae083812b11de3cfa095c20511de389a092c0130fb2043a08bc0ef1c523cf408b8205047e1a947178f38822f3cd40778f3d048638a206bc255034a03e402d8125022e09f448c822714be035c5454129819a3682092c129024a016c07c81b707064e02094c0130fa6049407c8a96824b016c0d2825500375074054801a822f2a5409f891880b7043c02d8116823f1f4c514405b80b603ac0d28a23044e284c31f89011439016e07580f9142e043c08380eb01f2004c08f812505121f640948359144628a42a1805b143607f41bb801304aa0e341cf886720ee152c11c8cf880b70ddc02d412981d6289a092c10701d6289c075801304aa0d6450a867b0fb228a208fc30d022e03ac0d28a1d0a5e288c11383ad1429045e0758107144d043e0758a25021e044607c8a92821f507483d8867021e06942a68226821f03e40d28255187209e45be401ba0f6006a067c0cf002504068108e550486405a075c1690025032e2898175030d030e0b882270c8213ea03cc0f9034a2a5403c8b610c7e0ac455740a986ae089a03fce690abe39ba014c56f000d009e0118aba804b013476183f8803f3fbc7fc82431c8d001e0018327000e118c1ac80250896494c0548867003e062c0659077114a09141e88d6d024a0c9426982090e360fb408b4025800605b401382270142001c231801300060c9c030838f01960584150882d06e604bc094859d004a0a5427a8213069618c40b18cc6804f000c1938027064a0ddc00381df0152018415084dd19ae0c7c433907703160f9c07583d0804f001c23180270896000c1938029054201fc03083d10e2e0f02014c00302da001c2318003064e007c12287d7060a00a466b402783e2009c054c00302d9009e001832700c20a8412c837106ae009c182839f005321a483f8100804f000c1938061054209641ab818f064a19ec01340038006112c003801308c600a411380c3054201841e08111060a047c5a98325021e0dec83d885b02aa02bc17180a904a1044606182a100c20f04001844b023e0e1c0038463005209f411380130fb60c94169927d244224741e886772186033423d831e8187000c0b383c101860c143f887db048a0c9409a8d1c821f2474080d2b90611030e3af81670782086c00980030896030c087812b0489030e0b3821b0052089c0098003089604cc12b822d19ee04f2014c1670006112c014830507822d4c19280c320ce0a82061c02900060f0408782450436000c2258029060a004c2ff825f11aa3bb409e40a98e3643e2014c00302ce0f0409980290fe2261412282a11a3a02a2014c00302ce0c3c01482a1033e0c9422583c10266496c7d58b6c805300a4054c7db064900a6001844b00c20f041bd8133070e0c3c140801324b620d442e938b05ad009e0c583d08007001c01380030541009e0b38463018609141e083850026097c013822704fa00a4187836105120c2c0a281010fb639e4192402782ce118c061824504be0f041c280a9063e18f40a0814d061e0d749aa8529124624941928815102e1f6c2aa83050dde17fc0888026829b0d8c0b384630186091412f801307820e140a640a986c6059c23180c3048a097c00983c1070a02a41608029061e0536144830b242e05143ed9215064a05f4340896324410516185816708c6030c1228305068a4a72014c16708c6030c122835d00521f6c1829311061100a60b38463018609141e0832500524642080c63f109224744a881ab0f41030e3f883050186051411340c38fbe0f0419285470fe20c1400182a106fe0e1408082890616454473c83d1123a053427f80c2829b1fc418286ed0611030e050879f0c62030c61288df0e364472080c54706fe0c3c08086ef06961d3c45983d1123a248c83d9077102a35cc8c5871b0cee) (q (ReplayFast.packedGroup 6 0x13407380030026001c2c3806b080e170c0cf8107004e002401ed05903763fe2013c0130c62009c01e813720923fbc0dd8f7c807b2acc5448a1b156a14bc9b781151239009e0138aa8800f00542c381750b82170c2c586c30da2196c075810f01ae0134035840701ce038c38a80070eae1ccc85c9170800f035c02680e301ce0444075810f021a01ac0b3803d02fe26ec5498017015235141648ccd013a06bc06d8006807b00f403e8169203901f602691b5004900f605d89bb004900560ba80d702fa043408780eb02221b0c3688015279a013403580e301b2013407180e901420be4148803d1ab601f46eb403d8522013407180e7049a0e641fc803d041607e46c5417f849a3b6452b40d983de19cc3138714802b03640f78015080d03660bf804d12123b3c7bd810901b214ac18c417f91da01ac1e9802482fb05d406b80a702f74f3402640a780d6038c053840702f6004433785991b4d05ee33582a91ae904be08387af025d05d62f286cd19dd030e06b815907a6030a0b9c6cd055d05c607192888037006c0b88e5f042239920b8c01b047e090c820416d89c6137a0b5c6b70d6a418a0b4d0130482409a08ad077231619dc08a4167a0be4194120904c82c7407480982431ca1058682f8e73048641320aecff31ff208447f7415982b24114820823d209105660ac9051045641620acc21104824152048c00904223e1a003c091000d055e0ed800680a3014400340bd817a001a08ac115000d015602a800682ab079c00340d581aa001a05ac0b5000d0426084800682a744b4003404f809e001a0a6c157000d051640580068217042c003413f8b36001a09ec9d7000d04d64a680068267241c003412b9b42001a094cd9d000d04963f68006823f1524003411789d2001a088c7e9000d043e3ee8006821b1fd400341058ad6001a080c533000d029e0538011110d03f6003854b0a36192c1b640f981d20132077c129000d03b60038533088e03346d0912d084e03f2075c7ef000d039e0b4800681973c1c06583d881af15c400340d18b6e1cc2062d0db000d030e0038571008d02fe3c1878501a502c60d68d0a8147043412d4093919e084c2e082a881231fbc3ee8c86811f0afc49f8a34811b0494659408b86ea02fc0ac407983ba02448704073878a3c7a02dc21300870afc113403188da20f200dd0451cd208c4828400382d6000a009c079003603ac0218a1f06ea01cc5628ab7034a089c05480f900b6004c12a81fd00920e74564886b0f26205404584ed158e17fc3b38b3f14ce1f4c1b48acb02f600c40518aaa8117041c279407380f2004c039807901d6010c00d827513b2095400980b10fd22b2202dc01b0116010c02d408b8116004c04680738fc61f64021801b034a089c0678acb155601cc564408d8116004c3ec801b00862adc02180eb003625e40d2808b002609543f28227158a2b24297863f198d022e021801b158e010c00d80f9151a010c00d80eb143e0694054808f011a010c00d801304aa0dd49a182d910ce21b44358ac9102e2054061808b03f61da459f86e714ce02540e786311596024c6448aaa81871fa4009408f8086006c55b408d81de010c00d8ac70086006c55b808d0036010c0478275034a039c03c80a9158a142498886e70de22b2453380950b6e131a047c0f90da607f2046c1a5009a15e49e180130ad603b40738047009a010c00d80eb01f233348f1807704ea08ec1198237067236849f98ebb09161484226808f158e06942bc808c811f011c2f991e3009a0b341ef80d90496008418d82ef03c61fe2046c01903e60a3c1a8808d23760b8417e80ba811b466c8138f71037a3942045c04301f2142a03cc0430036016e07c8a8c808703bc021827502221b4c0238ccd034a01342bc93c2809314bc25a40438222004c07780430b36013430e801300860444077804d0f0a166c02d808b034a19c406181008087044400980ef0a92023428c810f008601240828b56808706940888013011a1464087857901de016c04581170a9203ac07c8255011e130403c83a500860204433886d1afe211407281c7033e1a7c6dc81990c3a2722047c11101de069402d808b0ce20204737408d81ce016c07c8dc3011a1fe434f81fc811b067c009811101ce44b41fd8dc301de016c045808d229a0f8a046c909047600d49e1408b80260694299844701ce03b4046847280b7004c04580ed01de039c3f285350f26045c07c81fd19c20204021861d196e016a045c0130fca045c08881a50116023c095852d157a03bc024811f0279023e04584f900261f4c07c81a504aa2a2405483a5156a219c980867701d6044400981151435022e062812b01ae031409581a501d6045c00987d30fca04442a48255015203441138ab1156a18d431d8a1b074a219c83b878f0296349c252918b1ae605cc045867d011d04ae0d281170c82089a062c0c50256035e00987e501ae045a095c0ef00261f9408881a50266004c3f281170222012409540c580261f9408b811104aa0e944368817026a012409e80c5156104f60fd861d20c504d600987e5034a03bc08881338092047a097c50d063504ae011905a822f03e454881a5015203ac08b801304aa089c511934310ce21a483f812b155e430c3f28ad68257067c6448ad8824b37941028dfa822f01240888116823f) (ReplayFast.packedGroup 6 0x3e2002c059000a00f202bc059199a041411c405380a638b402b81bf1ee5016609980f30269014e0298e53037638fa029c1b92665006e21b801a8087391c1028ff8807b055c37c80c4806323b40998247026900b612a8072804f009c01080111082178409290e7012a0c6a013c011004e2c8401840278042009c30e883b0b7604fa013c5e100420044420802721ce0252013c0111cee004442080210c3a035c009803101ce0494089902901a63f84166802719463c047108423005a404a018c0111082004c074806f044d00860838031007a035c00386130042039c0bc402180622104691876f01ae001c30885e10ef21e140148105008610c4215889b01d2038c0298f5f0c5600841688d4480a70b2406540438f0a035c00380130086014468f8e8f09060a52021c0130af2347a01ec0d7000e067c309803110821dbc3c280d7000600f40098677019a1ed402980a90ee603948d38fe504d231ea01ec677051600f4054877302622b6455a895515bd00f654a827d15122a4454b8529149100c606b80070006184c0cf8677020e00c402c803d01ce0fec0218a1700a72a342478a9680872bec02180531422288c50d825d12a9014e1ac877315b21a3c55a40439592289c2478ade807b1e140e9810701ae001c309803100b2056c02d87790ede018406b80070c22004c01e8113267202fc19a807500a6146a01ec0df014a1de43b781d301ae001c308801306ce345c37f8249067a00f405b4031820e056c06b80070c26067c009808501d21784109804317be00c4350405f818e054a02dc013007e084c10a84830dc2014202cc0d70026014465180a50125010e1098ebf117100c60eb8214801f0404011846b201e00c4007800d0629005e0ab80c5028a037c00b4041889a008201fc01301e100f698f80b2806f0414242403188ce4f32012c0250a15009e0db850f004b099c11340238252013c02283e90b16161c4be400b8bca111c3c28193236e02d2003c007001600fc4fa80e90279007e61593cf1775001e0058013000e03c4032804505ce0fa478d81330256162c046804f064611a408284030061001e0058007008e16ec1f1800701be002c02381350252007c139400780260204723800b000e266c0114007802602047238e69090639c435780df004a001c094811f0016037c04080131c8e39a42418e710d5e00940038e1d196a32cc001846b095212ac2668e3103c20334055813116c1001e557800700fd0096241808101be002c00981e90026391c005802500471334011402582021b348bc401f833e00560098d7b1b89002e005801f0026005407480e31cf63b7476f8ee108b6031455786b5000e3b92005c0250016016400f803700524324003816b004d00de0748014804b005400f802521da004c07480c5000e016a013c93f155d009605781a28017002c00f80248017002c0098ff9036a4162012c61d0f0a407200bcc630255005600f808e8017007c012800b1f9a023c2f98077003e004c6ad80151de2186467780170072079402140159ab60024009803c8017009405780790482090c00a80271fa6356c7cf8037204e356c7cf816f0be601ac04b887f1e1e021c7258f3f0072086c07a800b1d61009e00f861d0f0a00940578079048600542f2801f1afa004c0138fc2802b007c009804d01e238ec02f8cb51966187447681050f0a010426b918f009e388c00a929126160be401080290c5501060698041256e257c2704079804a007c7e48079011f013430e878502c501e62f980131fde007c03c90490d6e03a40628aaf000e24fa03ccd5b003e004c013cef10c3233bc01c8dbd055e023a012c01f0026056400d815d004e3f2469d85e71de218646778003007236f4157893f057e0092013c0270036004c0ae8159003e08447e58d3b0bce3bc430c8cef000600e46de82af127e032401240278036004c0ae8159003e41147e68d3b0bce3bc4048861919de000c01c88c31b7a0abc49f802592b22d7200fc01f01d2027405d401f814e01e401380e70026006c00f80a10bca009446e941911da0e9c8c280d30186090c70f8e3b1c4e388c10f916d02c212c450e8121176d030e7858e5f02863cca053c0270202029a05dc02702e2006a053c6cd10210286013801b0bca009446e9419230a3c3204ec013004e05cc03c80f1004a160203cc02701c6006c012899a80b3004c80082411fdd009e0ac804d00d6009c00980e9000e3b0c02d4027809a03a4062402581d61b1c003811f0bca004c30d85bd00b603a406f802523c6122c4dd8162804b004c4fb40239c6206ec73640158a1e008c1ec4007800e030c2db86cd020a434433780110cd5001e00387a9002a009c02c401582ea035c0bd83d300d6001c3d485bf02ea035c00980a701c603ac36180d905f21b6c33a8733002a21fc012405982ea035c0bd402780d6101c44380eb275500566e88086800f05d406b80150b0e17042e1804d000e009c04e805901c2089a02cc00702ea00542c385c10b86035c026806b080e009c04e86710f5e038c00180130b120414014806500b201e423e88eb1a8a04bc0b440798e2a0fe48cf89bb02d1016633881cf0c620504026806b080e246c03c83f9219e016417a8732813b035c02680e30006004c00887f9266e392c1fc407da0b23fe40da8fcc804f035c0ba80150b82))) (q (ReplayFast.packedGroup 6 0x4234524938f106641fc096879e8033000400180091512005c54a863d0026089c3388265200500460cf800c8013005c00580010012067c00c80110a222ad2008c00f002100660048011020e067c0078ade8023005c0058011283a41ec07b4011803600240838ac88013000c00c80090f361fe2004c0170032002c00180090a9a089c00887f8801300644368817003a0084004800f15b9008600187f880130064010801100110086000800f1569002600b822704ce19040108007022e0fec9118cf301c60022010c0170cee17fc35c401d80160004433907b283a21b44228869109641dc00b80190006039c0098ac9053a0624563896d00222d4c98e8ceb231646440548227004a29ec08d80af0cee2944320838d0b1a093c0cc81cb0bfe070c0f681830351006600b800b001a073c00e8ac9234e5074054907b10ce006200ec00d0037005c00080e70036219c434907b20fe221414e401b933e002a006c0070d16003200bc00b00062a441ba801b15aa005c0e78ad7213a2aea00bc0070006006c28581171522002c1ba80168037006c0018a9101ae002c1ba819f002d006e0018a91020e2b5c1ac800b234e2b12006c007022e0fec0068dab01c600240b68cf2801f002c00d8006801b001c34583fb022e1d446238dab23b2162c0ce400b81ce2874000800f144600741138003142e035c00581a104ce286c320800700260124801800d144e1ea465883fb024600249ca400f81ce003a00ec0e7003a003c511401d81ce00445138003142e1db40008a1b015a37b200dc383029900661d2826120ce296200bc00703aa2b6200ac7f3002202a2005c01304ce1a8c1ab81df097e039c000800b143619048018671020e073c00b8a2480171514005400d8026099c0ef801d1d36044c0738ff91fc20a9c881919b05760afc2938fef08b6286a005c12101150026004800b00da04ca005c0090266003407381390206004c004800b008e040406f8221026a00548bc400d8036001c00483dd001a11d48ec81030382055400c400981ce001c010800d01ce011c00391d900121e1427280268013006c46780131fc200240dc8f70801b00a400680230056136408f806d008e006c2dd80070bde0524073856d0a46328c85c874b008100ae015800680470034003801b007e0114651400d8266011c00d85bb000e17bc0a481d9002601b4016400981ce011c004800d05e21dd48f6400d808e00343638023000d0036004800d004f001c6db8023826a00dc8ec8021859a328a006c785008d00260238009001a00bc00180230912041434f8713004e00843fc402f808e00242f391da801b011c006800880570424651400d8bce0032011c5e72512003606691da801339340238009000e004c71b85df00c6047401780a31cae1a8c228802100190026018800901ae00e400380131cd23fe407180e91dc23ab402e80890056008c7e6402b800e39a4218904501d23ab401980e31dc2022402e8085010600ac47c90e901c2086c05c8035104900e606b8031000e004c023808301c603a482c8ee11d5a174c02e808904b6220c8b080b900fa086c49082228047177c0114035903e026a015c00702a2053c0158cac8013035c0048f3b006a01ec023801b00f6019c2dd80130b5e012c00083ea8013002401ac0d720390026004801301ae3fe2004c0d70372002408c807b008e2434786403181ae4142003c0d7000d00b6005804e8047096c10f91de803f147450b4017945201a40d0400f8222000c50b8a27002e287400783772139005e0878a28801f03ac512400da39a20740584005800a2b1c4bc909d159100165468a97152621f450b40018062005c007800d07fe0fa40188017001e01c40958039006a00341ff801f005a10140028403000217246488022805b1704407401f8b160fa2007c0130086005c0188035001e0ff4002842107b60fec01c8001088e002c8e6804f0772013408180ff095a039c05b939500a202f4570803d003e04840164051973a042a026c739002e00c401a800f07ba006401c80c1007d010e00b8031020a00d400783fd000a0f741ed84470202033c005804f00861b7436f82d10032013436180c1025501360828031002e00d400780cf088e040400583fd07b6010c36e8005009e1b7c1688098808705dc17486d4801f004c03280170062111c08281010016010c240800e808700040188017007239240219000807301ac1d5401782024324074801701ae013200bc1570062179436691b3020e005a018c101026604d401c8157219200c42d880dd00a227c201cc0d7007100f610b8e35078a1adc0d940398266038c0808039026a04cc02386c70b76178441d86190292067c1ee80551b8a057a01cc14f02a205043188157020245e40228019088e017a018c1330202432406e81468003016403b80570002002e0a782fe8003016401e80770756015c6668447020200040778d7b0e72001c34b83db01f900160a483db00c9000602c8077007a0eac01c800b000a015c6668447020210840008481006100f602c81010072002c86480d701f100060b2898b000206fc5d8403980b200e401e8035806a03ac8db403d8072015c02c815701a21b3c02781570b6e04048648059199a17cc03b80d501de1ce430c80ed095a0d0201cc00500ae014c080805900ee0eac8648039013e) (q (ReplayFast.packedGroup 3 0x3c56340118a5a002c2a3878f001a052ca0e8121094e20d441c92210a0a22a433b8441098a0fb401b400d801203ac087800b00062a5c5499151001e2a32004c0010006002454480170016039c003800d152e0e0c0a68a8d003e236c8a8927d244234744198a9314e619dc524907f020e0e340668a9508c2430c113400d833e003400b800100060024544801114be073c54a9355123a41ec0cf8a9300162a3407d938f0e360b8c524401181ae0024001819f1526004454680e7003e005c0058013003229cc09d81270f8600ea00cc0110012000c0cf8001151a2a2400b81cf152a18f40a085310f2a002c1c882890032) (ReplayFast.packedGroup 2 0x1a0024087800b0002000c8d391510029000e0008009021e000c55b800f1581000e006800b06ea0024087909d0006044456f4003801600341ba8007001203ac087800301ce0534088800480030024075810f00022ac456e8abd0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36281 : (runProg 6 (evenMask 217) (s36281,get4 s36281 0) p36281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3316 128),(R Z7667 u44 44),(R u1 Z3 1)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨(R u103 Z1808 103),Z5678,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u20 Z2647 20),(R Z6636 u44 44),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z3644,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 Z1255 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5867,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,Z6946,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5232,Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z6140 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,(R (R Z7240 u28 28) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4176 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),Z5505,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2501 49),(R Z6464 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3093,Z7527,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R (R Z7707 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z1155,(R (R Z5068 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1846,(R Z5733 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R Z6753 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3713,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1330 u28 28),(R (R Z5153 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5989,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2835,(R Z6982 u28 28),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z519 12),Z3875,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),Z5271,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3005,Z7320,Z3005,Z3005⟩⟩,⟨⟨Z980,Z4238,Z980,Z980⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5541,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z7547 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7734 u44 44),(R u65 Z66 65)⟩,⟨Z1186,(R (R Z5100 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨Z2750,Z6819,Z2750,Z2750⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3761,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1353,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1353,Z1353⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨Z2867,Z7083,Z2867,Z2867⟩⟩,⟨⟨Z564,(R (R Z4130 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1491 93),Z5303,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3033,(R Z7378 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R (R u20 Z1010 20) u28 28),Z4366,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,(R (R Z7580 u28 28) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R Z7810 u104 104),(R u1 Z103 1)⟩,⟨Z1210,(R (R Z5117 u14 14) u78 78),Z1210,Z1210⟩,⟨Z1941,Z5810,Z1941,Z1941⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z382 72),Z3813,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R u113 Z2934 113),(R (R Z7145 u44 44) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4154 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6426,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3054,(R Z7505 u44 44),Z3054,Z3054⟩⟩,⟨⟨Z1107,Z4542,Z1107,Z1107⟩,⟨Z1757,(R Z5637 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u128 Z3300 128),(R (R Z7636 u28 28) u44 44),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3320,Z7673,(R u1 Z13 1)⟩,⟨Z1138,Z4678,Z1138,Z1138⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨Z2660,(R Z6648 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z195 1),Z3652,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5922 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2817,Z6950,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z462 12),Z3855,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1412,(R Z5240 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R Z7245 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z926,(R (R Z4183 u14 14) u78 78),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5522,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6472,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,Z7533,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R (R Z7713 u28 28) u44 44),(R u1 Z36 1)⟩,⟨Z1169,(R (R Z5072 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3719,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1337,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z5994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,(R Z6994 u44 44),Z2844,Z2844⟩⟩,⟨⟨Z550,Z3879,Z550,Z550⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6270,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3012,(R (R Z7345 u28 28) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z986 u84 84),Z4252,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,Z5548,Z1637,Z1637⟩,⟨(R u49 Z2524 49),(R Z6514 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3195 128),Z7552,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R Z7748 u44 44),(R u65 Z70 65)⟩,⟨Z1195,(R (R Z5104 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z5759,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6823,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z334 72),Z3765,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1357,(R (R Z5181 u14 14) u78 78),Z1357,Z1357⟩,⟨(R Z2213 u44 44),Z6032,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2873,(R Z7087 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4135 u14 14) u78 78),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1495 93),Z5309,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,Z7489,Z3038,Z3038⟩⟩,⟨⟨(R (R u20 Z1015 20) u28 28),Z4426,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5593,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3246 128),(R Z7590 u44 44),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7835,(R u65 Z117 65)⟩,⟨(R u20 Z1219 20),(R (R Z5122 u14 14) u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨Z2780,(R (R Z6856 u44 44) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3821,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨Z2273,(R Z6076 u44 44),Z2273,Z2273⟩,⟨Z2947,Z7165,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1533 93),(R Z5474 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),Z6434,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7509,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1117,Z4551,Z1117,Z1117⟩,⟨(R Z1762 u106 106),Z5645,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),(R Z6606 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u128 Z3304 128),(R Z7640 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7689 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z1143,(R (R Z5059 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1824,Z5714,Z1824,Z1824⟩,⟨Z2668,Z6660,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z6957,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3859,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1452,Z5248,Z1452,Z1452⟩,⟨(R u109 Z2318 109),(R Z6189 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,Z7285,Z2994,Z2994⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4188 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),Z5530,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6482,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7537,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7718 u28 28),(R u1 Z41 1)⟩,⟨Z1173,(R (R Z5091 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1860,Z5742,Z1860,Z1860⟩,⟨Z2734,(R Z6799 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z314,Z3735,Z314,Z314⟩,⟨Z1344,(R (R Z5162 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2156,(R Z6001 u44 44),Z2156,Z2156⟩,⟨Z2852,(R Z7016 u44 44),Z2852,Z2852⟩⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,⟨(R u29 Z1483 29),Z5283,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6356,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3021,(R Z7350 u28 28),Z3021,Z3021⟩⟩,⟨⟨(R u20 Z993 20),Z4334,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u128 Z1645 128),Z5555,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R (R Z7769 u44 44) u104 104),(R u1 Z89 1)⟩,⟨Z1199,(R (R Z5109 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1924,Z5785,Z1924,Z1924⟩,⟨Z2768,(R (R Z6832 u28 28) u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,(R (R Z5185 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨(R u128 Z2881 128),Z7091,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4142 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R Z6408 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3044,(R Z7493 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1057 29),Z4477,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1733,Z5605,Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R Z6572 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 Z3292 128),(R Z7608 u104 104),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1235 72),(R (R Z5126 u14 14) u78 78),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z1971 u104 104),(R Z5847 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,(R Z6865 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3825,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1396,Z5221,Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u106 106),Z6084,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2962,(R Z7207 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4167 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5480,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6444,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3084 128),(R (R Z7515 u28 28) u44 44),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z1122,Z4565,Z1122,Z1122⟩,⟨(R Z1786 u39 39),Z5653,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6616 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u128 Z3308 128),Z7646,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R Z7694 u28 28),(R u65 Z26 65)⟩,⟨Z1147,(R (R Z5063 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1831,Z5720,Z1831,Z1831⟩,⟨(R Z2677 u84 84),Z6682,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z257,Z3691,Z257,Z257⟩,⟨Z1316,(R (R Z5148 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2051 u39 39),Z5982,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2830 103),(R Z6974 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R (R Z1464 u76 76) u84 84),Z5263,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R Z6204 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2998 u106 106),Z7311,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z936,Z4210,Z936,Z936⟩,⟨Z1604,Z5536,Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R Z6496 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7542 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7723 u28 28),(R u65 Z62 65)⟩,⟨Z1180,(R (R Z5096 u14 14) u78 78),Z1180,Z1180⟩,⟨(R Z1867 u104 104),Z5747,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2743,(R Z6810 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3756,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1348,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1348,Z1348⟩,⟨(R Z2160 u44 44),Z6008,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2862 u64 64),(R Z7042 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z3958,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5296 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6364,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3029,Z7364,Z3029,Z3029⟩⟩,⟨⟨(R u20 Z1001 20),Z4352,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5570 u106 106),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2550 113),(R Z6541 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),Z7572,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R (R Z7797 u44 44) u104 104),(R u1 Z99 1)⟩,⟨Z1203,(R (R Z5113 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1936,Z5802,Z1936,Z1936⟩,⟨Z2772,(R Z6837 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1382 u28 28),(R (R Z5189 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2231,Z6056,Z2231,Z2231⟩,⟨(R u49 Z2908 49),(R Z7100 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4148 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),Z5445,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),(R Z6418 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3048,(R Z7501 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1082 93),Z4530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z5615,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u128 Z3296 128),Z7625,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u72 Z1243 72),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z1975,Z5858,Z1975,Z1975⟩,⟨Z2789,Z6887,Z2789,Z2789⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5228 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2968,(R Z7216 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4171 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5501,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6456,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3089 128),Z7522,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z1128,(R Z4595 u106 106),Z1128,Z1128⟩,⟨(R Z1791 u39 39),Z5660,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u20 Z2635 20),(R Z6624 u104 104),(R u20 Z2635 20),(R u20 Z2635 20)⟩,⟨(R u128 Z3312 128),(R (R Z7660 u44 44) u104 104),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R Z7668 u44 44),(R u1 Z4 1)⟩,⟨Z1135,Z4612,Z1135,Z1135⟩,⟨(R u103 Z1809 103),Z5697,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u20 Z2648 20),(R Z6638 u44 44),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u72 Z174 72),Z3645,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1266 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2022 103),Z5868,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,Z6947,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),Z3850,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5233,Z1409,Z1409⟩,⟨(R u45 Z2305 45),(R Z6144 u44 44),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2976,(R (R Z7241 u28 28) u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4178 u14 14) u78 78),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1569 29),Z5508,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2503 49),(R Z6466 u44 44),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u128 Z3095 128),Z7529,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R (R Z7708 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1158,(R (R Z5069 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1847,(R Z5735 u106 106),Z1847,Z1847⟩,⟨Z2705,(R Z6757 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z277 72),Z3715,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1333 u28 28),(R (R Z5154 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2056 u8 8),Z5990,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2840,(R (R Z6984 u28 28) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z520 12),Z3876,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1471 29),Z5273,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),(R Z6262 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3006,(R Z7332 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R Z983 u84 84),Z4240,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5542,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R Z7548 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7735,(R u65 Z67 65)⟩,⟨Z1187,(R (R Z5101 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u45 Z1879 45),(R Z5754 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2752,Z6820,Z2752,Z2752⟩⟩,⟨⟨(R u72 Z331 72),Z3762,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1354,(R (R Z5178 u14 14) u78 78),Z1354,Z1354⟩,⟨(R Z2210 u44 44),Z6018,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z2868 128),(R Z7084 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4131 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5304,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6380,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,(R Z7379 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R (R u20 Z1011 20) u28 28),Z4378,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5586,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6550,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 Z3242 128),(R (R Z7581 u28 28) u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z7818 u44 44),(R u1 Z104 1)⟩,⟨(R u20 Z1212 20),(R (R Z5118 u14 14) u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1943,Z5811,Z1943,Z1943⟩,⟨Z2777,(R Z6848 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3816,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2239,(R Z6070 u104 104),Z2239,Z2239⟩,⟨(R u113 Z2939 113),(R Z7148 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4155 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),Z5464,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6428,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7506,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1108,Z4543,Z1108,Z1108⟩,⟨(R Z1759 u106 106),Z5638,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 Z3301 128),(R Z7637 u28 28),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7674,(R u1 Z18 1)⟩,⟨Z1139,Z4692,Z1139,Z1139⟩,⟨Z1819,Z5708,Z1819,Z1819⟩,⟨Z2662,Z6654,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z207 1),Z3656,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5954,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6951 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z473 12),Z3856,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6182,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z7250 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z927,(R (R Z4184 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1583 93),Z5523,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6474,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,Z7534,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R (R Z7714 u28 28) u44 44),(R u1 Z38 1)⟩,⟨Z1170,(R (R Z5088 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1854,Z5739,Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z6794,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3722,Z292,Z292⟩,⟨Z1341,(R (R Z5159 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5996,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7004,Z2846,Z2846⟩⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,⟨(R u29 Z1475 29),Z5280,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6350,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,(R (R Z7346 u28 28) u44 44),Z3017,Z3017⟩⟩,⟨⟨Z988,Z4314,Z988,Z988⟩,⟨(R u128 Z1639 128),Z5549,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2525 49),(R Z6516 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3196 128),Z7553,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R Z7749 u44 44),(R u65 Z71 65)⟩,⟨Z1196,(R (R Z5105 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u109 Z1906 109),(R Z5768 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,(R Z6829 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3767,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1358,(R (R Z5182 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2214 u44 44),Z6034,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z2875 128),(R Z7088 u44 44),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4136 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5310,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6402,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3041,(R Z7490 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z1042,Z4427,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6560,Z2574,Z2574⟩,⟨(R u128 Z3247 128),(R Z7598 u44 44),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7844,(R u65 Z118 65)⟩,⟨Z1229,(R (R Z5123 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1967,Z5816,Z1967,Z1967⟩,⟨Z2781,(R Z6857 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z391 72),Z3822,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨Z2276,Z6078,Z2276,Z2276⟩,⟨Z2952,Z7203,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1535 93),Z5476,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6436,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3079 128),(R Z7512 u28 28),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z1118,Z4553,Z1118,Z1118⟩,⟨(R Z1763 u106 106),Z5646,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u128 Z3305 128),(R Z7641 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R (R Z7690 u28 28) u44 44),(R u65 Z23 65)⟩,⟨Z1144,(R (R Z5060 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2671,Z6668,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z5976,Z2042,Z2042⟩,⟨(R u103 Z2827 103),(R Z6960 u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3860,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5249,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),(R Z6191 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2995 u106 106),Z7307,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z931 u84 84),Z4194,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),Z5531,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7539 u44 44) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7719 u28 28),(R u1 Z42 1)⟩,⟨Z1175,(R (R Z5092 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1864,Z5743,Z1864,Z1864⟩,⟨Z2737,Z6800,Z2737,Z2737⟩⟩,⟨⟨Z317,Z3737,Z317,Z317⟩,⟨Z1345,(R (R Z5163 u14 14) u78 78),Z1345,Z1345⟩,⟨(R Z2157 u44 44),(R Z6002 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2853,(R Z7017 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z557,Z3884,Z557,Z557⟩,⟨(R u93 Z1484 93),Z5284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z6358 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3023,(R Z7355 u44 44),Z3023,Z3023⟩⟩,⟨⟨(R u20 Z995 20),Z4336,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5557,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,(R Z7567 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R Z7770 u104 104),(R u1 Z90 1)⟩,⟨Z1200,(R (R Z5110 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1925,Z5788,Z1925,Z1925⟩,⟨Z2769,(R Z6833 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,(R (R Z5186 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨(R u128 Z2884 128),Z7092,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z724,(R (R Z4143 u14 14) u78 78),Z724,Z724⟩,⟨Z1500,(R Z5436 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3045,(R Z7494 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1070 93),Z4514,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R Z6573 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 Z3293 128),(R Z7612 u44 44),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,(R (R Z5127 u14 14) u78 78),Z1236,Z1236⟩,⟨(R Z1972 u104 104),(R Z5851 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R Z6866 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1400,Z5224,Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u106 106),Z6086,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2963,(R Z7208 u44 44),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4168 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z6450 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3085 128),(R Z7516 u28 28),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z1124,Z4588,Z1124,Z1124⟩,⟨(R Z1787 u39 39),Z5657,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6618 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u128 Z3309 128),(R Z7653 u44 44),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R (R Z7698 u28 28) u44 44),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z5064 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1834,Z5721,Z1834,Z1834⟩,⟨(R Z2678 u84 84),Z6684,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3707,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1327,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1327,Z1327⟩,⟨(R (R Z2052 u8 8) u39 39),Z5984,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2831,(R Z6975 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z513 12),Z3868,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5265,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R Z6206 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7312 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u20 Z941 20),Z4216,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6500 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R Z7543 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z7724 u28 28),(R u65 Z63 65)⟩,⟨Z1181,(R (R Z5097 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1868,Z5748,Z1868,Z1868⟩,⟨Z2747,(R Z6811 u44 44),Z2747,Z2747⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3758,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1349,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1349,Z1349⟩,⟨Z2161,Z6010,Z2161,Z2161⟩,⟨(R Z2864 u64 64),Z7054,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4122 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),Z5299,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z6370 u104 104),Z2382,Z2382⟩,⟨Z3030,(R (R Z7370 u44 44) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u20 Z1002 20),Z4354,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5573,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2551 113),(R Z6542 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),Z7573,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R (R Z7798 u44 44) u104 104),(R u1 Z100 1)⟩,⟨Z1205,(R (R Z5114 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1383 u28 28),(R (R Z5190 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,(R Z6058 u28 28),Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z7110 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4149 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6420 u104 104),Z2435,Z2435⟩,⟨Z3049,Z7502,Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1083 93),Z4531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5616,Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u128 Z3297 128),(R Z7633 u28 28),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u72 Z1247 72),(R (R Z5132 u14 14) u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z1976 u104 104),Z5859,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2791,(R Z6894 u44 44),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5229,Z1405,Z1405⟩,⟨(R u45 Z2298 45),Z6124,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2969,(R Z7227 u28 28),Z2969,Z2969⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4172 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z6458,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3090 128),(R Z7523 u104 104),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z1131,(R Z4596 u106 106),Z1131,Z1131⟩,⟨(R u103 Z1796 103),Z5666,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u20 Z2641 20),(R Z6630 u44 44),(R u20 Z2641 20),(R u20 Z2641 20)⟩,⟨(R u128 Z3313 128),(R Z7661 u104 104),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R Z7669 u44 44),(R u1 Z6 1)⟩,⟨Z1136,(R Z4668 u106 106),Z1136,Z1136⟩,⟨(R u103 Z1810 103),Z5700,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2649,(R Z6640 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z180 72),Z3649,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1267 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5871,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z6948 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,Z3852,Z455,Z455⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z6148,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,(R Z7242 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u20 Z896 20),(R (R Z4179 u14 14) u78 78),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1580 93),Z5516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z6468 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3096 128),(R Z7531 u104 104),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R (R Z7709 u28 28) u104 104),(R u65 Z34 65)⟩,⟨Z1160,(R (R Z5070 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1848,(R Z5736 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z6768 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3716,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1335,(R (R Z5155 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨Z2841,(R Z6986 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z522 12),Z3877,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),Z5274,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z6264 u104 104),Z2329,Z2329⟩,⟨Z3009,(R Z7336 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R Z984 u84 84),Z4244,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5544 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R Z6510 u28 28),Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R Z7549 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7741 u44 44) u104 104),(R u65 Z68 65)⟩,⟨Z1192,(R (R Z5102 u14 14) u78 78),Z1192,Z1192⟩,⟨(R Z1894 u39 39),Z5756,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2754,(R Z6821 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z332 72),Z3763,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,(R (R Z5179 u14 14) u78 78),Z1355,Z1355⟩,⟨(R Z2211 u44 44),Z6020,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2870,Z7085,Z2870,Z2870⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4132 u14 14) u78 78),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6382,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,(R Z7381 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),Z4384,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3243 128),(R Z7582 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7820 u44 44),(R u65 Z115 65)⟩,⟨(R u20 Z1214 20),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1945,Z5812,Z1945,Z1945⟩,⟨Z2778,(R Z6849 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z385 72),Z3818,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2240,(R Z6072 u104 104),Z2240,Z2240⟩,⟨Z2942,(R Z7153 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z776,(R (R Z4156 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1530 93),Z5471,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6430,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7507,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1111,Z4546,Z1111,Z1111⟩,⟨(R Z1760 u106 106),Z5643,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u128 Z3302 128),(R Z7638 u28 28),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7675,(R u65 Z19 65)⟩,⟨Z1140,Z4705,Z1140,Z1140⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2665,Z6656,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3668,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5956,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z6952 u44 44),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z475 12),Z3857,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1443,Z5244,Z1443,Z1443⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R (R Z7265 u44 44) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z928,(R (R Z4186 u14 14) u78 78),Z928,Z928⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6476,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7535,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R (R Z7715 u28 28) u44 44),(R u1 Z39 1)⟩,⟨Z1171,(R (R Z5089 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1858,Z5740,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z6795 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3724,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R (R Z5160 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z5998 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,(R (R Z7009 u44 44) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,⟨(R u29 Z1476 29),Z5281,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,(R Z7347 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u20 Z990 20),Z4322,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u128 Z1641 128),Z5550,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2527 49),(R Z6524 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3198 128),Z7554,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z87,Z3531,(R Z7751 u44 44),Z87⟩,⟨Z1197,(R (R Z5106 u14 14) u78 78),Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5770 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R Z6830 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3771,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1359,(R (R Z5183 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2217,Z6038,Z2217,Z2217⟩,⟨(R u128 Z2877 128),Z7089,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4138 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z6404,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3042,Z7491,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2575,Z6564,Z2575,Z2575⟩,⟨Z3263,(R (R Z7605 u44 44) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,Z7846,(R u65 Z125 65)⟩,⟨(R u72 Z1230 72),(R (R Z5124 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1968,(R Z5840 u106 106),Z1968,Z1968⟩,⟨Z2782,(R Z6863 u44 44),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3823,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1394,Z5219,Z1394,Z1394⟩,⟨Z2285,Z6080,Z2285,Z2285⟩,⟨Z2958,Z7205,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4165 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),Z5477,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2474 80),Z6438,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3080,(R Z7513 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z1119,Z4556,Z1119,Z1119⟩,⟨Z1765,Z5651,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6610 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 Z3306 128),Z7643,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R Z7691 u28 28),(R u65 Z24 65)⟩,⟨Z1145,(R (R Z5061 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨Z2675,Z6676,Z2675,Z2675⟩⟩,⟨⟨Z244,Z3689,Z244,Z244⟩,⟨Z1304,(R (R Z5146 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨Z2828,(R Z6971 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3861,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1462 u76 76),Z5253,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2320 109),(R Z6192 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2996 u106 106),Z7308,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z932 u84 84),Z4200,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),Z5533,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6486,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7540 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7720 u28 28),(R u1 Z44 1)⟩,⟨Z1178,(R (R Z5093 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z1865 u104 104),Z5744,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2738,Z6806,Z2738,Z2738⟩⟩,⟨⟨(R Z321 u8 8),Z3739,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1346,(R (R Z5164 u14 14) u78 78),Z1346,Z1346⟩,⟨(R Z2158 u44 44),(R Z6004 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2856,Z7029,Z2856,Z2856⟩⟩,⟨⟨Z558,Z3885,Z558,Z558⟩,⟨(R u93 Z1485 93),(R Z5294 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z6360 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,Z7357,Z3026,Z3026⟩⟩,⟨⟨(R u20 Z996 20),Z4346,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u80 Z1649 80),Z5558,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2532 49),(R Z6538 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3228,(R Z7570 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R Z7776 u44 44),(R u1 Z91 1)⟩,⟨Z1201,(R (R Z5111 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1928,(R Z5797 u106 106),Z1928,Z1928⟩,⟨Z2770,(R Z6834 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨Z1380,(R (R Z5187 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2225,Z6052,Z2225,Z2225⟩,⟨(R Z2889 u104 104),Z7093,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4146 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6412,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3046,Z7495,Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1076 93),Z4518,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z5612,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6574 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u128 Z3294 128),(R Z7614 u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1237 72),(R (R Z5128 u14 14) u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z1973 u104 104),Z5853,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,(R Z6867 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5225,Z1401,Z1401⟩,⟨(R Z2293 u76 76),Z6090,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4169 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5499,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),(R Z6452 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3087,(R Z7517 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z1125,(R Z4593 u106 106),Z1125,Z1125⟩,⟨(R Z1788 u39 39),Z5658,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R Z6620 u104 104),Z2626,Z2626⟩,⟨(R u128 Z3310 128),Z7654,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u65 Z28 65)⟩,⟨Z1151,(R (R (R Z5066 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨Z1837,Z5723,Z1837,Z1837⟩,⟨(R Z2679 u84 84),(R Z6724 u44 44),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3708,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1328 u28 28),(R (R Z5151 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5986 u28 28),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z6976,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z516 12),Z3873,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1468 29),Z5267,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3000,(R Z7313 u44 44),Z3000,Z3000⟩⟩,⟨⟨Z962,Z4220,Z962,Z962⟩,⟨(R (R Z1627 u16 16) u28 28),Z5539,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2517 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3176,(R Z7544 u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7725 u28 28),(R u65 Z64 65)⟩,⟨Z1183,(R (R Z5098 u14 14) u78 78),Z1183,Z1183⟩,⟨(R Z1869 u104 104),Z5749,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2748,Z6812,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z328 72),Z3759,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1350,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1350,Z1350⟩,⟨(R Z2162 u44 44),Z6012,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2865 u64 64),(R Z7061 u44 44),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4123 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5301,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z6372 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,(R Z7372 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u20 Z1005 20),Z4358,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5577,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6544 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),Z7575,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R (R Z7799 u44 44) u104 104),(R u1 Z101 1)⟩,⟨(R u20 Z1206 20),(R (R Z5115 u14 14) u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1939,Z5808,Z1939,Z1939⟩,⟨Z2774,(R Z6840 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z380 72),Z3801,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1384 u28 28),(R (R Z5191 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R u113 Z2927 113),(R Z7111 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,(R (R Z4151 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1507 29),Z5455,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6422 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3050,Z7503,Z3050,Z3050⟩⟩,⟨⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1751,Z5620,Z1751,Z1751⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u128 Z3298 128),(R Z7634 u28 28),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3639,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R Z1249 u84 84),(R (R Z5133 u14 14) u78 78),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2015 103),Z5863,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2792,Z6918,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z6130,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2970,(R Z7231 u44 44),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4174 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5503,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6460,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3091 128),(R Z7524 u44 44),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z1132,Z4600,Z1132,Z1132⟩,⟨(R u103 Z1797 103),Z5668,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2645,(R Z6632 u44 44),Z2645,Z2645⟩,⟨(R u128 Z3314 128),(R Z7662 u104 104),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R Z7670 u44 44),(R u1 Z10 1)⟩,⟨Z1137,(R Z4671 u106 106),Z1137,Z1137⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2659,(R Z6644 u44 44),Z2659,Z2659⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3651,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1278,(R (R Z5138 u14 14) u78 78),Z1278,Z1278⟩,⟨(R (R u103 Z2025 103) u104 104),Z5872,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6949,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2983,(R Z7243 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z908,(R (R Z4182 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3097 128),(R Z7532 u44 44),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R (R Z7712 u28 28) u44 44),Z35⟩,⟨Z1167,(R (R Z5071 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1852,(R Z5737 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2713 113),(R Z6772 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3718,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1336,(R (R Z5156 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5993,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z6987 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R u29 Z1473 29),Z5276,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z6266 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3011,Z7337,Z3011,Z3011⟩⟩,⟨⟨(R Z985 u84 84),Z4250,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5547,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6512 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R Z7550 u44 44),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,(R Z7742 u104 104),(R u65 Z69 65)⟩,⟨Z1193,(R (R Z5103 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5757,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2756,(R Z6822 u44 44),Z2756,Z2756⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3764,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1356,(R (R Z5180 u14 14) u78 78),Z1356,Z1356⟩,⟨(R Z2212 u44 44),Z6024,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z2871 128),Z7086,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4134 u14 14) u78 78),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1494 93),Z5308,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6384,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3037,Z7390,Z3037,Z3037⟩⟩,⟨⟨(R (R u20 Z1014 20) u28 28),Z4408,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3244 128),(R Z7583 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R Z7825 u44 44),(R u65 Z116 65)⟩,⟨Z1216,(R (R Z5121 u14 14) u78 78),Z1216,Z1216⟩,⟨Z1956,Z5813,Z1956,Z1956⟩,⟨Z2779,Z6850,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3820,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2241,(R Z6074 u44 44),Z2241,Z2241⟩,⟨Z2946,(R Z7154 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6432,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7508,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1114,Z4550,Z1114,Z1114⟩,⟨Z1761,Z5644,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u128 Z3303 128),(R Z7639 u28 28),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7680,(R u65 Z21 65)⟩,⟨Z1142,(R (R Z5058 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1822,Z5713,Z1822,Z1822⟩,⟨Z2666,Z6658,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5958,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,Z6953,Z2822,Z2822⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3858,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1446,Z5245,Z1446,Z1446⟩,⟨(R u109 Z2317 109),Z6186,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2993 u106 106),(R Z7272 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z929,(R (R Z4187 u14 14) u78 78),Z929,Z929⟩,⟨(R u93 Z1591 93),Z5528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6480,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R (R Z7716 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z1172,(R (R Z5090 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1859,Z5741,Z1859,Z1859⟩,⟨Z2731,(R Z6798 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1343,(R (R Z5161 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2133 u106 106),(R Z6000 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2850,(R Z7011 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z555,Z3882,Z555,Z555⟩,⟨(R u29 Z1477 29),Z5282,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6354,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3020,(R Z7348 u28 28),Z3020,Z3020⟩⟩,⟨⟨(R u20 Z992 20),Z4326,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5554,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2528 49),Z6533,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3199 128),Z7555,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7761,Z88⟩,⟨Z1198,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5784,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,(R (R Z6831 u28 28) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1360,(R (R Z5184 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨Z2879,Z7090,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4139 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5422,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6406 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3043,Z7492,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1056 29),Z4471,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6570 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3291 128),(R Z7606 u104 104),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,(R (R Z5125 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1969,(R Z5842 u106 106),Z1969,Z1969⟩,⟨Z2783,(R Z6864 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3824,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨(R (R Z2290 u76 76) u106 106),Z6082,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2959,Z7206,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4166 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6440,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3083 128),(R (R Z7514 u28 28) u104 104),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z1121,(R Z4564 u106 106),Z1121,Z1121⟩,⟨Z1773,Z5652,Z1773,Z1773⟩,⟨(R u113 Z2615 113),(R Z6612 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u128 Z3307 128),(R Z7645 u44 44),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R Z7692 u28 28),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z5062 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1830,(R Z5718 u106 106),Z1830,Z1830⟩,⟨(R Z2676 u84 84),Z6680,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1307,(R (R Z5147 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6973,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3864,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5262,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),(R Z6202 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2997 u106 106),Z7310,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z933 u84 84),Z4208,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5535 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6488,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7541 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7721 u28 28),(R u1 Z45 1)⟩,⟨Z1179,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1179,Z1179⟩,⟨(R Z1866 u104 104),Z5746,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2742,(R Z6807 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3741,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1347,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z6006,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2859,Z7039,Z2859,Z2859⟩⟩,⟨⟨(R Z559 u76 76),Z3886,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5295 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6362,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3028,(R Z7363 u44 44),Z3028,Z3028⟩⟩,⟨⟨(R u20 Z999 20),Z4350,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u128 Z1650 128),(R Z5566 u106 106),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2549 113),(R Z6540 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3229,(R Z7571 u44 44),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7789,(R u1 Z92 1)⟩,⟨(R u20 Z1202 20),(R (R Z5112 u14 14) u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1930,(R Z5800 u106 106),Z1930,Z1930⟩,⟨Z2771,(R Z6835 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1381 u28 28),(R (R Z5188 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u49 Z2895 49),(R Z7099 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4147 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5441,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6416,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3047,Z7497,Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4527 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z5613,Z1736,Z1736⟩,⟨(R u49 Z2586 49),(R Z6576 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u128 Z3295 128),Z7618,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1241 72),(R (R Z5129 u14 14) u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z1974 u104 104),Z5854,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z3829,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u106 106),Z6118,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2967,Z7215,Z2967,Z2967⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4170 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5500,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z6454,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3088,(R Z7519 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z1127,(R Z4594 u106 106),Z1127,Z1127⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,⟨Z2628,(R Z6622 u104 104),Z2628,Z2628⟩,⟨(R u128 Z3311 128),Z7655,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3373,(R (R Z7706 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z1154,(R (R Z5067 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1839 u44 44),Z5724,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2680 u84 84),(R Z6741 u44 44),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3710,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1329 u28 28),(R (R Z5152 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5988 u28 28),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z6980,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z518 12),Z3874,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z5268,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3004,Z7314,Z3004,Z3004⟩⟩,⟨⟨Z979,Z4232,Z979,Z979⟩,⟨(R (R Z1628 u28 28) u64 64),Z5540,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),(R Z7546 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R Z7733 u104 104),(R u65 Z65 65)⟩,⟨Z1184,(R (R Z5099 u14 14) u78 78),Z1184,Z1184⟩,⟨(R Z1870 u104 104),Z5750,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,(R Z6818 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z329 72),Z3760,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1352,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1352,Z1352⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨(R Z2866 u64 64),Z7082,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4124 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),Z5302,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z6376 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,(R Z7377 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R u20 Z1008 20),Z4362,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5578,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z7578 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R (R Z7800 u44 44) u104 104),(R u1 Z102 1)⟩,⟨(R u20 Z1208 20),(R (R Z5116 u14 14) u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1940,Z5809,Z1940,Z1940⟩,⟨Z2775,(R Z6841 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3811,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1385 u28 28),(R (R Z5192 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2237,Z6064,Z2237,Z2237⟩,⟨(R u113 Z2933 113),(R Z7130 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4152 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1509 29),Z5459,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6424 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3052,(R Z7504 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z1095,Z4538,Z1095,Z1095⟩,⟨Z1754,Z5621,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z6588,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u128 Z3299 128),(R (R Z7635 u28 28) u104 104),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3642,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1254,(R (R Z5134 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5864,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2794,(R Z6925 u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5231,Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6132,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2972,Z7232,Z2972,Z2972⟩⟩,⟨⟨Z883,(R (R Z4175 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),(R Z6462 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3092,Z7525,Z3092,Z3092⟩⟩,⟨⟨Z1133,Z4601,Z1133,Z1133⟩,⟨(R u103 Z1798 103),Z5675,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u20 Z2646 20),(R Z6634 u44 44),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨(R u128 Z3315 128),(R Z7663 u104 104),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36281 ok36281)
