import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 1071965575314260038) (lf 57349)) (node (lf 819750800901554310) (lf 95662746656814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702576) (lf 7896026213243641315372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321693) (lf 1130531063778312272) (lf 6510321693) (lf 6510321693))) (node (node (lf 109960357789828) (lf 3473695) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189316623) (lf 15033172008) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 9372081006510169096264) (lf 14027399367) (lf 14027399367)) (node (lf 1089999768121016482) (lf 7674638242969750470664) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764785684) (lf 138552156323916) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412361) (lf 698140415144149006) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501005) (lf 936849887495585812) (lf 8389501005) (lf 8389501005))) (node (node (lf 1286173) (lf 327715) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 7895981169550786134046) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 1130512369261789222) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566517) (lf 1062950678135930916) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335443) (lf 16980385985) (lf 1108015263054217324) (lf 1335443)) (node (lf 10920940892388331913224) (lf 112161125417036) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12953526449) (lf 7822239238048180518958) (lf 12953526449) (lf 12953526449)) (node (lf 16980353181) (lf 1108004265991782488) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957888517) (lf 3391789) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318524477583) (lf 100067235512366) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 698139315229851656) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876133) (lf 7969930263337716285448) (lf 1876133) (lf 1876133))) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 9076536757075279380502) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14966579351) (lf 13690830915) (lf 14966579351) (lf 14966579351)) (node (lf 2056371) (lf 7896107270340352737310) (lf 2056371) (lf 2056371)) (node (lf 5973401673) (lf 936845489918836784) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 9076861023945032040484) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 8707836094666878156880) (lf 11074183301)) (node (lf 59926672416805) (lf 109961632350236) (lf 59926672416805) (lf 59926672416805)) (node (lf 116561924391044) (lf 7527172400960118521908) (lf 116561924391044) (lf 116561924391044)) (node (lf 14967038111) (lf 1108015258960576620) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707914) (lf 3522871) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458444) (lf 1044920334828765192) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040911015) (lf 828759097855049740) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832446984211) (lf 3178869) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957911) (lf 6715398554930970476572) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 792718756635082774) (lf 14295916693) (lf 14295916693)) (node (lf 131407344877742) (lf 8560226081394077073430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 94563234840616) (lf 12953559221) (lf 12953559221)) (node (lf 123159866671304) (lf 114361557975067) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310192311) (lf 8560181054193896308774) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 103915728511141) (lf 10603839518) (lf 103915728511141) (lf 103915728511141)) (node (lf 126457260597382) (lf 9298113876334496874550) (lf 126457260597382) (lf 126457260597382)) (node (lf 843877) (lf 8559964864919107715080) (lf 843877) (lf 843877))) (node (node (lf 86871016292486) (lf 3260743) (lf 86871016292486) (lf 86871016292486)) (node (lf 12886352046) (lf 116561118134336) (lf 12886352046) (lf 12886352046)) (node (lf 61028331806791) (lf 747682759690207244) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638249672) (lf 8781442890692871716878) (lf 15638249672) (lf 15638249672))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 936838892849070116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657385143260282928) (lf 8560036937906308562980) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1026919682631049378) (lf 819744752982736926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 1144024264971190312) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 936857584546742342) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 7969930285327948841008) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 1062963873617641552) (lf 90119)) (node (lf 8486322024707295297670) (lf 954862087988478004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028272) (lf 9371846803936382615596) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3227941) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 98967589650476) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013063) (lf 1144026463994495052) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852630117) (lf 9002803816279254106120) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025331) (lf 15033172046) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 1130494775464869902) (lf 6510223437) (lf 6510223437)) (node (lf 110016824868412175078228012) (lf 1098979474081218580) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12684861589) (lf 11678277678) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558540946620442) (lf 7822203200455068467230) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676543674628493180980) (lf 8560181053094384680996) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1409359877) (lf 139654889996480) (lf 8707800060372300988486) (lf 1409359877)) (node (lf 7181033515) (lf 138549404860494) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 864786791201767470) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 1071984265065775208) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887797112474035109892) (lf 3457327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403519221903) (lf 11677581358) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 747682759421771784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 9076734907762302648328) (lf 7047274535) (lf 7047274535))) (node (node (lf 954848892909928580) (lf 3309923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 7822131141761518780444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 738675560972320788) (lf 16309182611) (lf 16309182611)) (node (lf 7449960527) (lf 7969786155846221561878) (lf 7449960527) (lf 7449960527))) (node (node (lf 15100797085) (lf 14227767363) (lf 15100797085) (lf 15100797085)) (node (lf 9224227824150015983770) (lf 918821190637289502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973385289) (lf 1044931880975925296) (lf 5973385289) (lf 5973385289)) (node (lf 8523800663) (lf 7969786164642314584102) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1108016360619688046) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794827) (lf 3522875) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719401) (lf 105565330604086) (lf 3288719401) (lf 3288719401)) (node (lf 14027432139) (lf 1071941932593037320) (lf 14027432139) (lf 14027432139)) (node (lf 9076870068535266164902) (lf 1044936278015803404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488019) (lf 3309943) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 9371729701549977747484) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 1044920335768289302) (lf 134704738771093) (lf 134704738771093)) (node (lf 7449976937) (lf 8560262110191096102934) (lf 7449976937) (lf 7449976937))) (node (node (lf 1466531) (lf 819740898585133084) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 95662746484776) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 118759605100632) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 8707908129171172032550) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 138549069316126) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852103) (lf 7822338327135587500096) (lf 48933703852103) (lf 48933703852103)) (node (lf 843811) (lf 7969732104954111623176) (lf 843811) (lf 843811))) (node (node (lf 783713206178758790) (lf 3375437) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717969971) (lf 139650862661696) (lf 7717969971) (lf 7717969971)) (node (lf 43435743043599) (lf 138001058463756) (lf 43435743043599) (lf 43435743043599)) (node (lf 109412288176133265261412394) (lf 8781587005880947834894) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5972860937) (lf 3539325) (lf 5972860937) (lf 5972860937)) (node (lf 106115288719541) (lf 819741997224230942) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215052822) (lf 1130531060825522212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 7305703376888051138596) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368103) (lf 100059182333987) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 1144030862041055272) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 8560262124484747264048) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 17114783967) (lf 1044953873154637912) (lf 1138821)) (node (lf 26940786663433) (lf 1135007172595253302) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575609) (lf 1008900880974069804) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 1130538760359821392) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3227943) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 1135023662652096590) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1044936277747367944) (lf 16443580645) (lf 16443580645))) (node (node (lf 5704425477) (lf 3440987) (lf 5704425477) (lf 5704425477)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 936833944174329870) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 9002983966861419020308) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061472918) (lf 1130534359494672422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 8707800041680603316260) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 8707836089169320017990) (lf 2483200005)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 13758963845) (lf 9298077843139431333934) (lf 13758963845) (lf 13758963845)) (node (lf 6376054815) (lf 1108013062084804712) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3391797) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458746023) (lf 138550143057966) (lf 131404458746023) (lf 131404458746023)) (node (lf 7181295691) (lf 101165472743432) (lf 7181295691) (lf 7181295691)) (node (lf 7986798631) (lf 9076770936559321677832) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 85767141785628) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 1130512368053829652) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8523735087) (lf 972878684648833046) (lf 8523735087) (lf 8523735087))) (node (node (lf 15033680028) (lf 15033172003) (lf 15033680028) (lf 15033680028)) (node (lf 4362575901) (lf 1144001175227056158) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 1071953478740197424) (lf 123709622509781) (lf 123709622509781)) (node (lf 65428660084791) (lf 891813892429758502) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 9076861048134287851600) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 10603528222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323098192) (lf 6493920521460625080328) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9961448981879698046982) (lf 3440961) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 14832771277) (lf 1107970729612066824) (lf 14832771277) (lf 14832771277)) (node (lf 860233) (lf 8707908114877520871436) (lf 860233) (lf 860233))) (node (node (lf 118208171532423) (lf 3449251) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 819740899323330588) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 747687708499165220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7449944113) (lf 9076843001849941131286) (lf 7449944113) (lf 7449944113))) (node (node (lf 88255274378863047984037892) (lf 85767142006812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 954863182198259752) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 129754721378412) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 972878686393663536) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 12080021544) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 1135012667535769664) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 6494001586253917896712) (lf 1990885) (lf 1990885))) (node (node (lf 5570207763) (lf 3359055) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 1044920335097200652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 9076861011850404134926) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 86866653413406) (lf 12886417590) (lf 12886417590)) (node (lf 122610110881991) (lf 1098968479434702884) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 8707655926492527198244) (lf 16577880275) (lf 16577880275))) (node (node (lf 88858040197222780681601030) (lf 810742501865848876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 783720898397323308) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 8707908134668730171440) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1108004267937939544) (lf 1204359)) (node (lf 57727649128485) (lf 954868679756505152) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559225) (lf 9298113870836938735660) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 1062968269717995608) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624500363) (lf 3424553) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399305) (lf 9372081014206750490710) (lf 14027399305) (lf 14027399305)) (node (lf 1941733) (lf 7674737322161552801800) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1130531059349127182) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598604) (lf 828752501456273430) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399822) (lf 13422362659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 9371765731446508404766) (lf 1564827) (lf 1564827)) (node (lf 5973401685) (lf 101166882185264) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 8560262117887677497380) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1122437) (lf 3293443) (lf 9076843028238220197958) (lf 1122437)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369674957) (lf 9298113871936450363438) (lf 15369674957) (lf 15369674957)) (node (lf 15101321431) (lf 1099008061853302892) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 109963242962996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128656552321162) (lf 936833943771676680) (lf 128656552321162) (lf 128656552321162)) (node (lf 15638257863) (lf 9076861008551869251592) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838725143) (lf 3408241) (lf 5838725143) (lf 5838725143)) (node (lf 11437512780695877238806) (lf 1144000075715117084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509879316) (lf 1062934734143586324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 7674737329858134196246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15033958556) (lf 16912769148) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 810742494416699432) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 1107982275759226928) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421687) (lf 1062950678270148646) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 9076843038133824847960) (lf 4764917767)) (node (lf 130304007577771) (lf 100066161770526) (lf 130304007577771) (lf 130304007577771)) (node (lf 127007083520135) (lf 9371846809433940754486) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101272273) (lf 6493929528659879837704) (lf 15101272273) (lf 15101272273))) (node (node (lf 81605370723245044522893318) (lf 3547567) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105564995961004) (lf 139650191573046) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906611405) (lf 1130484879725854732) (lf 15906611405) (lf 15906611405)) (node (lf 128108541542600) (lf 6494001589552452780046) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963857191810515078) (lf 3187075) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322647) (lf 7822338307344378200092) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 101166076878884) (lf 65426915254295) (lf 65426915254295)) (node (lf 7315529777) (lf 6494001601647080685604) (lf 7315529777) (lf 7315529777))) (node (node (lf 125906229502117) (lf 1134992876326379548) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 105558351282216) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 134152767889524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206716105818216) (lf 1107986675215024176) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 4899282953) (lf 3522845) (lf 4899282953) (lf 4899282953)) (node (lf 8707709976289488486540) (lf 13690830888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 1144024264971239496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 13690847308) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 1071941932861472780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 6493992585651732906004) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 10940022812) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 1144001175226744862) (lf 499755) (lf 499755)) (node (lf 119311441649815) (lf 1130500274633703462) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 891813892295540772) (lf 2007157) (lf 2007157))) (node (node (lf 100617059360903) (lf 94568939372588) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 972891879123910736) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 936857586492899398) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 1107994372333289542) (lf 90117)) (node (lf 1035927981531652258) (lf 819754099167117364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187619047702576) (lf 7527136367765052981292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1062963871671484496) (lf 6241820749) (lf 6241820749))) (node (node (lf 13422895238) (lf 3490079) (lf 13422895238) (lf 13422895238)) (node (lf 61026184060967) (lf 16912449576) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270279) (lf 954875276826361932) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069))) (node (node (lf 1946329107) (lf 3408215) (lf 1946329107) (lf 1946329107)) (node (lf 11363716799950764670996) (lf 139651667968076) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5436465225) (lf 1130485979371716622) (lf 5436465225) (lf 5436465225)) (node (lf 8389500973) (lf 972878684514615316) (lf 8389500973) (lf 8389500973))) (node (node (lf 10478164998020038606868) (lf 1335336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516123) (lf 9371720695450234617886) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 936839992360697894) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 1071957877390688292) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 729663413244969092) (lf 17047716064) (lf 1108016362565845102) (lf 729663413244969092)) (node (lf 1400875) (lf 963882476215304259) (lf 1400875) (lf 1400875)) (node (lf 1581241) (lf 7896026214343152943150) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 1130538760896692312) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932933) (lf 3457325) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221927) (lf 105564793733166) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 698140414741495816) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 3539297) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 711654505716105244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1098963530759962638) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413527748780) (lf 828753600967917590) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14966579343) (lf 639011) (lf 14966579343) (lf 14966579343)) (node (lf 1400987) (lf 8265042151815214858270) (lf 1400987) (lf 1400987)) (node (lf 729175) (lf 1130517867491098672) (lf 729175) (lf 729175)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1220741) (lf 3514795) (lf 8781623070961850581072) (lf 1220741)) (node (lf 59926672416781) (lf 112160655638556) (lf 59926672416781) (lf 59926672416781)) (node (lf 125358017413252) (lf 7822320306140008218676) (lf 125358017413252) (lf 125358017413252)) (node (lf 17114587295) (lf 1130538762238869612) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 123157382692916) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124497688531386380) (lf 1130531058946473992) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781959) (lf 7674638245168773726220) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371463) (lf 3195253) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669491) (lf 783712102304301084) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832836821) (lf 101165472858134) (lf 14832836821) (lf 14832836821)) (node (lf 139654017663150) (lf 8707800033984021921814) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1351843) (lf 89620666974236) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 1008900880973791272) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 114361558589520) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 7969930279830390702118) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 9076861061328427384936) (lf 13355786375)) (node (lf 97318390243469) (lf 116558836432926) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789254) (lf 9371900852629469298742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 827459) (lf 6493992579054663139336) (lf 827459) (lf 827459))) (node (node (lf 95667109314694) (lf 3293511) (lf 95667109314694) (lf 95667109314694)) (node (lf 12886352044) (lf 117660629778496) (lf 12886352044) (lf 12886352044)) (node (lf 44535523106831) (lf 792718755963994124) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638233288) (lf 936849887092932622) (lf 15638233288) (lf 15638233288))) (node (node (lf 1543675913) (lf 3441021) (lf 1543675913) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 9371909845535072895004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1130517866685792292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657385142991847472) (lf 8707610890496253411364) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1026915284114751620) (lf 1134996726899245086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341879) (lf 117653516173352) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 1130517868967493702) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 8560226095687728234544) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 155659) (lf 14093884496544365527102) (lf 1071971072872398928) (lf 155659)) (node (lf 26940786663461) (lf 963869287243235380) (lf 26940786663461) (lf 26940786663461)) (node (lf 175926223011888) (lf 9298077842039919706156) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241755165) (lf 1098992668690514000) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3309861) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 100067101294636) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 9298113888429124780108) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 891813890416492552) (lf 7315693605) (lf 7315693605))) (node (node (lf 3557007381) (lf 3539287) (lf 3557007381) (lf 3557007381)) (node (lf 99517816152213) (lf 16912449614) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 792718756098211854) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 7969930269934786052116) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12684861581) (lf 11677491246) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 9297942726354516951070) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 9076689887159191650340) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 17047486656) (lf 8781587036667273412678) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 139646433083459) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 1130534363923857512) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121270128132100) (lf 3506479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 8560262102494514708488) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087519248530) (lf 3342691) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 774704900767809564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 792718756500865044) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7449960495) (lf 9076590800270807924758) (lf 7449960495) (lf 7449960495))) (node (node (lf 15101075615) (lf 14362001443) (lf 15101075615) (lf 15101075615)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 729173) (lf 1130531061630828592) (lf 729173) (lf 729173)) (node (lf 8523800631) (lf 8560081975002093977638) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 8781695128555888640080) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 123155772080156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47834058006599) (lf 9298077846437966217268) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348696) (lf 1130538762373087342) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863536651) (lf 3350935) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362477615) (lf 109963377180726) (lf 4362477615) (lf 4362477615)) (node (lf 15906480331) (lf 1130534357481406472) (lf 15906480331) (lf 15906480331)) (node (lf 1908841) (lf 1062950676525318156) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 3375481) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 1130531059885998102) (lf 16443482325) (lf 16443482325)) (node (lf 7449976913) (lf 9002983967960930648086) (lf 7449976913) (lf 7449976913))) (node (node (lf 1351717) (lf 864780749122306076) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 954858784151683112) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 138003206307928) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 9076861025044543668262) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 7896125303430559924288) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 8560027915313891016712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1204243) (lf 3391821) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 112163608428616) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 891797947766325260) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040960235) (lf 8560262105793049591822) (lf 16040960235) (lf 16040960235))) (node (node (lf 153937533648916) (lf 3359103) (lf 153937533648916) (lf 153937533648916)) (node (lf 105565532897460) (lf 864777994169024542) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038389123694614) (lf 1062939682415673380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 7674638258362913259556) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 100066497314856) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 1144031961552699432) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 8707836077074692112432) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 17114783935) (lf 1062968271664152664) (lf 1204357)) (node (lf 57727649128487) (lf 1144014371850010678) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575601) (lf 1135001672419491884) (lf 12953575601) (lf 12953575601)) (node (lf 16980386013) (lf 1044953867785797659) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3260711) (lf 13624254603) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 11543363628) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147913) (lf 1144030862041055310) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 1062950676256882696) (lf 1908965) (lf 1908965))) (node (node (lf 5704687637) (lf 3539291) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027423944) (lf 1130517865209397262) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590573) (lf 8707908119275567382548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551816850382935736334) (lf 12214362166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 7527091324072197799966) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1098969578946330662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 8781587017975575740452) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 8781623065464292442182) (lf 9463472261)) (node (lf 11745452171) (lf 86871887822876) (lf 11745452171) (lf 11745452171)) (node (lf 15369674953) (lf 9371864819434403758126) (lf 15369674953) (lf 15369674953)) (node (lf 8523604047) (lf 1130538761970434152) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293049477) (lf 3424565) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 139649654702126) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 138001058430984) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080563219) (lf 3195245) (lf 2080563219) (lf 2080563219)) (node (lf 11437260579116744491030) (lf 954848888546983964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544200349672429731860) (lf 936833944576983060) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7449731119) (lf 1044936278686892054) (lf 7449731119) (lf 7449731119))) (node (node (lf 123158188507292) (lf 15033720928) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 9371900839435329765406) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 1130534360165761072) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975031351) (lf 936849888703545382) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 8707908156658962727000) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 94568603549726) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821735768159698950) (lf 900819986267308086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321425) (lf 828743704423596040) (lf 15101321425) (lf 15101321425))) (node (node (lf 9961593097067773902854) (lf 3473729) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477609) (lf 117659958689846) (lf 4362477609) (lf 4362477609)) (node (lf 15906513101) (lf 1130538755527983112) (lf 15906513101) (lf 15906513101)) (node (lf 860201) (lf 9076861010750892507148) (lf 860201) (lf 860201))) (node (node (lf 118209782210711) (lf 3473785) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 9371765730346996776988) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1130494776941264932) (lf 1761367) (lf 1761367)) (node (lf 7449747505) (lf 9076861016248450646038) (lf 7449747505) (lf 7449747505))) (node (node (lf 88255274414891845003001860) (lf 954852741669879836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 963870381587218472) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 138004548485228) (lf 1007699) (lf 1007699)) (node (lf 7986913369) (lf 1044936280431722544) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 12214255656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 1144019866924728384) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 828753600028393480) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 123158724870216) (lf 16308953267) (lf 16308953267)) (node (lf 100949364581849158054887438) (lf 1130531059214909452) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943787) (lf 6493929535256949604372) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (node (lf 12886417588) (lf 954849988058611742) (lf 12886417588) (lf 12886417588)) (node (lf 135804653084887) (lf 1130537657895387172) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880243) (lf 8781442902787499622436) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811084653856798556166) (lf 819749701120606252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 8781695110963702595632) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335431) (lf 17114833121) (lf 1062977067757174888) (lf 1335431)) (node (lf 57727112224777) (lf 963875879145463872) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559225) (lf 9371954890327439704108) (lf 12953559225) (lf 12953559225)) (node (lf 14832803997) (lf 1071975468972752984) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3457321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 138550008840236) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638143177) (lf 129752774959212) (lf 15638143177) (lf 15638143177)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1062934733740933134) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 7305649325995941199894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056383) (lf 7527136360068471586846) (lf 2056383) (lf 2056383)) (node (lf 5973401685) (lf 138001058758704) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 9076770951952484466724) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 9076861042636729712710) (lf 10000375941)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 14295867525) (lf 9371900848231422787630) (lf 14295867525) (lf 14295867525)) (node (lf 17114603743) (lf 1130537662727225452) (lf 17114603743) (lf 17114603743))) (node (node (lf 774704907278172292) (lf 3424567) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 112162266251316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 828744804203675660) (lf 15638257831) (lf 15638257831))) (node (node (lf 5838921751) (lf 3441009) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503480342) (lf 6641602571436743295004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262711230484) (lf 1071941933398343700) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203773452463) (lf 8560181045397803286550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 819749693805658152) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687700) (lf 1130538758212337712) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 1071957877524906022) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4765048839) (lf 3211535) (lf 9076861052532334362712) (lf 4765048839)) (node (lf 95119232770189) (lf 105563719991326) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 918834384776822838) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101272273) (lf 828744803935240200) (lf 15101272273) (lf 15101272273))) (node (node (lf 96217938911371) (lf 3162439) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961004) (lf 109964048269376) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738445) (lf 698140415009931276) (lf 14832738445) (lf 14832738445)) (node (lf 15638249700) (lf 828759097989267470) (lf 15638249700) (lf 15638249700))) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 138001058660388) (lf 65426781003847) (lf 65426781003847)) (node (lf 7047094321) (lf 828753601907441700) (lf 7047094321) (lf 7047094321))) (node (node (lf 125905692565637) (lf 1144000075715338268) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 109956397858856) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 138005085356148) (lf 1827037) (lf 1827037)) (node (lf 206716105818200) (lf 7674737344151785357360) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 9740205152082650513412) (lf 3359007) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 639016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 9371900862525073948744) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891))) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 7674584206371291693076) (lf 8389501035) (lf 8389501035))) (node (node (lf 1302683) (lf 10469531676) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 6715389548831227346974) (lf 499739) (lf 499739)) (node (lf 135804250415255) (lf 101166211096614) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679253) (lf 936849888569327652) (lf 7852679253) (lf 7852679253))) (node (node (lf 127005875364007) (lf 954857689941966892) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 6510321749) (lf 972891876976427088) (lf 6510321749) (lf 6510321749)) (node (lf 16980549869) (lf 972886383511928902) (lf 16980549869) (lf 16980549869)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544902529118) (lf 972891881070067792) (lf 286725)) (node (lf 1035923583015338118) (lf 864790095440904244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926223028284) (lf 864785691690139692) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 1130533262801600592) (lf 8389369941) (lf 8389369941))) (node (node (lf 13422895236) (lf 3178789) (lf 13422895236) (lf 13422895236)) (node (lf 61026184060943) (lf 17046683688) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012103) (lf 963882476215320652) (lf 15638012103) (lf 15638012103)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349))) (node (node (lf 3556941843) (lf 3424599) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 14227767374) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 738675560569667598) (lf 6510223439) (lf 6510223439)) (node (lf 7315497005) (lf 1062950677062189076) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478164998020038606860) (lf 11544059948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007679) (lf 7379481342685233922078) (lf 1007679) (lf 1007679)) (node (lf 122609976533143) (lf 1130517866820010022) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 7674737337554715590692) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 17047716032) (lf 7969930297422576746566) (lf 1089541)) (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 1581233) (lf 9297978763947629002798) (lf 1581233) (lf 1581233)) (node (lf 6510338135) (lf 1062977065811017832) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3359023) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 109962840309806) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 738675560167014408) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 3162467) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1107970730014720014) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 828759098526138390) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 639043) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 9298059819944828796958) (lf 2056363) (lf 2056363)) (node (lf 6510288981) (lf 972874286937866288) (lf 6510288981) (lf 6510288981)) (node (lf 7986896983) (lf 7305703377987562766374) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1351813) (lf 3547567) (lf 9002983999846767853648) (lf 1351813)) (node (lf 33538124849165) (lf 10469621788) (lf 33538124849165) (lf 33538124849165)) (node (lf 125358554284164) (lf 7896107282434980642868) (lf 125358554284164) (lf 125358554284164)) (node (lf 1843297) (lf 1099009161364930670) (lf 1843297) (lf 1843297))) (node (node (lf 918828892453707908) (lf 3391803) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719405) (lf 138550545711156) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 1062934733338279944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 936849886958714892) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3277173) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 7822203199355556839452) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449557) (lf 891797948437413910) (lf 16443449557) (lf 16443449557)) (node (lf 139654017630382) (lf 8781587010278994346006) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1368227) (lf 810737553593761820) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 1144008871808172072) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 114361558327376) (lf 761939) (lf 761939)) (node (lf 1144050111280365782) (lf 8560226090190170095654) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 9076870070726705397868) (lf 10134610055)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 126458200121478) (lf 9372080996614564446262) (lf 126458200121478) (lf 126458200121478)) (node (lf 827427) (lf 828752500516749320) (lf 827427) (lf 827427))) (node (node (lf 95668115988618) (lf 3342663) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 61029271347279) (lf 1130500272888872972) (lf 61029271347279) (lf 61029271347279)) (node (lf 1925227) (lf 1071957875914293262) (lf 1925227) (lf 1925227))) (node (node (lf 5972877333) (lf 3473789) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 972867689868099620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657384043480219696) (lf 9002758795676143108132) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1026919682161262724) (lf 1144003926154002462) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 139646433083432) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 972886381565771846) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 8707800048277673082928) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 1098992670636671056) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1135006073083625524) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 9371864818334892130348) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369885) (lf 1130537660848177232) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885804043) (lf 3162407) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 9298122895628379537484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 936849886690279432) (lf 7852564517) (lf 7852564517))) (node (node (lf 5704491029) (lf 3359067) (lf 5704491029) (lf 5704491029)) (node (lf 134702322573477) (lf 17046683726) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 891797947900542990) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639725) (lf 8781587009179482718228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14832345229) (lf 12080930868) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 7969930278730879074340) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 16913268928) (lf 9076734941847163109446) (lf 1409392645)) (node (lf 11745468587) (lf 1135023665269669972) (lf 11745468587) (lf 11745468587)) (node (lf 14295867593) (lf 918829986730311726) (lf 14295867593) (lf 14295867593)) (node (lf 6376054863) (lf 1099005862830047336) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3244337) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 117659421818926) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 792718755695558664) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8707836055084459556872) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087049461892) (lf 3359083) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 819740897712603164) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 101165472841748) (lf 1744981) (lf 1744981)) (node (lf 7449927759) (lf 891813891356016662) (lf 7449927759) (lf 7449927759))) (node (node (lf 15101075613) (lf 14362632278) (lf 15101075613) (lf 15101075613)) (node (lf 4362575925) (lf 9298077834343338311710) (lf 4362575925) (lf 4362575925)) (node (lf 794713) (lf 1062946279485440048) (lf 794713) (lf 794713)) (node (lf 7986798679) (lf 8781442903887011250214) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 9076843033735778336848) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 138548935098396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 1135006070466002996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457348688) (lf 828739306377019400) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863536647) (lf 3375425) (lf 43433863536647) (lf 43433863536647)) (node (lf 35737416605737) (lf 112162400469046) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980237) (lf 1098963530357309448) (lf 13758980237) (lf 13758980237)) (node (lf 860263) (lf 1071957875780075532) (lf 860263) (lf 860263))) (node (node (lf 118209782145171) (lf 3408249) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 9297969746852769595420) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 1062934734277804054) (lf 14832803989) (lf 14832803989)) (node (lf 7449976881) (lf 9076770944255903072278) (lf 7449976881) (lf 7449976881))) (node (node (lf 29140078370853) (lf 864776894858919964) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 1008905279020367912) (lf 16980091061) (lf 16980091061)) (node (lf 1007711) (lf 127555698122856) (lf 1007711) (lf 1007711)) (node (lf 1144050110474928310) (lf 891813893100847152) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13355901063) (lf 3522841) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 11543085096) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 9298077853035035983936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 8707601867903835865096) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 13422411848) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 936833944040112140) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 8781623034677966864398) (lf 15906726091) (lf 15906726091))) (node (node (lf 153937533648904) (lf 3383707) (lf 153937533648904) (lf 153937533648904)) (node (lf 105565532897460) (lf 900806791724859422) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748167) (lf 1130533259848810532) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 7969786163542802956324) (lf 16443662547) (lf 16443662547))) (node (node (lf 30239724199943) (lf 138549404860456) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 1062958374113345606) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 8781623053369664536624) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 17114718431) (lf 1071975470918910040) (lf 1335429)) (node (lf 57727112241161) (lf 1144014369366499382) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 1144008871808450604) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 1044953871208480856) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 116559775957036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564335817) (lf 1144052852273938510) (lf 14564335817) (lf 14564335817)) (node (lf 15638241445) (lf 1071957875511640072) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 139652204838996) (lf 134702859493557) (lf 134702859493557)) (node (lf 15034097868) (lf 972862741193359374) (lf 15034097868) (lf 15034097868)) (node (lf 130307497500845) (lf 9076861015148939018260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 819741998834958366) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 1130537658029604902) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 9002947946860493013028) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9002983994349209714758) (lf 10000343173)) (node (lf 15772016811) (lf 10469310492) (lf 15772016811) (lf 15772016811)) (node (lf 14295834757) (lf 1135002771931119662) (lf 14295834757) (lf 14295834757)) (node (lf 6375989279) (lf 1071986464089030764) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093893) (lf 3522869) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 100067638165556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 891797947497889800) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 8781695088973470040072) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080563207) (lf 3285391) (lf 2080563207) (lf 2080563207)) (node (lf 11437512784544503578662) (lf 1008892084880736284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 1044920335634071572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 61030076637231) (lf 1062950677196406806) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 123158188507292) (lf 15033172035) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074925) (lf 9371909846634584522782) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 1098975076504469552) (lf 123709622509769) (lf 123709622509769)) (node (lf 113039213249465437307715638) (lf 972878685722574886) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 8781695132953935151192) (lf 4764852231)) (node (lf 97318390292645) (lf 95668115193886) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843423) (lf 7674512142180183867400) (lf 1843423) (lf 1843423))) (node (node (lf 9961593105863866925062) (lf 3506497) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215908654132681343016) (lf 123157516910646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432077) (lf 698136016963354636) (lf 14027432077) (lf 14027432077)) (node (lf 7047028777) (lf 6493992582353198022670) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782145159) (lf 3506553) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 9298059818845317169180) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 792723704772952100) (lf 65426915254343) (lf 65426915254343)) (node (lf 7315726417) (lf 9076870023447705403414) (lf 7315726417) (lf 7315726417))) (node (node (lf 88255274414894044026257412) (lf 954848888547205148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 1144014369366392872) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 130854233006190) (lf 1007691) (lf 1007691)) (node (lf 7986815065) (lf 1062950678941237296) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2751537157) (lf 3473693) (lf 2751537157) (lf 2751537157)) (node (lf 8707709976289488486564) (lf 12885426216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 963880277192065096) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925351) (lf 7674593206973476683784) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 138551887888456) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 1062934733606715404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 828744804740546580) (lf 15772246187) (lf 15772246187))) (node (node (lf 253979) (lf 3506559) (lf 253979) (lf 253979)) (node (lf 516157) (lf 1008893184392364062) (lf 516157) (lf 516157)) (node (lf 122610110881943) (lf 1107975678689460260) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 9002803831672416895012) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811120682653817520134) (lf 864785697394393132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 1107994370387132486) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 8781713125362212110384) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204363) (lf 17114833089) (lf 1071984267011932264) (lf 1204363)) (node (lf 57727649128457) (lf 1135012670153392192) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581245) (lf 7527082325669036064814) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 1130534362850115672) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 131403519221931) (lf 139649520484396) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564270217) (lf 698134917183275016) (lf 14564270217) (lf 14564270217)) (node (lf 2007269) (lf 8560181037701221892104) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 3473761) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 7674584207470803320854) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546511) (lf 13422362691) (lf 10671546511) (lf 10671546511)) (node (lf 1466539) (lf 900806792127774750) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 891809493645049904) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 8707908128071660404772) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 9076897071433748742214) (lf 11074117765)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369609349) (lf 9372080992216517935150) (lf 15369609349) (lf 15369609349)) (node (lf 15101321375) (lf 1108015258624950299) (lf 15101321375) (lf 15101321375))) (node (node (lf 918820095354028164) (lf 3473719) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 12080234548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 972862740790706184) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 828752500785184780) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327059) (lf 3457393) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 7527046286976412385308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771155) (lf 738675561106538518) (lf 134704738771155) (lf 134704738771155)) (node (lf 139654017663206) (lf 9002902903167637831702) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 319523) (lf 17046683683) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 900814488306286632) (lf 8389107757) (lf 8389107757)) (node (lf 119311374647496) (lf 108864000450630) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323415) (lf 1107986674543935526) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9076897081329353392216) (lf 9597689991)) (node (lf 130303739125925) (lf 109961766567966) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200129735) (lf 954863182198456374) (lf 126458200129735) (lf 126458200129735)) (node (lf 1843417) (lf 7674521149379438624776) (lf 1843417) (lf 1843417))) (node (node (lf 96217938911367) (lf 3211591) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879694508) (lf 112163071557696) (lf 11879694508) (lf 11879694508)) (node (lf 15906480269) (lf 738675560435449868) (lf 15906480269) (lf 15906480269)) (node (lf 128108541542600) (lf 7674638246268285353998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 954848888547295260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 891802896575283236) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657385143260479568) (lf 7674593222366639472676) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 125906229436549) (lf 774708756708950046) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 963880277192015912) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 135252279517302) (lf 1810643) (lf 1810643)) (node (lf 206716105719896) (lf 7969885249331675054128) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 9195012228) (lf 3408159) (lf 9195012228) (lf 9195012228)) (node (lf 8707709976289488437388) (lf 14227767336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532535098593321030) (lf 8265105225299742343240) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283))) (node (node (lf 14161436819) (lf 3490133) (lf 14161436819) (lf 14161436819)) (node (lf 11363464594523139899412) (lf 117661435084876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53331750412365) (lf 1098963530625744908) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742797) (lf 828759098391920660) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 7379472335485979164702) (lf 1007677) (lf 1007677)) (node (lf 135804116164807) (lf 138001058676774) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852679221) (lf 972878685588357156) (lf 7852679221) (lf 7852679221))) (node (node (lf 127005338427527) (lf 963864889196724268) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 1130522267685158992) (lf 6510321741) (lf 6510321741)) (node (lf 16980484317) (lf 1044943977549987910) (lf 16980484317) (lf 16980484317)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529086) (lf 1044949475108126800) (lf 548869)) (node (lf 1035927981061849222) (lf 918833290969448500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3195173) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 1135019264605536332) (lf 13490512009) (lf 13490512009)) (node (lf 7047258149) (lf 8781442887394336833544) (lf 7047258149) (lf 7047258149))) (node (node (lf 5704425491) (lf 3473751) (lf 5704425491) (lf 5704425491)) (node (lf 101716973740181) (lf 14362001486) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 747682759824424974) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 1071957876316946452) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312397) (lf 11543273516) (lf 10537312397) (lf 10537312397)) (node (lf 417835) (lf 783713201815928862) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 972868789379727398) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 7969885242734605287460) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 872488965) (lf 139654889996480) (lf 8560226107782356140102) (lf 872488965)) (node (lf 3154468875) (lf 117653516173347) (lf 3154468875) (lf 3154468875)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 1130533264412213352) (lf 6510338127) (lf 6510338127))) (node (node (lf 9887652997285959254020) (lf 3408175) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458762415) (lf 112161863598126) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906121) (lf 1130493675550572552) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 8781587002582412951560) (lf 7047274567) (lf 7047274567))) (node (node (lf 810733704834072708) (lf 3195235) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 6715326497336932417564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 698140415546802196) (lf 14430134419) (lf 14430134419)) (node (lf 8523735147) (lf 7674638250666331865110) (lf 8523735147) (lf 8523735147))) (node (node (lf 12953313437) (lf 14228414548) (lf 12953313437) (lf 12953313437)) (node (lf 2056347) (lf 9371846796239801221150) (lf 2056347) (lf 2056347)) (node (lf 6510288981) (lf 1130522265537675312) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 7674638259462424887334) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3383707) (lf 9076770976141740277840) (lf 1105927)) (node (lf 59927477723173) (lf 116558702215196) (lf 59927477723173) (lf 59927477723173)) (node (lf 125358554316932) (lf 9298059832039456702516) (lf 125358554316932) (lf 125358554316932)) (node (lf 12986944728738600517712) (lf 1130537662861443182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3473723) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 139650057355316) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124504285802504204) (lf 1130533257969762312) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15503777959) (lf 972878683977744396) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 9297942725255005323292) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368533) (lf 936833944711200790) (lf 14564368533) (lf 14564368533)) (node (lf 1144045712696983726) (lf 9076734915458884042774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1400995) (lf 810733699330375708) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 900815587817930792) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 138002669437008) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 8560262118987189125158) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 9076897092324469669996) (lf 11208351879)) (node (lf 103915728511117) (lf 123155906297886) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 918839882334961728) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 7674584199774221926408) (lf 843843) (lf 843843))) (node (node (lf 95668115988614) (lf 3457353) (lf 95668115988614) (lf 95668115988614)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 101165472776204) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 7969885230639977381902) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972877321) (lf 3506557) (lf 5972877321) (lf 5972877321)) (node (lf 9076653868811560468630) (lf 774706000279437342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 1044925283906158628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1990771) (lf 828759099465662500) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113556504708) (lf 94568939094056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1008922871206674472) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 1130522267014070342) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 8781587024572645507120) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 17114783983) (lf 1107999869891428432) (lf 1106053)) (node (lf 57727112241189) (lf 1144013269854871604) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 963864884029276204) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1107999867945271376) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3211559) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 109962706092076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 9372081008709192351820) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 972878683709308936) (lf 15906709733) (lf 15906709733))) (node (node (lf 3556941829) (lf 3391835) (lf 3556941829) (lf 3556941829)) (node (lf 134702322573461) (lf 117661971955796) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130512367651176462) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 8781623037976501747732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 7527082316872943042590) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 1071947981182058534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 8560226089090658467876) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 11611234443) (lf 1135024764781297750) (lf 11611234443) (lf 11611234443)) (node (lf 15369609417) (lf 7822338317239982850094) (lf 15369609417) (lf 15369609417)) (node (lf 8523604055) (lf 1130537662458789992) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3375413) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 123156980039726) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 1130500272620437512) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 8781623031379431981064) (lf 7986798663) (lf 7986798663))) (node (node (lf 954862087519248516) (lf 3391851) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65424633258023) (lf 900805692213231644) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610133) (lf 138001058529300) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523735119) (lf 936849887629803542) (lf 8523735119) (lf 8523735119))) (node (node (lf 12886196380) (lf 14362001475) (lf 12886196380) (lf 12886196380)) (node (lf 4362575917) (lf 963857187447881758) (lf 4362575917) (lf 4362575917)) (node (lf 729161) (lf 1130533260654116912) (lf 729161) (lf 729161)) (node (lf 7986667575) (lf 9002803832771928522790) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 8781713142954398154832) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 139648446742556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217785703672605851654) (lf 9298113875234985246772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457315920) (lf 828740405888663560) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 43433863667727) (lf 3408193) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288703017) (lf 12214452278) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 1130537656016338952) (lf 130305886871693) (lf 130305886871693)) (node (lf 860261) (lf 7969930265536739541004) (lf 860261) (lf 860261))) (node (node (lf 100615985488007) (lf 3424633) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 7379517370382741323804) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416725) (lf 1071941933532561430) (lf 16443416725) (lf 16443416725)) (node (lf 7449944145) (lf 8707908120375079010326) (lf 7449944145) (lf 7449944145))) (node (node (lf 88253503491431971867082756) (lf 89620667285532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12684992669) (lf 100060793061416) (lf 12684992669) (lf 12684992669)) (node (lf 778267) (lf 138004280049768) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 936849889374634032) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 11677319208) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745223) (lf 9371864829330008408128) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349))) (node (node (lf 3422724115) (lf 3490125) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 116561655005256) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 972862741059141644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 153937533632520) (lf 3408255) (lf 153937533632520) (lf 153937533632520)) (node (lf 12416630964) (lf 918821190502776862) (lf 12416630964) (lf 12416630964)) (node (lf 119311441748119) (lf 1071946881670430756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 8560081973902582349860) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 139648916504616) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 7084333445201925619756) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 9076770958549554233392) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 17114718399) (lf 1098997068683182168) (lf 1138823)) (node (lf 26940786647049) (lf 918839882200670272) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 8265096202707324796972) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 1130531064315183192) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3326247) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638077641) (lf 8265105231896812109908) (lf 15638077641) (lf 15638077641)) (node (lf 16443613413) (lf 1107986672530669576) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097864) (lf 1044920335231418382) (lf 15034097864) (lf 15034097864)) (node (lf 139104127393965) (lf 6493992586751244533782) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960982613777399830) (lf 12885450816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 7822239229252087496734) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 1107976778201088038) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 9076734923155465437220) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 8781695123058330501190) (lf 11074084997)) (node (lf 15771984011) (lf 94568469331996) (lf 15771984011) (lf 15771984011)) (node (lf 15369576581) (lf 1144009971320078382) (lf 15369576581) (lf 15369576581)) (node (lf 8523603999) (lf 1130534364192292972) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 1130512367248523272) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 9076842994153359736840) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691241495) (lf 3375473) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 1134992876326158364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308436063486623764) (lf 1130531059751780372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438094895) (lf 1107986673470193686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15033958558) (lf 16912449571) (lf 15033958558) (lf 15033958558)) (node (lf 4094074909) (lf 783720896249823272) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 1130537658700693552) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421719) (lf 1044936279760633894) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617434119) (lf 3293453) (lf 9003056061838852423768) (lf 2617434119)) (node (lf 97318390292621) (lf 98966650126366) (lf 97318390292621) (lf 97318390292621)) (node (lf 118210990497927) (lf 8265042165009354391606) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843421) (lf 8559955857719852957704) (lf 1843421) (lf 1843421))) (node (node (lf 9961593105864873598982) (lf 3522881) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 698139315498287116) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 7674584203072756809742) (lf 7047028777) (lf 7047028777))) (node (node (lf 819742003734659206) (lf 3539321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 9371846795140289593372) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 1130500274499485732) (lf 48934106488855) (lf 48934106488855)) (node (lf 7315726385) (lf 9076897045045469675542) (lf 7315726385) (lf 7315726385))) (node (node (lf 99517413499013) (lf 963856087936163868) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 918839882200645672) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 138004682702958) (lf 614427) (lf 614427)) (node (lf 7852597337) (lf 1071957878195994672) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 40134925950981) (lf 3490077) (lf 40134925950981) (lf 40134925950981)) (node (lf 8707655931444491223180) (lf 13422362664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 1135017065582280776) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 139651399532616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 1130533258238197772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 7674521155976508391444) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 499763) (lf 1134993975837786142) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 792724804284579878) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 9076590807967389319204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952352403462) (lf 918828892922937388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 972891874627551259) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 9076861030542101807152) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335435) (lf 17114603713) (lf 1071986466035187820) (lf 1335435)) (node (lf 10920940892388331929636) (lf 1144019866924638272) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12953526449) (lf 7527091332868290822190) (lf 12953526449) (lf 12953526449)) (node (lf 14832738461) (lf 1130537661385048152) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932939) (lf 3375405) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155303) (lf 98967723868206) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012041) (lf 698136016694919176) (lf 15638012041) (lf 15638012041)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626117) (lf 3490145) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930401964) (lf 7969732112650693017622) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12819095703) (lf 13691543628) (lf 12819095703) (lf 12819095703)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 6510288983) (lf 1130512369932877872) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 8781695104366632828964) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1155205) (lf 3449251) (lf 8560262142076933308496) (lf 1155205)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 125358554317000) (lf 7822239241346715402292) (lf 125358554317000) (lf 125358554317000)) (node (lf 17114587351) (lf 1108015261108060268) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828891447050372) (lf 3506487) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 116560312827956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285802504266) (lf 1130522262853320712) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836371475) (lf 3482023) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 747682760361295894) (lf 16443416787) (lf 16443416787)) (node (lf 1144045712696983726) (lf 7969930271034297679894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 918828887084204072) (lf 8389107741) (lf 8389107741)) (node (lf 123159866687688) (lf 138001998348358) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 7969885243834116915238) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134560903) (lf 3293455) (lf 8781713156148537688168) (lf 10134560903)) (node (lf 130303739125901) (lf 112160789856286) (lf 130303739125901) (lf 130303739125901)) (node (lf 117661167575174) (lf 1144014369366589494) (lf 117661167575174) (lf 117661167575174)) (node (lf 1843409) (lf 7969669054559328321544) (lf 1843409) (lf 1843409))) (node (node (lf 783713206178758790) (lf 3227975) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961004) (lf 12885540928) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132620) (lf 1130493675819008012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 8560081961807954444302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 1144000075715428380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1130512369127571492) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657385143260479536) (lf 7969741127546529169444) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 810742502000967812) (lf 810737553727979550) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 1135017065582231592) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 138005219573878) (lf 1810635) (lf 1810635)) (node (lf 206715971502168) (lf 8560181059691454447664) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 109960357789828) (lf 3440927) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 14362001448) (lf 1433647) (lf 1433647)) (node (lf 12101460473106039095304) (lf 9371954905720602493000) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990819) (lf 828759097586614280) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764785700) (lf 123158993305676) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5436465229) (lf 1107970729880502284) (lf 5436465229) (lf 5436465229)) (node (lf 7315693645) (lf 7969786154746709934100) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 10603749406) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7822194193255813709854) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 891803996086911014) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 1044936279626416164) (lf 8389566549) (lf 8389566549))) (node (node (lf 127005875298439) (lf 1135001675037114412) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 819749695416352812) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (node (lf 16980484285) (lf 1062958376059502662) (lf 16980484285) (lf 16980484285)))))))
set_option maxRecDepth 524288 in
private def p40030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a391c7a10ce21e7238fc7230cde1c7a8fbc965114724fc45151f5844a0a528f9c5410bed47c604780baa3df0ca41b651ed87e60d728f5c67f004547a60798158a3c7478c80351e7a00e402c3a49008a3cb410c81f87492081437634c90dc83a306ec017824903a1478e80287d7201947863b591d2a3bf03cc09651dd811e037a05fc08f017d476e3f487e7104d1f363b5879e8f931f2433b87cc9fcb3f947f387491fc547663628208898f0fb426348c98712236446451d7866e47564b888bb92a222ea8e9c6bd101e1f1a8e8c7c70f8a0d6c2c551cf811e02f28e6c17f02f202f28e5c5210eed250e4ad8942a393023c0705157a2ae3f4a8e3c1c7045e008a8d4c04f2351471613f8740a3871acc227c427089d4706213805b08a1251649a8944a37f0bac1d451bd8fa640428ddc391074609ca8dcc043025146de0e286c10d0146d63a28848a36711b48d251b18d82018410251af85022aa28d6c81501cd46ae8d58ac50efe2afa8d5c7810f0a2c4a443c07b110e256c42548ad928e22b28d2d191234a01ea47ad18711e946a6213844f234f01ec46d91a592b221228a4c0192291468e23c846b196d468611682b4a33f138c576519d8a0a29ea8cdc5312333258c47dc95111f524e63f08938a32f12748cac0390889464e34087eb0ee217da8c8c427037a223446d81f50f5e11428c7c49b0db1463635a86da92bf0f64201483d92be20f448c864aa317258c4a7c7db107f20fc4a751898bfe1fc28c3c95911b546160dd81d08fe71f843f9518380be01fa8c0c7e107721fca8bfc6b50db145ee3f5917aa2fb1d0411683a8a2f71db42fb5179845a025406f40c581e604a2060c0c1002203128b5d16b0c9545de0ba83e1026e065a8bac17507ca033c0cc513d87b244f28b9c7910f161a028b8c7e30f5220128b7c3bd0e0e1fda8b6c64d22d7101c8b4c91f12422352263c22d05ae0aea261c4c30b8e131a8b3c6090e0224e28b2c56521da21fa095c12b002604ba042c1c3006e1a7c18c81e4810702140078082a2c7010c2204835801a20d441951618de212e28acc06d22b1457e326880b22bb41e448b515b92a221a28a3c65b0af2451a8acc5870d8611928abcfd10faa3f628aac3fb1031454e349843ea2a31a1c0e8454b838a0d2c103453f8a7e152c2fb514f838a1aec102514d812a0aac06f514b8d221b6a8a4c01d01c1451e24485bea28b0bcc1d451438c2e137a8a0c2eb06bd44fe021812ca27b0ecc203513ba00a401c3ea900ea27319740db513781e6057289ac4250cbe06da40cc7e9103144ce0e18045004544c628f85f69a431214890486192b6218268fcd211a3e17da897c6a1008a110a896c19d02ae44ae00e80dea253256c4435127833a0392892c76b0f95448e24591218d72118288fc5790912118a88ec0f5075144460ce9110813705fc04d511b853e0a641d450ef812e038243dd0ef10f5446635f91178d8e0ada87fd0ff10f5445639282ba9103210444051138d361c723f8c7e10fe14446070908b803a055a479d08b11e5443e375873ca21b108c792510b8fd2082436086c5103144263638460a20f1b141035105838a0822881c0f902ad4406079815691e323c487fc96d122d43f6090811b004543ee878864ca1f31b1c23250f7838a1b1c1044855928e215245ac96d11e1211642288b4a1eb1b1c103490192da2402879c8711231210642088f29143258445050f1a1062462877c96d12b924264908908a1db20fc48250eb9212248445f50e98786430a873c8b312a221ca872c17b02fe0382871c2cb154943863c083b90fe9437e36981cd1edd4376375871a926f24dc3b050db916625444b150d98d7a1cf2371c22d056d1b86370866d0dc5435e33b867b0e794356336866f0e79434e4218966a1a3027437c90c292d71af43e3493792d625b449b50cf87d22e4249ec8411279428e1dd90a2a19b41e44ae50cb8fc618cc3978804a16f0edc85b50c986ce431e1ce82bea18b071c0e483a8a1831f8c31983dd0e5e430420250c3845a09e2839c7e320e5430643b880aa0e71cbc83950bf896a17da85ec7e707a21c5c40050bb8da61d8a847c7e1211d42e600880e0908f211c45b8336a16f1f8430687810fe942461eb9090a16b425c20250b3919e21c64b08870a163425c20150af879209ca458c9611161266e4cd8022a15b166428e8534a15714742b250a9816e075c13d50a7860a427a852c1010ef21542851c60d0e061fda850c2eb213d2d561d983b116a9427e11683c9075142760b9860d0305426e1688a8ea1331f843c084030fe6425e84188cea12b2bb40678a5ca127211c4808564a1230b9c19b508f8c1a1fd2846c69d08892496442874592b222323a1c8770811039e3a186750e890396072801701cd235e42288d6906320c4492866aa11724fc4b948a9927e22a2844c3fb07da2092452c96d1149421e0798022a10b147c2a849398ec21fdc49c908392c2257a83ec7e320f94206466907f92da21ea83ec63502ea1cbc1f4880b033241ee4ba88839242220a83cc96d12d541de04e8278a0eb0f2413a507387ba18cc4059071880e21de4b5896d1199210e421887688171414313864c8813102c1ba8408a0df05cc30083b1030541b60ba862b07b6065a328c2cb0e661d8a327c6510b86193a835c3d7081141a637b83a30bed) (ReplayFast.packedGroup 6 0x2240c38ebea55f1a3c93352ad8d5613b422752ab8cf61d02954c7fb0e314a9e0e290f481d703ac7338f8f254b127c04152a182ca4a82951c8df128e2174068520f8d66016c0de842701120a04907883b107220cc465891512b6239444a885b08a207dc0a280d0a5433bec94fc03500f94a7606a920711bd4a6e36d92998cde1d0294bc6910ecd4a562f685e70b114a4e019807ca52300cc03f415f893e057a8d2c03f23494a3e1898372a51b0d3c1b8528b883e49c40c381af06e60dc41fa928986260c1c1d45287830e02f2942c187035d481635c848f24094a0e0ce80e0a4ef0a848a7526b8cf2008a92dc427066248549299139a272238a922c19d2391490e347803f090a469626e84428dcf136c332c4cd0bed15f62be85f68b7b061c01d80bc81d73e3c0758683250a46942de86e71eba08447b58f7b0cca3e12913c29b04b2025411c46659f2e0134332866124f63e3491c88e3122a225493b832d244d469634187668dcf1a0c92f4663809e48e22dec5bd24d6198a344c7fb10490d5e1a983570751198e3308f85009e198c93485bd9a4219847c2804f0b7a198e35d86b71eba3e5c9219249234916f60278f910d123e5433186610b7a3e343ce884f1196239491c8f970ed61b9a3cec07b02ce05a401292171ef63c7477d818706361e72373c6630cc2213c42688cb122a239444a8451248a154c2ab925b1eb916f602792490936151403d884f1196239422885530b7903ae7c780eb0dce1a3c94192858d721b6a941c6e724763e5c7c2804f0d5e49a435d8f5d04223dec7b5927b1f1a48e4940c8e3122a2254913927f837a0cb493bc1f704fe252620f82e0924f256c493866a8f6b1abc21392150abe238c3da89151291499632e882aa4771a3c3b346e78dce1ae491d8f8d24ca3e5c36d869124ed49967c692651eba08447bd8f6b02ce3c741a79226a4fb1ae4936c48502bd48ee91d86e79f0a013c2138f911ef649b47ae81bd0d6608447b592730d6a1adc7c98f970dce49ec7c6923902d2237477d895b083e249c1b9866b06361da47ca527b89361b8293cc54f06361e7a93bc7d31f2949d604780e2a4e71a4c36d52718076061c0488257017549b635d854b1e3a49b4937c1671f1949b60b18efb247f151c349923e8e6b10940db40eb9f1e03ac39a926b8d7249a634786daa4cf1bac38e52658d7207147bd9263869a081a8c8c6eb0e811cd67c780eb1f0a1a3c9308f5d0e6a492492187678d6e1b6a39ac6b3037a013c93181f304fe109c03d91a91096213c424895b1196256449388e523223e5c35b92450cf61d9c33587350e823e4a931c04f084e225c44688cb12b22394424845100f6168c9248f8ca4c31a3c92fc6bb0db549763b587fb0f31496e3e5835b1e3903ae7c78d2101d5496640780e6a4af08d41d45255837a1ac419881f4a4771ae4247846081d73e447c78f8501d648ea91fc043247d494e0de86b303e9494635d854aa49b203c7c940eb809e492403d884f1196239421380eb1eba49347cb92151e3a1aec2a58f7aa49b03ac7ae924d069a3dea927c96112321922926c6bb247b071410340eb809e492403d80eb247949260128029249148f67cb86b3037a109c425884f109a256c4658915124e239444a845103ea07cc3d8827f0cd61b943738f930d6a1d02075c6b3037a013c0758f1d249a213491e8915065a22540fa524d80f6058c01292499df6151c349923f8936111291ec6b7247d03ae35981bd009e109c2bd8f7b069e056c0ae80eb01e63bec014807b2352212c426895b122a20cc44a800d03e6032c0ce8ed6a4773e347bd923b1eba1aec91e523b9f1a3e14921923b1ef60d3c924924ba44e3daa924cf7b069e1acc0de804f084e05a42d18efb08a24404471819d122a3b5c44a9247850207ca922c427037a1acc0fa8451065a154c3e5523f8d6606f4213884b109e21344ad88cb122a249c472889508a207cc2a9827f247e1f2a921cf850d6606f47c6804f1f2e48e447188db122a256444a884903ea01ec196833102d2009490b8f1d1df6061c0799101018a05740d085410b114906471913903e548fe33d87670e8219ac3738f92a47b152c91dc1671e3948e621386af0aaa11428f7c3f523dd48de007869d0a8a111291ac1631df548ce0c39231801e0064917c547025148b632e85ba84cf099c12b83a8a45719742df5229801e00642a4831b0259489e20f8370a273245444a457587ea44e22b7c1bd03ea48740f9832d1f2e09fc003c6bd101e474c002c67b0e7d000e2ba856f0bed00060358f5d00da3e1435980651dae000c0008005000e0a0490581f30322225c46588e508a2154c2aa815b069e3e5a2f2c28303e5164638d867b0f31163e2c785e50b2144260379108a44b147c2c652238ed61a7434052218d3a15148cb521f8076061c8e7521d866247fa90dc41f035d48663eb8f7b06363e5290bc02b004e3afa90ac6af0abe1142909c91510990d96361806308c50d8e1b1839506c9484634886dea41f0144044800ca3ff06f48ff520d84fe039a905c1bd050207cc06892099122481e4a3885ca40b15e423152038026003c0ab5201801e05628ffc6a900ae07d28fec4a701050cae0348460864f0cac1c68326a1eb01bc87a51fb8aee11728fcc49702bf1a4c36c415b82be00640ad47a1838600f40ef479d81e6)) (q (ReplayFast.packedGroup 6 0x9fc0ad819101ad01d67338f1d24de00047338257042a3d7403a8f1d246a3bec7bd818b1ed648a47ca841f25820c1e1a68370825f07141a686c5040501d678e8e6724de000473382571ef608547ae92351df607140c58f6b1ac635842a3841f008604bc03a820106d60c1c88d40758002399c12b82151eba35846b1818b1ed63dec91a8efb1f0a109c23992271f2e485446e895b00ea151c2af8833008604bc92e86c11f26237c4a3885d067e0d140fd83a924e23afc9318ed709da0224513800d0266034a931c09501c549760e28207040a0cfc88d412f86260624097523582c6399a913c1c524c5095e733800104ae11ec7c684731f0a119c913854700861114336869d1f2a11742bb92c0a44f399c000825708f63e342398f8508ce489c916c5792455489e9588e66a3f71b0c8fd51f380de118247cc96111f1095e7bd82571f1a399c00087d71f2a05a477d80010faa4aa47cb4f91a166100246dc427259d15be0c384250371001600287c48a9b15348f942578002399c2b782570aee3e5c2bc8f1d0fa23e540b18efb0cba152424185c08adf4b3412b41f5837a07d212bce671f0a013c7bd80010d4e109c916855308a2236c4ac884911c6245444a818b1ed6358c6b0856f0af63e5c3e88f9508424b547ae81bd03ea07cc196827f06da0c54184865d036e067c1d4925d04ae0b7a2b7ce671ef600040c58f6b1e3a15bc7cb87d11f2a10841b9831b246915be78e8e671f0a013c7bd80010d4e109c916855308a2238c48a889503163dac6b18d610ae64b5c7ae81bd03ea0cb40b18efb083e0db418383130cba15bc4158f93102649043a490c507523b5c7c886ef244d4b5e78e8f8503163dac6b081c5069a1b14103820300ce0a7c1518ed7034a3e4c2768bcf026e2dc296ac34b06e149060de92ad051a4902969c6bd23214b4640787c4a4bb485c03d51d980d607141ad91d897bb0a841518ed7255a3e4a3cec69724b9062e733818b17ba154c3ce8f850002059c78e858725a144de02180228f3b000423d821d084e1a9c027845111b6256442487d70f3a3e525eec0011cce062c5ee8f7b02ce3c7403681691df644dc1a792d18faa3e5a87ac1c521e92f760008e670316165436584a90002087423d85a317b94b3e2ab84508bcb06f42f2418b83163e347338f7b259e15dc2bc8f971e3a058c9648efaa59f3e340c592cd890648aa961c04d258607147ae49058ac21764482895112214b2e7cb92c980021f447ca92c786364b162118372a58701340258f5d1e3a43d61a590f4a57f1aa4923524f80d211920c5c18b1f19213692788f88317399c7c2804f000211cc3538427043a062c7ae8f7b245a154c22888e3122a22544269252a45b3dec00092bf1e3a4a347cb87d11f2a1514916528d88464a32960c7d11f2d4aa63b592798d3a49e20c5c001038a3dec0c58f1d00d60d2c10386c10ea23e4a0c5c0011f0a1a9c2138e6708e6013c0c5855308a2236c4ac88491ef6071410e81631df64aa42d9804300f6485c9198187025e0c6c7ca87d11f2e498e362926283173dec7c28e67257e062c78e52bf9cce058c77d85472459216600087570ea23e447c984198dd6203c39e42098dda17da0c5c04f000211cc1a5806b038a358c6b0815d02b6007400980f301f2064477d92bf109e21240cf819d1196256476b88e510b24ab47c986c1041209fc15680d10752022420c8ebf06da062c84f80baa57f013c0008473043a00a403d50f980de43e2954c00124564aa490b854722c613743ab8f90a55300047c286a7084e11cc2a9845111b62564424821d00f5160e34b86eb255115f62c1857ca40b01b490252bd80da161c23152bb8c2e154295cc46708c1457e314915ea56f0ffc0d752b588ce1b7a499c95b12653e3e4ac885880033e3c00092b388ce1b82958cefb02c63c72940c19d02b149260089282918700e403f415f8cba1702075c96d11860e22000cf8f01d600040318e6700da3c74937848f0dc1000607580471f1e3e142138f7b0002017c0308f1d1eba1acc0af91fd1f1a155c940845082bf01847ae805d1dae3dac140804700be3c7435981bd084e47f47c6855708a2238c48a889503ee0cc47cb86b702bd2136196836f88460dc2000cf8f1cce03ac7bd836f1eba3e14359884d00023dac0328ed7037a011c6b18d61083e0dcc1b882eb065a0d1c924831307524ac40fb8897119623949568f93053a0b82958cf8f04fe0a347c986b50de61d02924c6b3037a49240fb8897119623949568f9324cb1ad4939524984fe0a347c986b50db60b6c348888d87920ca2000c0651dae011c1089247111a2564424807b249200047c65247837a0844923484d9cce3c740b38f8d1ef6058c77d924906de01c47c28f5d0d6606f42138047109a08447b5841f06e60dc4183832d24ca11444718915112a07dc13f82e0a4cb3dec20f837106e63e146b18d610abe3e5c1a49264909b01ec3598427109e2134465891511ca2254228813b24a5499617080dd053606bc1e583a88f6b1dac3e2436f9cce01ac78e836f24dd1da6276929d25590dbe0338ed700d63c747bd86bb1f0a011c00d800f0032058c77d922906de3e54196834d1f2e1da43da88030a8e04b41b4926486df358c6b0836f06e2080c183831307da09fc1d482ad1f2613b495688df128e21742a380d50252) (q (ReplayFast.packedGroup 6 0x357e6ae8d5f0bed43261f990c8a38706a452051bd820620d28d9c8cd080945d683f8196a2e3014c14086a903e5118e35f84629f3f1d6c3a98f9ea2df44e47b551678d1e1b6288fd11f1e39454634c8442a29b3e543598281223d44b686b885ca21f1ad4887512581aa48240f9511f91ca225c0f951118546442e3608204a1ef0cb40ad50e18d8e118a85ec6b12365428e36291d0a11f014c90550698fc2459a2b9c03b0ae5001635e80049f2f1aac920496d80ca44b24b0c0652221256e0e2910a92b31fb4834495180ba01f249fc049257d24c60269246925f016c92d492d884e4852495c7d1237924a60dd915092431f848b7491f8c5e45c248ac693231d060e0b98182832705d40c9419982ea06623fcc7e10ff107560dd81d4839f06ec0e741d38376074a0c2c1730309066e0ba819a832f05d40cb419582ea06520fbc1bd03ed07c60de81f088a3109c22841f3837a07ca403c7e3100d20363f1880c90131f8c40448058fc62012489c7e1214523663f090e08feb1f843fa444d884e1132229c42708a51fde3f087f690171f8c40548c191b2230243cc8d910f121b646c886c91fb248448f48ef924223f2465c92111dd21ae490886a9077232c41d484f9196213a41cc9151071238e48a88e290bf245442f4857922a215a488c93f122123b649f88ec91cf24fc473489b927e226a459c951116522664a88898921f2584487489d92c2227241bc961106d23ae4b088ea8dd325b437448c592da231245bc96d116d214e4ad8852905f256441746e9925a1ba2488c9310dd1243e49786e88cd724ac335490d925219aa2ecc9130bb1231e48885d8918b24342ec489d921e17621c4c8c7071120de462838884572274115400d906e0032417c82f001920e641c800c907720ec00645918ff61a5c2c84f958d66016c271844e9f1b1afc22e4f8580aa4ab27bdc05f25253dae02d92528cc711c43314f5d8fd6472a0e8c68b03a13c7602d91c29df718d48ba454b80d6152a76bc06d223d3afe033914c81ff05f407f47778fd61dda11cc1c7047108160e2820484070714101418f82f2063a0f3c1c303cd07960e181e483c3070c0f041e38386078a100c1c504011bde3f686f685ef072417b41df8386077a0d2c17b034920063f388009ac70efc847425780d6095a6b0c6c3257924d6035925091c3019c93b486980de43da2bdc61d2179051e26a844280eb0e741cb835e800300047c2814700ea15ec02f80551dae492403e427d8a3e1622000c0750af600047c68491245900062bd80010faa1f5c7bd8f971f2a161c361834f224909de13b838f04f915ee03a857b00c221a47c6893511c2051a49ac07510d23e342bd80611e3a01647c288e18d8e1244230486980ea15ec03092a11e39218e24384608af73c747ae857b1f1a059477d8057028e01d401a885980c601f2419c6c308c115ee03a8057028e124404180748aeb018c2304573830e049c00e80ba82bf1afc2304147828e00047bd815f1f1a1f543eb8f971f2a0d3c3b58ebe82bf3dec0a3815f1ed610841b9837106820d1c6b18d612581057e000807502be3e5c3e8924a86931bac38c415f9ef6051c000857b069e1f243a8924c828f000403a8d611e3a057c77d81651ef63e340a38467007248847ca87d11f2e197421185bf0ae601fc0db805d034a0e541c591ee828f3c740af8efb02ca3e347bd88591ed6107c1b8837305d6051c1a4857506cd0d266b08d631ef621647b5841f06e60dc417583492581051e78e815f1df63dec03a88591ed6107c1b8832d02ca3e340768f8510663e4c4708f97126a157c43181470cba05ba42ccf1d02be3bec0b28f8d1ef603b47c2807510b23d744198f9311c23e5c49a855f10c619742118371065a051c0b7c191036d057e0af8f6b10d205bc7c64869800248649148f7a82df057c7b580751ef616540808073083e05bc434895111a2246c32784090cba2b92961c06100f9057e7c280012586119c237815f1f194b0e78e92c31eba21667c280010426496c42c8f96a5873dec03a8f9325950d661ac819f02ad469634c91a4a5830b8484f82e2a563017c03e51b185c20b8c850c3f32141081e03081c523621b0415682b1040d49be01c807c906701d47c98f9700c200047c286a7084e114490a85531e3a0d2c419524ba4423e520afc54702bd3e4e030922690b300043a88f930d7a216244bc8cb112d48d640787c8a45310841b95107896a137a103c20721730cfc1d44ebf8002474c7c987512495399e02e807e97bb01f44a3c01101c5217635e92d0906701d41adc15d002601f212bc1c506b6441a0c5d0b900f9035e41a88dc80eb399c7bd8075009e4b0c7c240759cce000412b8f7b03163dac6b08d63042a3d7403a806f0d8e497420b90f51e3a058c9478efa80eb399c00082571ef601d477d82151eba062c7b5841f060e3e5c9648f7a80eb399c0008f850d4e109c23980750aa6114446f894710ba095c10a8f5d038a3dec0c58f6b1ac6358491a8f1d069601ac2a582010d8209fc14f82a11f263b5c27680d701aa06440438089083e480c8818ebf06d6446c13383cb017501d60008e671f0a11cc12b82151eba07147bd818b1ed601d41a5806b040e080436082a117ba3e4c76b88df09da251c42e818b1ed600047338257042a3d7403581c51ef60d2c10082a11dae) (ReplayFast.packedGroup 6 0x15ca9aac0311d72009401580291f423c549a9c695269f0c5c0f25345a64e3e129a0c6ad12614a3e35c928ea5171ab4013934089171b84945848b20a14a2e23380311d724a2c76984a3269e4192245c46709164d1481d53518d2a1b6a9a2d0650d5600c475c928b1da6009c9a284a300f646a442484ed0e8a3bc44708fcb0e6607ca9a7c48520764d36355934c8dbb125c36e534d804e4d2e27091a8a69312cc37b534785d60d829a2c0311d7201340248fcb11c23bc2993c03f264d4a2e9459020a65306747a9528b883e4a2c9948fcaa51700c475c92b305c6098c7d0802b094641947218e3f26863bc4047928b1ea60674032837106e6037c1a38341213d4d0e356804d26830a3499cc07b24bb46d40f944a389464ce483180311d7249747fb8211042e3f2c8108fa1126a0104999c26d1ea5497699c9063001e00c475c925d1f960834999533f82d2416a99ec4a10dc14a3e245832a8dbf1ae424786dea4ff00c475c816302d23d4c902905aa4bb1aec0188eb91c8638fc93f8f5302c6408478a925d083e4a3a99cc0311d72086c999c0451f41446e0b18f52894741940188eb91c8638fc2518ed322364ce47d092b320c6085410e84731f9640847fb933320754cee35d86dea67300c475c8467043608348318fcb0d764cdc81d806f22414cde0188eb908da47e4828511b80623ae488d9063081a3e841068fcb204224d47a9816302ce3c5499ad23f20b510360188eb91c8638fc34a81e503c60f249988f53266a3f2c10890211fee0954206533580d64c52206d3311ea6390c71f8305075210341a38370a66300c475c816320420c5c78a511b80623ae40138e431c7e085410e821b1f9640847fb8fa122360064037806b00ce40ec7a98ef102c602247c28f1511ba0c5c42981df024e08ec0c080a6a2374cc492e866d03ca078c182825522360ea41a28200a66701bc363925d2663098418881dea65f1214221532d8d8e0812995c1e503c60c4412a83a8894700c475c84a31f42086c106821720c63f2c7fb9021265324d47a9928b80623ae47218e3f02c64a2c78a532780623ae4233846d26311e8609b8ace894700c475c902109463f2c10a82111fee418c1319304894700c475c8e431c7e014c2518ff680a7014c13181e30f4219b4337830524ba446c00b820304720d141d444a3843a418c34a893503ca3d4c18b826d82c63c52029c31104d900c6029803123fa418a018c05300623fdc3ad84a320a14c96417885101554c8e017823f23094c8632c8516a63f1a7c0f2531d8cda078a98dc3c921854c1634a81e2a4ff24d4810405380724ac4029426d84da077a029d3052076018c029927ea62f13548285305a60a416c224858f262e020a98cd0510d26051a98bd3170932414298bcf530aae4b54778530580a64c04769520f8aae11a422840539ea6416c9078ef100a64c12987c03700fd4c1602e930ea54700dc13b405380a6121c81d4053a0b63d4c22485570b1e29fc24f906300623fdc10c902100a63e82907cf5320b602240418467241e0644982929f00a200c47fb806300c240ec7e585570d660a049518450a60b4c147a953158d761a54978d23d040a079485081e2a41f020c23380311fee3d4c82d84872076163c2ab8a65204205940998f15262a483c9788fcaa62b00d40178fa1062e4c4e35081e4a62304cc417530f80fe00d4982c1651e2921661cb8278806300c49738fca8947128c04140818d42078a018c03120c6216402f8080a5ff098c0f148599ea6216478a930d02ca416a018d30d20b6216478a8031041e3e8401b92b102ca3d4a018d021260e3bc442c8f15261a00c47d0905b00a702143eb90668063014c01892ff12524c1481052ff8d5222143a281f304fe4bfa986c49d01054c2e01b81dea613119c04148598106216424e905aa4ff4a4c7694859806a21649588f5290b300d493f8859207549fe01a92c31f961acc810808308ce236c4728897083e4c1c778805124fd4c1e02e926e810300e424f8080a60b108411d82e2a607196428c53018066254297fc94920414bf601b807ca5f71aa410a81f2a5f320b4411841110314bde407912ca23f1acc02d828309c2447a882c2b30d824412790c2b322153c7e78f85571e414bd61fa8360a5e70be409548db80b2236a978c03525854bbe2ab8f1884bf097c3778f8aa5db192c44e8918a53b01547c2828525394bae079913e9ee71d6c3a78f72a5d30bac19052e780724b0a972c6c504094b8e1798f5ca5c308d434052df8696056a96ec54f088d4b6e33a8718a5b30c5420dc41b06e54b5e3798f8b812208e278dcf8b1e354b562718b06a5a319140db52cfa1aa4632966c6b524d146c61b891b106e549fe93f83709e3b3c7447a850c8adf19142b752cb8d224632964c3f707514afe32281b0a57b155c58352ad8d7e11928a6c05322994a8608e80fe97434a845d0813718a94a8609d8139172149de2a38444a4b73db42ac8f76a4a70a040f9525187160d9a006c00d01a9493601c924b8d26110a924c2eb0645491e1409124a483238c7cdc13908a53c862af8f9a9e3f3c7c2aa8f20a4430bb407f52199efe3d6c1098f66801b481c006521580c244427c5c5570ab23e2a905c2d120e5035e06b844ea41303b40168089106942362a7908ca3df018c22f51d18c8606928e5c4b50135)))) (q (q (ReplayFast.packedGroup 6 0x416c24a848320a23e5481d45b988ce16e48104e438cee4aaa2dcc0531f9600c475c8ef10092103483186a9042a4c9c424874503ea0cb44988ff701de107c3eb836d0636419a206cef100623ae401380ef0086014c7e5923f20b616e481d86b308e2390c24b905109c646a4106840d1f41390e349917f010d16e60778485247e416c0188eb909d7448403681671ea5106e01e81e281df3c540188eb9267e00c475c816301dd03c635085b881df3bc416d906300623ae4014804900a63f2c10a841b00f621243a292fb037a1aa42ca81f5051603bc81d80870d7e3d4c036857908c903be014804900f621248c3884b084e46a422884eb019620d407680f101de0cdc8758564883700c475c808708f211cc828903b0d7e3b5c88d42db8d260b6a136c6952319014e0188eb900a6418c81089351ea609b40299063204224d420d476f80824d4a20dcf5300623ae491f927088271dbc17b42b18d4201149784053810e1b0415880311d724ccc04386c100a60ac6035923d06964082029c41300623ae477880531fee01247a982b10836390c012802b26263e82721c0311d723bc402480531fee104c7a982b10836087403d884b2252390c7d090f512524d5c7694e43882600c475c8ef10092014c7fb8f530562106c02093128837419c34280311d72087417c9277109644a472181d30835390e0188e431d7149de0188eb900f6390e015841ba6623e82209c0870d8200c42098eb885630ac418d90208563010c158854f02590ac604386c11c8638fc00c80f5040a48f415882ad06c20ea418d841aa3e7120c93b50f58d0e4c8a832c6a1008a111a2b8c09322c1134611f8a6c882f233c2024053882e014a251c6f30471105e04382a30d824a6404382a30d820814007820300623ae47218e3f05b6418c10d90211f420d1419f932a85b746340434053810e0a8c360805320c6463494c808680a7021c3608ef100623ae416d80530827119c23991f32075014e0188eb900924c9c76980531f4200ac03d40539c8638fc01e805285b7021c15186c11c8638fc16d8fa1040a080c00780e70e820fdc33786f303c6079413091be85b74084425912900623ae401589290476021c15186c11c8638fc1018345067e1d0416d86f3082e0ea2043c0311d724194251808720c6104c76984d10ae23d4c3a88ff726523f2c93f8ef1264e2124810918721ea4c8293fc08720c641943a8927f1fed4ca60188eb920ca128c02684d108263b4c9458ef124ff419404390630e9e41442b8927f1ea54c9e013804900f54c867c2903aa1c315e424190e0a4ff067489a524580820c7c98f5229863207922dcc045088915c62689065010e418c352874f20a215c481d85b91092461c46d905b0cb2451e24a85168b73128c26880311d72104c769804b004e01ea2b8c0311d7249c4244932089a315c42688f528ae3021c83180311d7211e48288473207611ec8a344d188ce021c83180311d7211e48288473207611ec82d8e431c7e058c78a85470cb6458c2dc84c909a215c42b685f68827021c83180311d72104c233847908e611ec828903b20b600fc26a9345088219b42a38ed72665104e043906308263e84343927f20ca128c9229327109644a40e982f90ea23fdc9149020a48b00c475c8047009601247a992451de14c9e93f84a3006201ec75c527182ce416a8a3d14720b5144632d841f0371104e93f84a300623ae42098ef1009201ec2098ef120ca021c83193270ea23fda209c4131e2a144481d8069239215ce0188eb902c64ca2209c57308263fda2b9d065010e1d4483144139c8638fc131818724e215cc18e830b26620ea47a98413033e06ba993c0311d72012401e808720c641944248745264e3f2c14692faa4ff144481d80311d7200ac7d086a1268a4194043927f20c54d162408146a683061c0799287862e049a288c03f0a224a1a993ce431c7e014e0299020a50f419477884ed094629ea288c08f00623ae4832808720c614440148f15250e135493fc74f20a1144604780311d7249fc82884d50a224a1c82d81691e2949fe0188eb920ca021c83186a509464d2a288c4950cb61354288454380ca4a0a245c693092e051a043c08700623ae493f903b0916119c993847108da416c828923f1e2a00c475c81631ea6067432d85c1036206dc2a19335878a063a245d06524fe40ec35580311d72013c2458ff709461a4c99a8fcb0506447c0f99051112a125c909814700f6009c7695335a0ca49fc81d86ab00623ae4043848b0946390c71f806726823e8499a802b269641429a0c04526294cd63498497028e3b4c7fb8fa104ee08fc5de532f808642320a3c03f028d4c660188eb908ee4cd293fc08700d234828f8c693265d179635685e490a3061c8f8408789163fdc83280311d723bc40248285204221443a291871f1e4d047e586bb24fe035404380891da64d1481d806f254e08141a282bb045a4c640c3803b01754c66778902100623ae4832848b1fee21443a293411f9624d4999527f89ce13b4828903b00de448a428d02126aa00c475c848b1fee012425190651092214403d93191da602249ac8f1524fe058c81d8f530d5613b449a92471f954d6698c8ed308ce4d54349804326a6110c7d084bb047e02aa98cc46700623ae4993903b24fe3c5401d923f20b611dc98c53578476) (q (ReplayFast.packedGroup 6 0x4574325477b8f4e1dec3ed53d98cee19b43cf4f1587c63c529ebd0ff0c9d4f56997818ea7a702d40c745e78bda179c2c643798332094e87f864a849f094c1bc824ea33318143c387f9233242b29e8c6ed09714f3e2b885f69ec70ebc16193ce9cdb39b47ce82151ec50af634f81e685730af41cb82b8924317f493b8920a79f089412853cd8a3a231203ac075056d4f2e1688705126f13fc49b53c98c0622729e3c7a9271d4e963c083bd0e061fcc4b189651166228c9d253c588064f0e43b8808a7831b1410153bf8bfe23629dec52701fd437e0e686d321be10847bf53bb85ca0ea29dcc06704014e169c28962a76f1cc49dac3e90c6e202a9d9c6d30fbd4e269c487dea7630ed40e68302a75f1a6c0f1531782024c5a9d6c6090fed437e16790de8ee31dc429553ab8ee60e228c5d18b1ac54ea63ed9021101144560639114915722ac14a53a78d360782455c88311554e9616781cd049a0bfe1c382fea7471cc440353a18bf61694323539f83c24e7634f869b10013c563148f14a7371b4c7f453998b4a14d29cbc225058a09429cac60912414e4e1bf8300a72312b4262538f8a3a16642b2493787ba1cbc3198936a71b172429a538b8c7620629c4c84512ad4e1e37c8800a70b23ec29a490d83f247b241cc83912194e0e1ee93318c5e4cc29c0c3dd10114cde3199336a6ff25a4828537d87721e1c3fa537b9d7215929bcc63507d24cda9bbc73110154dd61758324a6e7179c26f53718d321112858d0b10fe94dbe31b8f209de318143ed8ef10fe94db6201936ba12e1fda9b4c5ed09bd232e46584bea6cf0cdc8ead1d510114d9625684bea6c71b4c3ee536185ce4d7e1dc908d0fe94d7645d887ea6b71a7422153598d82080a9abc06705754d5627f8650a6a741e4405534b841a3eaa9a0c87911fd4cfe46b8956a66f1cbc4055333a1061fd2998c7a91011066e31a80cf03354cae139869b03c94ca61df860d0df21fda990c93d0ec54c6628f858aa62f1de419252f3895a13d2955c101064d4a0636987d8a4ff019c01152798e021fc293bc96711fa191a81dc7ab1e421dfc2d5903a926f24dc4055275910213d28fbd1f704992e161f383e9170949c62ce864ea47f0fa440491c5a0f60662895c6c308b9446e47984eea1d71cdc40550db8216060a846d0db0601421e84188d8a0cf202c47984f4a0c70e7413a505b8c0a1dfc3fa50518efe358a81dc7db204320fc4b84ff791f614c27e5c3ed05753e863d988089ea704ec19b4f2187c63c563d588089de320fc4b14ed391da21d275cc90912e9232e46589669c83258c41f87de9c7b12e42fb48a984e608c438c48a7808645420efc04103bd227e09887a306c116e634a81e08ae701b422f456f80ca421a29cc6b303e5136e46288f70a71122e4439322871303d417b42db80ce4412122c0652256058211ec065250103be09d8f6a810f1a1c015884b109244a43a2892903a64bec1da8225010d02a6015888721e9021e354804d25f60e240fa403181de02a406380870e4a00c475c8e3d1c820a2c7e5804d09163e8401584db0ade01a403d884b109244a43a285b90ae649d476982db20c61aa4343892925f607d40e98245047a0e2617383df052a22a41c44685890a13aa2b9c4db00623ae404380a905163f2c02680ef09163e84015807b109644a42b784eb0d0a3b4c87a85728d0b16e4054856f00d249d22dcc4db00623ae404380a905163f2c02680ef09163e84015807b10921d142b784eb04fe4bec2b9c48520c515be81d856f010e02a41458fcb0d66136c0188eb909163e84015804d01de031c3928e3d1c8201ec425884922521d148c281d31ed607cc1da82e707be089441b88a7058a0a522b7c48b1f421a1c83180870d06463226dc0a9010e00c475c846709d640ec23984db20c513ae034815e89b7021c35a93368917408405492c5062e3c542b986a1010e02a4245804503c603948e482a92635122e05480651ea6408499892c4881b1a8424a814681df02a404380311d720a2c7e5820d01de3e82145c0671e4103be04380311d7208541369062815303bc0298fcb00623ae477880491c7a390402180a91da6122c206905b247e151c83184db1f4200ac145807b08ce11e498b916285171a1c01586a90092212c42491290e8a24a40e9893f25f607d417383b5050e0a2c075889f04a1136e0298fcb01de010c245840d20b6151c0548ed31de21a8483291f3088a12ec26a903b08ce41448a684e31fee15bc78e448b81de014c7e580311d72083410a8fa120424d4c831440d81523b4c07784db20c6122c82893190819136e0188eb908f6103620680a91da603bc02180311d723bc4024807b02ce00ac7a9902126823e82206c4db081a418a26dc849230e02a476980ef00a63f2c77880311d72122c82893191f2a40ec24284ea881b21243a280a91da603bc02180531f9600c475c8ef10092021c71f92fb04fe1f5c81090670d3a153c93c84470cee19ec26d84cd0e7e20548bd40a981de010c20690630b72423483380a90fae416a054c40d20c603bc02185b9211a419c34280531f961aa40188eb9042a3bc40448049010e151c22284410cda19bc35084bb1f4202a444791c503e502a60188eb9004e214c89480a903a6060497945b980a63f2c0188eb9081a418c10a8ef108ce4c9c42491870b72) (ReplayFast.packedGroup 6 0x946d28009195a05843e6807a93ef1a1c0228d548f9b212c89494131b7227dc01280450086355469581d305f20bec3e68db493ef44a401280451aaa27dc0e954138fa236d42a287fb07460e442c8872303ae09ca0b0c17d02f6013c026804b1b3a35dc6a0857902c20d2c6cc54118d320022a02c21b1b324d3c6aa51eb82fa05fc8f5526b8d3212548c7c4d3088527de2a385451a560bec6da4915839e05fc0be80231b52070c6aa81c51aee083c4c146dd8cba108c0d941cf839e10dc229d269001110de0be817f24d507566d0868f09421b620e7c0090d1e011401c80431aaa32b469581cf03aa126c36c8d2b195a0e8c1cc817f02f61a8c35a86bb0d7236c46bb82b71b3a01340b18d41086e154c901832d1ed62254471845309da27da21bc17d02f605620e7c20d1b3235dc49a86bb1a82463c0b28da480131b740e780450072355465681d50012086c1068da91aee1a4c24d933a80130e441d182790dba073c6d68ce303aa01146aa8249008634ac01c8cad004a0744444888b10aa484c48a8da9086e368425e84790156002403d44379b5235540e8888b242632b424a84371dae3674027847300f53b5e76b93f2886f36a46aa81d1110a1d141248cad0bd60e64351940508e6367421b86c70d8635dc6dc8819009a07d43d58bc4a80b35541248bbc922b01146aa8dad19c607444428745008634ac01c8cad02f6501448a8d9d0d7635dc7b58163065a480c6a05405a40a4fce0b18d4083ab00e465680431a5605a46d241cf8dba07540e75283a1ca346a342d41d1c0510de244815e839f33d401280450072010c9f98d6b198a34e410b81cf02d238640b18d4d0dc2389449488850e8a05f40bd920302b237441968579069637b47b58d8c886b05a470c41cf807233140228d6b042e010c69c8025086e10d4342884b109244a48c39185039e43d434682f91c4a38e4242849b1bda3864331879f0ed638fa342c46700f605a40278e19090637b20eac6dd00724a0c36e94050d0a504c0ea8043283e12ec2f185f122a650642a841d58d0a501436e94152826090c0129411008632840ea888910aa509c8728c9ea84f022405554138dba1a14a0a9413092e507e3ab8cc0a827090c1c883a304f217d42f19412a5070e441d182790dba1a14a0a82430bea178c01c92832827137ca098cb8a5071b74a028685007250541218025282206ec02184951942075424a815f196a109c94190e5193e0224a0f528382fe015402c8c9f2506328aa11c21924234cf466041d58d16072c12181d103aa4fdc10c82fb0d8233049088ccca83f507c650541d82f205eca0dc65b0361505601c8c9c8d0b5014342941519d61afca0d86850eb233b2a0ac685280a1b743ab8cf10d6a5074a0a8471122a33baa0ac025009e01ec425912927fe33743459414a83b33c410b935119b950569f9918519b91a16a0286dd0d0a5054a0e94230eae50968728d16a847013c2138243004a02243ab80450086359c69a81bb042e0744a0fc885111220bc42a8103014d5076a0e87571bd1507635f941b89021182a0ac685283e12f43ab8dfe9c17119c23c84eb1bd11a1612194050dba00941c883a304f217d40bc85e3073e50540e581bb0d16085c9918885283a508c26f8685084e013c245846d1c16010c1948d3305f62cec5fc809f020620ba342c5f50bc6137c10b868b2646222442a88850376090c0128391074609e43428467283600940bc8a91146e261c25e809f008620bc0818d32a837002402480ab097a506a342c2170d164c8c445921311122154121848b264e002405584bd1a221a146f05423a80a508635a91f8a83b085c34593231112215435a8243004a507405580090916119c908541f84860e441d182790bea178c26f8a909bcb507c6f084771bc9507e23684711bf1507610b868b004a12f4a0c8467092e1214245804f1bc1506e68884eb1bc1506635a9210a82b5054121807307220e8c13c941927ee29b2a0cc26d2809505e0bf817b056603a2a0ad4050d6a090c9a88d59126a34f4a0a933d02ce3592a0ac391074609e42fa85e309be0004a09c4bd1521504602280391949503e87282baa81b0d2c901540b82fa05ec0b18d591a7a0d2c0ab43798c560de2694c0431a5150161c883a304f21b749ff874d2809502632f81b4a80f335c0b18cdaa80b4fcc6b7940500723322a02c21714d9500e1418211176d4fcea0193f319e9500e11f82431ad54fd69fa82850502363a9fac5f50bd6178c2f88d070506347a4fbc0e91a151b761c883a304f217d40be85e302fe4fd46d68ce327fe355412489f709be008c0e28d770cf219cc4f3820f0dba36a24fbcd55049205f40bf89f7097a368401181c50ce635dc2218499195a08344f353ff82fa05fc89953fb82fa05fc9ff53f5a7ea05f40bf93fb0482090c9ff8cdca80346d403d53ff8386008a9fec3db080927de0be817f13ee008a9fdc391074609e40be817f27f3261401153f7a7ee082c10b8ca8a7ef35441088ca4a7eb05f40bf8cf50046070c6b5823f07220e8c13c8984a7e7090466e53f1a1ca33520cac13903294fbe363806f05614fb60528184a7d713f42fe80a5030a3b4c9ee53e982a616329f3c8bb11a14f963f686f10bed4f8e30090daa7c3052c0a88022a7bf0c7c15e53dd8bfa4e429edc78d0f261a023d3c6291e2a))) (q (ReplayFast.packedGroup 6 0x4abc02186d9085a04a267eccb502fa05fc66484e113f244da59dc3910746072c1398c9d02c208fc2448cb5167633242708a9296770e441d181cb04e632740b0823f0012118c08184890cc61a3c0be817f0dd61ad4957871b0db210b424d8431197a008c4fd852f0ff63332445c68f22fd012e004816108c6040c24486630d1e012c233846d0ea645fc6f8404b82c2040c00484630912198c347804b19d6222c108925f19c1222e0be817f111644cc66e488b809e0024347816107460e440e5802b04e601ec42491870ea633e4957888b19c23e549f8404b80962cec1c883a3039609cc54883910746072c139817d02fe4fe41c883a3039609cc2188a8e9677058408184630912198c00485f5074605f41c885eb0bc617c40bf93ff04e6357c59d93f7038a502c69480229677013c013868f269a01ec6b78849255e461c67e404b82c2040c23184890cc605f40bf823f009621248c391330bea17ac2f185f11abe35640278b3b126a489c69e892d1ae933f64458b3b9aa23e54a08488b8d6a05f40bf81c5004610c436c404b82c2040c23184890cc6222c027804d009635fc6a289351b79222e013807b059e0582346cd6f1baa1dbc69d466382fa05fc6788663047e1a32331ccf1198237fc6f4817d02fe198c346d1331acd198e331804f08da009c10b807b1096214ca1394248cc7013c236802702fa05fc8998d67042e122c33084ff2351122623184890cc633040bf817d038a008c0218d3502c63524870868c90ab058c6a4466389121b1c22944d180f646d42f244899a42118c0b083a302fa0e440bf8cf119823624108913304e613446b3410388c60584331885519e238a466080270206122459d8d89042201342f28895242601ec2338cfd1a2e222c0218436967705f40bf81c5226d222e95c93268913040c23188551982058467886631c520e8c0be8391073205fc2448cfd0576345c142888b226609cc6b3823f176d222e108932d1b11122669a84890d1b05a470a410388c6215433183a3073237a4a07810285f705f40bc8041250d040e23188551982198c7148e45038a05846788009074605f41c8817f02f61a6489984d3004609cc021810305f638542388dd901d2345a17dc4951115040e69a8d67047e085c0dd804f084e009c1c88179073e38b4194868d05f64c8c5fc8b3b0206221404f882e9c8b198c23188551c5233040b08cf1074605f41c8817f1b1244cc1398d67047e500a42ac3a302fe05f41c88855226609ca6b2cce11b1e35fc6ec8d069a4f10dc36c485590aa0022444c88905960b1454648a782f205ec0d84889950e0b4455148558d1e134c38e867523f11f36015802719b9198e00486631a451c8602093de8cc70e8c1c893ff04e515e602791a70cc5118e00483a302fa0e440bf88a708c644cc1398d2288c7002445386eb0f9a119c0b083a302fa0e441cf85f102fe1a6489982730af232746528cb9047e00bc10c90f508d611d44448cb5197a215435f84eb08c6327c2bb9427130a12ec340843f0e421e2c3bb457987220e8c0bf817d0f9a44cc13988a708ce05840bd847b043a11e42398df919da485c0008de1037608fc87a84eb08c622146888579130e294c04480492622351a453c8a70f9a058469384790ea2381a453c7cd08ce058400483a307224ffc1398d6508f611cc7228cef19d6134c45392669c8b08741c8839f0ea235bc70d823f0d32134c453843f1a761514722832917730bec5dc51058ea237c26b2c1611a4f1d446644cfd87460e640bf817b01d2445c19547cd82fa05fc89987cd02c200241d1839104e61d4467e8cf91a471a646914cfd82c21f34693821d19fa009c882940d0d4e013c054807b1aca21248c392a90aa61254915510582c20874882929d1ac9222e2a2843e8f9b05843e6875b19d91f360be817f22660584693821d19fa504ca06941721ea1d4494e888b24261d6c3e68e06a82f0584a0ac75b0001504e013821d0d4e013c8d480a90002138ca08d0e51a09503610e85f50bd6178c2f88d5f01521d4402680491be235fc1458d0ca53b08740548751009a012470d8d87282e34523e6c027264e01ec026804b0f9a34fca0b8d00a4cf335c0b187cd19b544162448a769bb30224276929c9b271af420c4d71843243d2693c16100120e8c0be839102fe44cc139875119921bac34c871d09a61d6c65c4cfd82c200241d1817d072205fc67e8699226609cc3a88cc90dd61f5c66687fb0e35348e269926699fb058410e800902fa05fc3eb87d5226650346938cfd1bb235c40548751009a01247228d931a460d34882540d843a33fc6ba80a90ea201340248e491b2e505c6924d278f3a153c3b5817f02fa44cc34c8391073e1fec3cd832102fa05ec0b381691a4e0d3c0ab53f3a7e61b0435e8d96a7e739243628d8ea553013c228518f9baa10646ee4db58dd646da0b0c1611b31073e32f81b082c305840e78da902fa05ec6da8157069e1f546dc4db59a82073c6d481610faa36e40b28d2b25521f5c6da4ed79b42245634c918e82c3073c6d4891502c23b5c01c8cac9daf086c10a8d551b3235dc0208d2b02f650349f94161839e36a448a94111b4a00241d1839102c200e4656847908e636846ce80450086134c1398d2b1dae27de33a871c8f9b05f40bd857902b1058648a8039039e36a448a89f72822) (q (ReplayFast.packedGroup 6 0x20d442d918d01aa139c71a5125884e44946f64007a37a4c9c8da8006a37b11b423c8ded24fa3892003c089009236345008e350cce353401393271092461c09e8f951bda001c8ff86b11c49001e13f832d0662001c01851258bc617c489780450d4241942418e3fa452079418b85508d631afc93646679b1a012433391bd264e21248c38f951bda1ac43a281f5065a4492358c6a90d62389471f84851ac146f6236847908ee37b471292051c314496424918702fa05ec7ca8ded00da055a500c28d0d5a139c89246679b1a06f401380490112031c1d18179073244dc1068dd11ad61dbc34a8d390cce07c406a885b231a0afc5a18a01237907c614681f08ccf139c0f8d18d1c6904f60de8f8f0e8a07cc0f880d10cce04f441751a789c62ee28ccc637033144de6c682151c49382e2368e0aa22f017487250f59b42381c2f28d82a1c3353c0b38e1aa12b18341df87f69f3736842708d9c9c8b3bec716d081080933366d484731b39328668b846b1a1932765c084e709c637c2611c06f2659303e30687f69773291454980a515f12e062fa85eb0bc617c46888d1f09c234324d1c17d02f248ba456c17902f606ba448c8911aee08746c44891842208546d446df82f629442fa83a30bd60e642f185f1057629ec53780cf1a16344468f93f509c201bc68642d58c6e4dbc83d917683a311b49a640d78096003c65680d7193e019c16a839107461b7c13c8891198a32741218069196a32a40328ca302f62d9c9828ca503a222143a281371ed5224698293f68dbf0b5402580d7193e01a403380650d1e32a465683a307324b3466482b705061d9c44842d58096035c64f8c9d05aa09fc36f42d5993e32b416a8cc09123328c6548cb50bd60e641cf85f119a20d9c2c9855f0662308a16ac0671952084c0238069196a1acc0f98891115a1d5c662800f02f205ec72282d50eb60ffca048cb88dbf05ec07240d7995a012c1d18399018e035c65a806f056a1b7c66087571346331236fccad0096035c65a806f00da0e6406383a3056a32a41408cb1194632740078391177239143478b8104e61b7c3b78cbd02ca32825c0d30517012ee6656804b01ae32d40378ca905020e6406383a3056a3274007839104f23314982824317034fdc5db49a38ea23324142c6bf2321035e6568c0f170232f464e83a3072205ec06b8273194a08fc142942305f72d9c0678bc0850b32746568ca5047e0e441d182731972138c54940d79c5a32b460782851992012c0358ca3084e32740448047199a330435382fb194203b40168bb91972138c23589a301ad2ee65c08bb919790bee17d8cb0999b012c00783a307224c14966827897733274656804b001e0e8c1c88179073e49ac24a9231246e09e46628ca1199a090c0408ca50652508c5dc4c0f970232f4a0e8c0e9c8b08ec8704c0f809638b460781f900d6328c0bd8cb909c61e863d08a60981f303c0258e2d00d6328c64e8089008e05ec72280d5240e237c84a8cc90d563e6c5c350959c5a1b048c88cad193a0e8c1c88279198a090c5f84e45970232f471684ed19921b046569191198a1d5c9084e2d970232f40638cad07460e6465482b5050205e40bd81b10cb6303e65c8c0189c62aa25c0c5950892012c2f585f11c5a32a40358ca30b16155c5c092d519712e060258e2d195201ac65185570b2a17ac2f884490b16327465683a3072205ec600827f050a33247228279198a090c5c080cf181d391636091909803012c7168ca900d6328c2ca85eb0be211242c58e4503f242542ab8c9d195a0e8c1c8817b04f233141218c01026e2e0284ac3a3018e0e6415d90951a45438611f93af194942561d180c707320aec375804b03fa006c0078391073e17c4139869b236e0794269871927b610643bb4e45809601ac65185570b2a17ac2f884490b162ab2716c595018e32b4025800f07460e642f185f103d20a0415a8e2d27ee084c6608cb10d2a1dbc0f28ca1063233342a8852f155538b6063804b03d20e641d182b5195a1acc64e8089008e494c923889509c613b44718cb9199238b491c925919a138b62379421198135d666d817902f6059ca0d8cee9a7705f40bc80290f9a4a1c66b4d2983e6348613f80e4820705e40bd81028cc742545524103884606ba025c04b0cc6040a67ec03727f5198e0e281608913044c8cc44638bea17ac2f185f119d608fc6af44539a2e0a046c4416182fa05fc01c802282074394025816107320e8c15a817d02fe00e421b80230cfa26243a093f481d32bac52080a5151d012e0b083a3073205fc0bd81030912012c6f08cfd1c0e114c15b8d8301d20a0c68884ed1551114e0b0810308c6122433186bb08a533f6004816108c6040c24492cd0cc52cee10886b32351012e0258b3b1a4213fc67e4d2182fa05fc89987cc99fb2cec2448cfd19d611b40b081030012118c3318d210d461aac3578cf9083233fa690d1a90422085c6708cdd19ce1dbc49a940699fb2cec01381610206012c25d84630912198c00483a302fa0e440bf913304e64abc3a985071ade37c410b804f235219842454b3b809612ec0b08463020612243318009074605f41c8817f226609cc95787531991012e0be817f00962cec8998ca496770e441d181cb04e6012c64e8161047e002423181030912198c347817d02f22cec6508cfd0d6a) (ReplayFast.packedGroup 6 0x914025806b13f1289e5138da904363552513c21d042e359a510c92503e2035c6568cc1048a086465249f9924a35046d4821b1aaa1a6c122804b001e50140b18d2a939f373410e8d98924b48ec492499b9aca35da492c925048a07c406b92690d76266c099926907321aec2f586b51032249434782450096003c0f281f101ae266c18c876f0be24c142f18551084620942bd9064933735ec1088d98848b00f4122492583e24984492412f87460e640979357244d24969fb8d771aaa083465648e188422092443c0410211216e03685888ccf199c00346858d0a32c2333c6670dbb011408444d589aa32c2333c1b503e232c40f881b50cce498434246678dba32c224cc667093233023b4c7c106cd1b766bd820d1ab11a166e6821b1ab1199e3338d89041a359a333c2150436354226acdcd042a35ea24ccca9041e3292122c69b04e2078a0f8c1f100be05e40bd8f7b0932012a0f8c103048a00d495281f0893310940d74245848a47f40818d431a5a05946e442458072040c0f8cdcd020607c41228d99042635ea122c061048907c608181f11ab2083c9618d7a886b135c8e64245a526012a0f8c037021106d60bc817b2435058635e8740821309949d740e98d3e48a2017c27f0369001e0748d390086001c701802f092e389424a8e1902121f5c71c410981d234e40be81790a9e04a2074c0071c0600bc24c8cc5092a10d2017c109005e001c70181611a9a017c0368cc51bda11cc23880e882c305840038e030a2e059c32d8e188213042453b41b58e8a07ca09ec13d10910426084816181063312084c1090dc23892084c02f001e001c70181790bc617c40bd821b043a35ac6e88dad0d420794914841f088a0c5c0da865b0aa103a6712933d1c3100be0748cc5005e01fa074d28302fe05f40178023038a36343708e2507460e64063899b08e637b40af8e35057e0a344c4402f82c233d40bf817d226635ac3708e2502f200e40218cc51a72086c074843b21ca346c017847b1c32001c342402f8092022401781bb264e26745208aef1096042441a40e9807233141d18161072205fc0be913304f633d43708e2502f203a423d8e19000e4c0c7014161800e05847014171924a46120b0c03f09aa47320a0c3a3072205e40bf80bd018200f413a400982fa05fc0e2806f0045001e004800719ea0e8c1c8805302f205ec90d8dd0826705e40bd86dc813f221c8c2408785520392029c27502f205fc01f80ba801305f40bf9133000e33d401e817902fe00246a6809f028100260298ded001236340038cf507460e640438d1b09c604cc6d682b5235d04ce01e817902fe04ca043c00719ea00f40bc817f010e05066d6813384c602ea043c05d198a00246c680531bda1acc0238087000e33d40bd8211026621243a28d288267011c03d802902ce34e49198e18813f014c6f6808700123634032805f1a363314108914c80a701b46a680691a36018c6628087001236340038cf507460e6402982631b5a0ad41408211178e120c0b38e18810f05849ff80631bda11ac2348e2523fa3862004c009198a018467e4009801205f40bf846d1bda01bc8994009800e33d49ff806700c201bc0358d1b1a9a014c1318dad001233146e8876f02c634e2004ccc51c4a08740044053807a0202004cded1c4a1a9c66284e3000e33d427d8bdb235212a401492331a71001e04e80071a3607c402980091b19014e0298cc503d2021c0038d1b013e44dc6e8876f1a7204cc03281631a9904ce0039282813f021c0298cc5000e346c27d817d02fe44cc013804d00f621248c38745109606f42fa85e3013a137c0bc817b00d201946f68d4d084e1acc7b58451028a05045b78b23013e20d2043c053198a009c0038c9b02e235ac0998e2508f2086c1228d8d009a1d3c03d80a9010d09160038d1b013a00260bf817b00ce002415080de8267001c68d809d026636344708067009504ce6b581f1074602741c8827b00a63314106813283e3014c0b0d1bd198904ce0298cc5009a009c0038d1b09f617d42f1809d09be05e403d88490e8a461c074817b090a126c6f68e190d663dac907845103e60cb46a6855304fe0912069c20d00f5014e00391171a35001e27d85f50bc6027426f8007198a014c2718ded00c600e40b084870ce6110a029c007198a13ec2fa85e3013a137c1d1839102f217ac2f8805300c6017c6f68d4d177209ec897849d0b164af470c4053800e331427d85f50bc6027426f809d074605f41c8817902fe058489989cf144209ec05289f8800f13ec2fa85e3013a137c1d1839102f2001c029804b04f201bc8d38dec80a737440038027011207c402982a30cce308c2138dec80a7001c01380891c6a1d3c71280d31bda109c02940d3926a1aec2f585f100de489c2308465091e1632029c4e70092031c6f6846d0ed23e1413f88df025e481c02980d302663534035834b040104ce2f585f10262157c0998593144e20d2333c049018e17ac2f8817b237a1b04151854b184604bc6a685931bda014c271892d0abe23945d78a27026620ea0f8c049018e23740f88e35237a1b04151854b184604bc6a68ded125a014a0f8c8dd10b6012427380d504fe308c6f6846d1f09001e0138049011213ec2fa85e3013a137c6c681bd0cce35340039137041a37446b5876f0d2a34e40f880ed224a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c921804a9347059c6a0492d8d1e4ad246dc00f007e012a36fc84b109244a48c3844f0cc21aac8c28d6e8d4b01340f4807b10921d148c385e521ea3e546f844d18e3202dc38d44638226043451d42fb838600f4011428582f64722099c0c3000d00960bc817f004900be0178007025f00fc061c4dd23990096012802b1aaa137413880c281a3003c87240a989ba030a017c667000e012c0078047050a02a40338065005e0344097813319c235fc69f8d8f004e1a9c9a6807b1b0621248c388db05f504ce333804b0152019c0178007050a03440978133004e338c3a88cf882671aa40258065008e003c333800700f621243a292fb02660a0c6ce8d412352059c7cd926b1b4904ce025806521c204cc6ea412f8096011c6d48cf11b1238a401384d081a3012c00786a501a228846f440d188e604ba017c2850096003c00380d1005e1a945e4812f1bd100be05480070dd6012c0328067050a011c333802f08c633ac6bf8d45004e01ec424874525f6487413f81611be9118e333804b008e0a14054806700ca001c37580d1005e003c6ba866702f6009c03d88490e8a461c2318d3f1a424bea231c6a7000e1bac49688db08c64bec13f816124d63882231c725000e4fcc20c8d96805f37a46788d891a92009c359892f00f638c4424802f02c1034600386eb009602a40328067050a199c23186df01a237a46c48d49125e058471840d1850a02a4231804b00ca011c007866701a2225490988e300f6009c0148ceb19b6335c4d186a711b633ba068c667050a02a423186df000e1bac025806500ce05840688d7f1a8a48746fa40d1809602a40328067008e199c068802700f621248c3893f0eb6360c6a3892f1c1d24fe6a0892d1b711b7e0258067008e09fc36f8de91afe378449f92fa8dbf012c02386df19e2362401386b326711b7e02580470dbe24fc97d875b1aed24fe0258047112a484c03d80270eb6338a36fcced1b06009ca0092fa88c7382c6ff84731bc103466788cdb19c233fc239892e81530a1405480d11bd234346ce866719d6001c097932710921d148b88d7f1096214c01380890d36012c00d800f073e17c449f9104825f11e45138de081a3001c05482850096011c007866701a211cc353846300d61b7c013807b2352212c4248853230e27a468088db1a2a04bc9358b80825f01ac6808725025d27a6025806b000e1a6c00d800f073e17c404484ed025e353c49fc6eb0d8246dc39e81e503c608ec05584bb0e324f6c4078776825f1a9c02384510aa624b40f493f3000e1a6c007839f0be2463c0f28319025e1ddc6da8e48825f4bdc09746df8d4e11cc333800719aa336c36f8849230e113c46d84e319de49ac67646df975e339a231c6a708e6012c023800f0cce001c1d18399056a118c0138ce319aa338449f8f97229a225467c8ced11c61bac935845102c233bc2aa8cfe88c701cc02580710d4e11cc023866702f601ec4248745230e11442a984630dbe341a498d2d31a49118e23986a70096011c333807b1092461c22885530e8a0e641d182b500e601c4007817b1f0a118c6bb86dfa1ee3daa231c6a70cce11cc8d484e3000e45c46b28d830dd61d049f9857905f749ac6c340d18096011c0078667000e36a46788d17004e288403d88490e8a03446a4806b1b121acc49840d19b52345c678804b050a01cc09880d100e104fe13f86eb0dbd0346003800f1442376471486c1008e001c013866700f621248c3892d083238c2054c2850096011c333800707460e640bd91bb0f9a1a9403d884b109244a48c38463084e0bec13f82b503f20aec03580a91b52359c6788d171a9206ec245823f011220d43308b67027e1142054c4270096011c33387cd00f621247c7918723761a9c22880a91a0a337469e808901a204fc0a289e9105d02a602580470cce01ec42491870d4e11442138f8f109606ec0548d0b19c635040448835027e0342054c667000e02a43ad8d2319d9118e6f48d9d08c624a46ae46a5a376012c0078ccd0d4a11cc510cbc908da37fa352cde908f23784691910485f71f348dd82850096003c333800702f628845e386a517822f242318d0d05f62eda5e4c47308e249ac70a4bc18cce0a143e68bc70d4a17d42f591bb0096011c2f185f100f621248c38bc114de2f6c5e48d5e97b7012c02387cd00f6212c89486a50e660b144948e28979334147c28d6e97832f041628bc88d4b33346ce8d0b1b5236c435284ed23512f1e51091bb1a46001a510c66702f629ec5288a6f019e342c68b875b1a210a16025866707460e640378069056a0a148dd8bc7144229bc1628a6c978f012c00780071773120448a46ad8d5a17940f9828d1a1521562408854827b34446a38ced1b062ebc0138089050204f25d7c07b264e34ea510c399009601a41d1806f056a01b433380071aee342c6d48ce31a823684013847926864c9c6d888490dd61afc3a2921d1b721b7e407873e850b012c034866714422ebc14286de975f338c02580691a1601bc6bb80470cce001c513928b050a36c2513c46710a92886025839900d20e8c03782b50cce0a144fcd3f514dd249687d87f690ab134c89742858732012c03483a300de0ad414280068ccf001c3338317924a2884513869b048a012c00789cf03ca0c5c448806b13f2087442a8d3493f324945108891144e) (ReplayFast.packedGroup 6 0x326e13b827b045a0b825f1c2eb25e92f6e30f93d497931f8c8af4bc787764faa5e0c5fb27312ee61f3937688a718942294489877212225dbc4fd27b906563188194975f18dc91f4b87876e436a3f2c059241d1ba63f286e892231f94488490f8fca243a115c1bf04552e061dd893091b718dc46d47cd87c61f3219cc3bf067114e602d8538967718149be4a27808647ca510c69503c928061099170861f0ecc84c41e18d36078209ec30f027904ce34e81328103011404049f9893e49324f4c7e702f20f4c40087110e1617dc292868093370fa483f90791335268e9bc915d0815266e31b88db032e1e8c098858c927f17f4284864c85ff0bfc12549318c164fb2496c601076e16b432590f327c52456090818e91b70fa4404488b877e1834438908303064c5c6b148878c0a04341df81828f9b18bc7d0476f8c5e0f743d493c308111b7e7a2816720851ab6314864a8d4b1894300864a8d1b14149384669a2ca065a330c6310272065a2bcc2cb12bd136631587e30c9a457c48b872520fe131c063819889230f8c867448f8c96457440444538b2e42aa21ac2b70576023c93f44198792418c191433b8766416a19cc60d03090bee021854d26e10a161fe91d083c300f413881e683ab132c26c85f6827f0cec1bf8338827b03d4209413380864b72097c17d02fe0bea077c6bf0e79030e00784608153001c01282650d360e441cf8887064a0782017c4d30e31009600380250152035c097802f248632d2017c0a9004a03bc65c80c3193e00bc65e8cad01ae199c0be85eb0be205fc22484e308d2453465481c5007e008c0358ca30b16155c5f1412f804a02a40778cb919821d6c65640ef804a02a400380d7007e10d2061c0250152035c00380c3001e10d401280a9018601a465a802f197a0194651806719521acc0238cad0cce001c65c8469223e483c4978cc911ca334444b86bd027e14e2061c02501520a1406b40a98152012c0778132815300bc33385eb0be2018c030805d00be162c1cc83a3056a05ec5378a5114fe04e46a08d3f05023402017c0a9005e018c248813c805f00bc054c0250152030a017c0a9027a507401780a9025e07543ad8de083ab199c054802f283a04bc1cc80610746017415a85eb0bea017c00385e30be207546888d071a0211ac88f892f1262347a0eac0a9005e5074097839900c20e8c02e82b500be011c0bd8663084e199c003846b1b06351c34c9197234a06f48b8854719da223c9048d32825f01746ce8da11a1611ac8cf402fa83a00bc6f48025198236a4054866707460e646ff813d00c201740978ca1056a114c600413da522012a054c49d015104be030805d1b12453468b40ef801e00cc02540a9804a001c09780d6805f126c003868f2676001c44580070d1e009433383a307320adc01780a901de01744fc40ef804a030e00391a501ad02a600391a5009500be1d18399056e32b46ce8d770af200bc02580331a4d00be6ce805b1b6205ec02e805f1a161ab46a084ed051a22549208b86804b001c054802f004a1aec4964025800e00bc05484671116001c46d80a9018600bc0ea8419004a03bc141813c883335fc236926b1b05075648a8de4827b001c46d80a9018603bc1d18399056e50740bd80e5155232745c084ed1bc103be6f8846d08e2381c9358e1a818700bc05480070d1e1ae495a40a9800e00bc46d89150186199c46d80250152012c07780471bc200240368069027a370a077c02f03aa49f40548025005e001c44580ee83ab02a4012802f000e121496680ef8ea637c2054c02f0152009c01480c30f9a335c3b78ce68153236c00380ef086a0754077804f0892009446d8667000e1064122848f00f621248c380a9170232747c28e068153013c333807b000e05e40bf86df047602a2247c17b0917019c8e4441987460e640bd82b701ca15e422491a9170232743528d8283ab03bc003802f0d1e1bac0ea84dd0e31075600380ef11b605e40bf80bd0e2e02ea077c007005e4b34247804f0cce01ec42487451096012c2138025005e17d42f585e30be203bc20c806b03aa198433486ab19f2347c6a7848b011220d4076868c83ab013c03d8849230e17d42f585e30be246a422881d51a3e353c27185571c0e128470d41d589c213b46888d010942155c68a40ef809e01ec42491870e8a012c033806503aa15e422880ef09c217946c18d3f0942155c6c340ef809e01ec42491870096019c2bc845100ca1d146c780ef1a9d15e635586b31b1d123e3338a76883311244cd93f50a71075659d91a90d56363a012c8db005e199c00381d51b3a123c4d18da1004a27a46d885790096106449f4579800e15e48d249e9800e00944d188db03aa367424786670d5627a2012c027004a338a2bcc02f093615e24f4cf9b235124fe6dc86af009e01ec8d4884909c6461c6858065127d15e64d18da1000e236c0ea8d9d091e00bc3338da50186338c013934d0af236c46dc84198d6a1062061c00711b6030a4d1c00711b600bc48ac4971229123e233846d1dad075646d8007091e07546d28477177236820eac48f08ce27a40348d0b11b600246bb804d005e1ae43338007111636c49218ce3011228040ea448f93d201a468588db001235dc026802f0cce001c4d18da5091e222c6d8928b19c600949a149a393d201b44d149e9805e)) (q (ReplayFast.packedGroup 6 0x1b4c990905aa65b19dc36d5327880a420471853218b561dfc720531788aa12a2988c233015e472a97dc09d25f54aae3bc92aaa6071a543488326a5ff0f5c83587ab0c664f0a790c3dd0c66101443b8f20a5f704040c752f58e4a031c15c490d829e2432970c6970e354b766d4880aa523203c94852d5838e071415b52bd83f2243403282b8a57318fc40c4ec19faa3d9c1248ec0a56b0f2c6758123246147169da83e90c6e4712245c2bb09160ada957c21b1cfd4aa6190922903c54a7602e91c89de33bc471852998d361c6a406c7b31019495e3f69256a5230ab41af528b855647b2943c6750e354a0e0a78149004549fe936806b056934563f58d14a4db0aec15a92678d8248f2898c6172261128e04a84a2a4b34a4c01980170175325e2d58c96a4a733f403f4d7b8c3e0f2c6bd524da53e4a4c0c7436187fa054c1b04f538f5e3d4a923c51f0aa216cc8d252439d721582920c5270bed48fe1d78406a47721fc91cd15b02d548de0d3882ca46348a420d8320a45f25743fb489f8c6e0fa483f9079113d48a6190869f064933361758ccc9157089445551258c62166c892522786461a6c69f521d877a416a25fc5310ba212fa90dcd290751485e4ba88830cc1094643a8250a427054c88a521187fe06e241cc3dd080d07b60f781ed1071483e032815685130f7c83c88b7051203aa904c6410349481627a85d10ac947fe84b8d62a3f3181c8fc51fd87ce1cc414a51f9821a16ac29d51f390de21cc83c88fb271a202a8e8c10d21b547363208153034946f636187c691571ccc45551bb8d8a1f1a3fcc8790ff146d6098816aa1eb1ad487a51afa16610128d4c7af0a3a19a63188668a31f181c8c74e719ce23dbc9a58e849ce339c410a821b1eb1469e0a78149238d419e3199066a33f181c1d8918f821a060a8c2c05d00c20ad28bcc39d061a09d28b8c7ab0fb5459610a8fd29beb0f7c6fa4cf587920c1467a4e719cc6083c738515f821a42b271cc3c903ae38e28a6d29f006a0064094473f8d821cfa89bc0170401418e35b90630f8d44ce10e82111f6d42761df909ca24b1474334511784ae33b26d0c3e90c6e36849da4cb1939e32c2780cf2f1d1a058c7804f6387d23d8a88ac2eb06b933f602f8cfc9c430efc7104d8f877e18346c747f992d21fe26cbc60d077e0e7413a8d9704e533d612e83a890231f2c4088cf4a20b1e641914d978df2365a87dc05f02ad43de8c686db21eb1adc40c50eba2f2477413c50e58f562eba654c61b195143861d485f30135436e1df909d10f24dfa6f0c7251bc1433e3688762a15714ac2fb50a78c620fa43e681451b4142661f39330a0c719c436d4fa186160ea27cdc2ed0751131625584c49f2f0f240eb811f06412f7602e8bdc9f2b017c0ae4f8f917604fa7c2c06522f13d8e11682b50dc6031c3928ef1233110660ec841886b7017c1ad4ef1a0f64ed26f6c3fb1bd93b5e90192b09c930fe484f4e39816609ca71ac137066d33ae30d8cea9c6318dc8bb44bd8c1212f43fb4e29801e0802712c3d70809388684e8d631c3704046964e1982a2163a16dc64307fa0b6a707c2ed01e60c82705c3b30fe9381e3e088189c07173c40445e3919a1022054c5e3270e02a26fac7ab27450a2614488068f9f1af43e74c9d879232741904df18e7645526f6c73b0e7234e26c3cf63075e22846c34de98d360ca26f0c7a31031376637c87fb049a072c1914dd587f61cec15b895b8d8a33b216dc95b05b633b26e8c2290e560a526e6c7fb064d36e61cb827a9b6318cc8754dad889616847ee4da999b625da6d2c4570b1d368683d8196913f236c44f81969b3b072469e4d99a76a44548cc4d97813a363e3fb90d3067136362ed93729b131fb411883a89a6b02e469a4d87919e101a6aec6311ab90cd604e914285130e1c14483349b0705f4176909e9aef18341df8d770305350e06e8d4286c31f041b04d7f8efe16ac7784d7b823e4f4a6bbd0d31ac521d64518874831b063405c93ce9aeb01ac1024d6f8f320c926b5c119023e008a6b3c63522ed359684081929abf0f6c71686609abb101c84081989ab31bac13a4d5187920e74185827292b747644ad80670509353e336929885b70b6c4ad806b0349353609d816a9a9307ac7d14d47873a0e3c1d18d249a8b0e741c783229a87036c0114d4185de1dda69fc323064a01040f14d3d85da008a69dd32111a534e61e4909f218a0bbc34048ab9df60f944554d358c3e063a699c245065134b63bc832899c71efc6714d2b856e346c15d4d27879605e41758d269a5312cc25a82389a4f0fec3f487bf0f72349686292e10751348e172839d066a07a415f4d21919e420c19d4d1f87ae42d419d4d1b80ce48f268bd0b30811345617783a89a2319c433687ca9a1b32741944d0b87524314118868099e30f246784d0780d6256a682ce2d22ed3406840840099ff00fc22344d789ae145267ec05d050933e611683c9004a429c1394cf58b664c62678c27519df0c141d44ced8c860ff440c4ceb8246063a673c73b0d01338e3dc868099c3168c0b64cdd84624d2266dc8d70809335e1ed819899ab0f3c05c827899a31ce49a44ccd87ea0ea2664c2310ded331601e92fe996b05143188196995b25a446b840899530f2409180b9031d329638093ac994308b483a4c9f8e4a0a4264ec39d04f5) (q (ReplayFast.packedGroup 6 0x245aa73c629270153961ca838b0645538e31483dd22d953868b48408a9bf0bbc7ae54d38386534aa6ec6211001536e7388cef1b5632bc10a8d78a9b30f745e454d5a9aa366a972c06725c94a861ce82eb1a550bb600982ed023a4aa2675c3cb19d5148e29192a0a9af18042fe8a42a95b0bbca564ccd82f63332a6accb3043a373a8b2c88b123144ce8999164a9a7071c13a4839876620e2914c3cb1ad6367491454d18df20092972d3b925ca4d1aa67c5fd0bf62beaa3fd47f14a55336747821d2021532e3d38acca9931a4434a8322a923524456e51d5842208747e3433da3aa0cf2a63d0f10fe93d363d78f4c91df23bc46a54c5911629a2686c0451a19530e41f87dc966718042fd8b32a2f30f248bc54c1a3a22c52a5fc7a7147952f61e693db1001123e314848ea9773db47d4820d1d0544ce89994bb042639caa5dd1331d2152e617683a105de42aaa5bc3cb1b3a0c9419181c31ad539a6a5b8e77041639a2a5bc21704223d7a950c2ed254152d61ed8406a967095c15c54b1954232d455654af8bfe18042fe8b5aa95b1e3c7ae54ab8bfe17f458040df8022003c06f4d0b8792342aa54c5250f6e16325b0c5ff0c0217ec5b054a790e20612a52c33b185d528e812903f08e63a82a50c3f71031527e34c843e99ff1a6467f542f87ee1ee4a17549d87661012987c063261d094e3158253032d526e671881899df0c4467752c98fd20bac9645499a932526c107821b1ce5526e73282151eb552667bf8fb7041a3a42a4bd4972932083c10d8e76a93339a410a8f5ea92f3e64755820d1f8d34361e4803f00863432a40d48114b552561ce838f065145967d191651cfd178e83f85e2a92719140dc511580ca019c88a5491954e0b0c548548f8bfe17f45d6548d996a2b22a45c5ff0bfa31b2a44d07f22ed521e1e581791a7b431469e83a8a90b19dc3368798a20b070c0e49104a1630ecc85851058cfe19cc882548386760ecc85a548194a60b0c52a50ff8c9a43fc0cc547fa72a29a2645c5ff0bfa17ec6455229831e008c2ee80fe8ed70c943b58d6fa45235ba77fcf291d06058c77f547d91fa193aa3dc5ad0fb951e67e88e7f02d23bf2a3bc3af07662a6aa3ac6250ac1064e1f28175032551ce5c090b3247d51c61ee9071266121d6052870510e9518e1f28660a86b05eca3181a4981f0efc43890830672303c04e9434a8df168c09c923b0cc14eb63c293aca8db220c718546b9772433465242878c162e1a0c9d07f116e03ac0c98287066551a628f899aa8cf43343fb5465a7560ea2a26c3e128991a7e34f879aa8c70ea4a30c35528c14fce1eb93f2831701740c551cd80224732070c011001e0382a30c0f90ee71dcc17b53af87c24eba810d0210fb934d61e78d34a82304dca0849158c360f3c0598914a8bf01ac881545d841e3a8a406c3e31019516e3209224a8070fcca015459a0fe1982a25c7032895515e1d68300a8ab1c0c187520787fe06da701c04104e5036690380d8851341e43f18e030511514e1d987f6a3271b0c8c95451822642b2a27ce310f56513643f88bb1c69512e3c087f29c6b0b9c71a521787d2485c99854498166063aa0bc0c7282d511e68b8b86a7cf38949f3813ea88b0f441d45443812e510630b943709bd1e7e34e879ea87f1a6c38c53ad876e4eb49f8543d812e12e2a1dc70d0e26338a071c01d0032038aa1cd3e502c150de21685168ccb185c33254358df209da6a6c5a31a99439e8738b86a8671dd429382f6a8630f4438b93990af50a5e16b83ed07860a5a17ec10105f94c9e1f49326a85f0bcc1af542d87e61b8a96ec3dd25b950ae2948776a85319e433e873c9b3341fc83c8d98a6bf1e1c302811326bd509e1d6941c901b18bc406542587723292a11d3f121a62cea6d4c3bf1b5150868d78b86a83f108c7eb53ad822a4eb28ebc13b23ad501ea0388cca83b0f7420250918f5e4242a0dc7490fb1506609c816aa82f04c43d187252191381e3b587c68f070fdc703477d8efa1e0c33554138f0a0c029cbc6b90d01473600780e292630fd48e64875a72e21d44985291873a4a42a08c3e1116e41fc199819303d2031c15a540fa47221ca251c2af09454ffe9ff93f6a3af0f8c3d991d70f9950360fc82b4a8170d4415a5409845a430c13a803d1441501e83f9198a80b086c7e95403a0fe41e444f839d1b310a5e11690d112de21f46cc4293852e0e0414954018d2a09da9ffc87912d242da9fdc85704554fe628b8000a7e74fcc84853f78c1a2e1a9fac6bb1a354fce9f38400a7e30edc303811503054fb628f93eca1a30efc3068871210643426ccc3e91b314fb63d1858ca7d70b9c4b78971116222ec41f8301066e05943ed4cb587c232d29efc66d0f35434619c90d10fed4f761f19336a7ab03e417b53cf90e2060a9e1c04526254ebe0a28631066e4d740cb53ada1ce0c029d1c013003201f23fcc60d077e1fe419c539984f209d401e931ea71b086410b8e90a6ff00f401d8320a6fb403c80687d1200d4dde1ee9336a6e70ebc1264ce78e72339a693c1790fce0f341fc82eb24ae43143c993db1a4e1cec676494f88121e8c4a788d0a6df003c0945357879a489c400534d818a4aa29a5c32500820c8a9a1c18724614cf631b83e9032d4cee1e687950c3220028ccc3e9233100de954803706414ce683c936ea643) (ReplayFast.packedGroup 6 0x330a1d3c65d24d500beaa786a1074e32bc017875319861ad466543a7a566553c20683a70eb61d4c6748e2b1c6e36449a78c7899d3553c351840d0fd21ad47138d8b048a33cc013920d24b90e9e02792b32a9e4f0c20687e91b5e35e412291a319ca12ec0138ce91b5628041d3807b10921d14a9980e699d335e43f387e90d6a36cc2708f1d19b319144114c79848a1adc63c8e4b004e42f263ccce5223e33ea63ac6a1004e33a466c4c5398ea31e462990a7173925162f4839b0fd20e842f792b106ba25129a7cdb304223642959d54f0eaa4acc3ac874b1b561ad46d952b38fce1fa49594e3f8d4201142f085ef1c7d4c3e2888550874f01cc1d283a70736535410e94da8f8b1f146d54cd38b5a1ab2141c28324b932fe3e880308aef1f443eb8cd30aee32fa984c06325f94976108804d24ba54d297cc7e90e7933a62888ce8a567109441251a38fda1f9ca1f51938fce1fa44114e1d8fd61fa4362834d0f8d379e3f387e90846197c414469f8fda1fa4151873e8a2301049a744738fce1fa4aa6440da56611cc984869f08ce0e4c1d08cc31bd602049e1912f01e211c42368ca92ab6380420685450a8e144419244738d3e4c24233912f1bc638742398cb708de196c65f447388e611ec32d8de69c3b1a7c9848de308ce0e4c1d09193196e11bc70e8cbea3271a7c9848de308ce0e4c1d0847308f6379c70ec081278603c42068ca90a8a151c0dc841f0649378e8d18cbb08e6378a42ace1f225d103620680808d3f119c34f930f10a91a7e233869f225e391c70e8e1e9c8f53c4ab280809c3f17cc2f086dd04c6137a70ec69f29e217a40e185e10fda17cc1d386a1232638cc70e8e171c3e1f4c7174e1fa48a558a70ec6a108ce553c35f8393038617a42f087ed0be60e9c8c980f127860e84aab8545064a17a43f38e468d3f119c23c847b0fda17cc1d385e90bc21f9c0e18e1d0e4a1a84aa780f123264be43e895610d3e38347238e1ea5f317a40e185e10fda17cc1d386a123264f0c1c987e70742388c70895570a8a0c94723c65925f138762248e1d2abe1fb42f983a70bd217840e186a101e2464c2a28e4b0fa2391a42ac1c30d4217a42f087ed0be60e9c8c98cd308ce53c466194ff10aa32eaa7fc46701e211d465f85450fa2333a42ad54f0d7e332c04086a129e2330c1d2839310aa051caae8278a9e3070c34a93969bb7376c3eb8dca9c131fb43f594f0998f03c42a394fe94031d6c3e2c74f1b6515de3f587e90aed00be3f687e70eb61d5c65d802f198d15de36185770f8917966d18a010bca38246f184eb1a25103602283a50726103234fc7eb0fce0c6434f526b8846476a3a3c7ed074a0e6c3f486bf09d60ad43a3440d881a49ac13c5565aa9e36ac35f8e2b2aca33cc138874d1c4d5596aa786bf1c5636ac1d28393013a09e442a87531c01558e0b48d36a2df45bc8e053978fda1fac9cb4cd9804e00a466c55618fce1f44aaa8ddb0a8a521294ccdd30fda1f9c94c555f8fda1fa40774e1d9bce387435f954eaabb1fb43f38749198e4a661329298aab7385c2398cbeaab31f9c3f4865d104525162c587c89127251444955578d42289aaaac7d51b95554e6d9874f1b45554633687c4aa9f1fb43f581c30d421a02aa6c65f1045377e3ea8ddeaa971a7484255498a121c0449255478e0a1c0c580554586160e220c9c3db075a0b9c20081931199502e1ce940aa81f0434a07918e8d5b0f742ff86acaa871cc45e4554187b618ac8b648ab819e22aaa9fc3bd0e0624926f6c7e91bd954f631585ff21fd54ee1e190d0a9370fcca4d5531821a42748799530aa7304dc91d9176aa6f12cc26f40d38056034a131c263010154d6026821100f5470635991c0aa6709fc29c4f919f2241baa98c5970d4954be438909caa5b07347b3552b8c724c629b7c01926dd21362fd8625109a42b2a94c13707c2094aa93c615031d421630785b12109082634c87190fda0822a03d407081148fe168923e8d5b0ecc3568cdb99b6248a9d0c5a50efe182428e86252742246447c8530a6d70ecc168870326d648faa92c7612a4724f448e55218c8a20aaa8dc8fd29af16b4327547da8fa1012a1bc6010bf6291ca6b951b0c8a50daa3ed47d11a9546e30085fb148e535c21686012a3e28fc52086e12a361b44211900692ab24244aa551f87fe524aa8ed15d0c9d546e30095198a0a29129a4c70b2691545e3888791100154561f49330aa270eb42025511819e49d29c2c6250b3a192a3c3cb3b0f0e4e12a87c3b7030550ae033914e99a308d46684db187ce36c29f1c3b727c50bd617a942aa5ab0e8c01286f9072209e226cc3e909b127a631089e8886b4b5421a42ff876a0bfa85ec05b217924962ff8924aa0b0ec4a8254bb8432082c7e24e699cd252eaa86d17717a910663488418a6a718a49a9864aaa170ef43fa550987760612a83c6290c562de2a82d1af03092ed6314862b0c4a2ed2a81c871110d540634e8446a9ff151419254fd8c5218ac53554fba1a64e52a7cc3db0cc153de03591e8a0ef222c19c839d20ed53d6177878f0eed53ce9ca8a8ca96352c452a54f18d8e1a0267fc4dd19fd53be2d38a7ca9db095c2c446f7843608347e24237846e1bda8ead4cd1fa1343668684409cef475475582131ced177e2f685df0aa153ae1dd8182a9d30f344005353a6a6)))) (q (q (ReplayFast.packedGroup 6 0x379c02e40d3809a034a140c02f0432084c6a9409f805e085410d8d5280bb1b8402e85e50502027c6d58da3074e11d434f43a7813e36ac0178d571af2083c3f587471b3e23848b7855310ba0e9c20648e1813e36ac3f587e9065a25ac6dd87d50d3f0e9c6d3466380c649ba2f2c05d0dc2179434f8dab074e369c3ea8e1d1b75179602e82818dc2027caa98daa813f1f9c3f488e080bb1fb43f382c11c2255d404f88c305021b8404f85e5058238441d285e907361fa4030806300be01740d282b512522ef43318d1d1a1e340c2118241125e52045d78c08977b0e94160839b056a198c68449298432082c6c542818dc2027c2f282c11c220e941cd8cf700c2018c02e8bbd056a32ec1408a87125209046008dee997732ec68c4cf79186027a65dcd1308d6343a5decd8b1b0211ac6c245e5805e35a40179414813f0b0470886e1005e179465d9577013e00046b48d6d194d027e5de8e011c4e330c6f5868b042e11b404f4bbd9bc608645de4cbb858238443f687e72aea0b0449487590eb6389a2f2c6e1005e55dc2f28cbb1ad209047134cbb8dc255dc2f282c10eb624a6a928e048bcb1124160802f19ee38340008cbb043200ac2f289289c1b1d6c67b4d6d88f208745de4cf7aaee38043ac8e2699bf00bc67b8cdf1ad933de120823f19ed179644287450bca36140e28e090d3a38322f2c04d0bc955de1608e110fda1f9cabac6990e35384601783a5072609cc8d293ee9c1b38343e88e111c3a361266fc24319bd55ce1058217195532be0178d791aae0834657540d87e608b417590a11b0605fc96a937f00464454a0652b987e24ae2ab8c39d071e0c82989c04501024c6c989556f839a093aab6c69b1b6955ae097804aa403004c900542fa85e339a83dcdb120f63beaab4c3b11c49559e1d8941caaaf0facaab556586d24502ab1c629177155862d694f0aa870f9caa1555f87da0b5c371555d9c3e3c52a8dd51b12cd556e1ba9336aaaf0da49a3550b8efe542aaa6c3e90cc15506212950388463f4a90cd2192a0608641058fb6aa7723642ce9276aa730eec8c7553588464022a99c83d0fed549601780010482368a9f7c3a527dd39e610b820b043239e27adcf5b1ece084473255039f46083c7e954ffaa3625d2680cd0129f153ee1f18bc8a9e338dc9f15467a8ce4ed2a6dc3db247d5356322882ca94f5494327543fa94e24629f7c02f04e94ebe1f49352a7230eec121818490eb0eec43a535b8a0a535a5e3c705178d4d3e16b8db2a66b0ecc652530f875a38928d0c60123414c362ff9528a5e3191490352b38c020ec4aa052998b3e04e4129526b996e0ecc66d525d89fa1932141c283200d483639284f4a10f421c48c51a3822654e28d0c64921e743cc9f15197922e535a8aec02f25e1447ea7c8139247543a627f9390a1a71b4c80e50bd824e3c1a85cd33f0fbd42d61e9818ea14f0ecc6af4e4b8782392a832c3cd06493fbe3bf90b09ecb0b9c7a5c7af275d39be7ba8f65042239ba794c55f1e953c7685981829c970bac1b483249c8f0ecc7124e3f85d60da41f5835c9c772e0471bd0f30c9d38be369947a9c570f9c9a94e2382621e8c2c74e1fa2ba191a6f9c2d721d1377e0d688249ba708641058fc6940328047ee4dbf8c72162a6d9c3ed2341364631f85f698f331e484e4d37a9f62e02698c1bf038220da67dc2cb2279232e30688cb212933ce1e082eb06d2222a674d5031231333e3998ccb859242ea663c101213932fe43988fb0a6512f61df8871210612f419c4cb78b5a192a63cd0d3212931d63bc81011aed28067f7855f1e510d161a290b893ef1bac37782ba928b19b44fb409f809e00ac04f4855877a1c0c2ff87f68bc30b5ca9d4495a66a06da239d35b0aa10a0e10c8fce848b08648084009808a00bc00493ee805f091401784731bfa553c9e18dc7063238343eb87d31c221adc7004245a7860e4c1d083a7048a12546634245874e371c017c02f261a0a0caa782450d8a1b0c0178045128915deaaa8ddf1c4514be1df90b52129091612282831bbe372c141c283005e1a842f085ef010a4c3a206cd9f1b7615546d3428389f6419470f86a1005e465c12282830eb6369a141c6a109f6419470f82450fd61f9c3cc87d70eb636da122c02f2566553c35085e90bc217bc9848245093e12747138deb1c2e1b7414180850a2238bc2a88d370a5e103435e8e330b121554587440d9b561d4c7154283805e091424f8dce848b020c017d2b30d4200bc12285110aee215414194f11c8e1b747134283aa9e1a8c2068def1bd634c436e86b50d7600a46cf8df30506360242ac02f256621546f786dd0eb6367a42ac24509f6280442a8e1f090638fc8324a01aa9e1afc5004577a786091418c802f196e333ca78857719850916659802f2a9e09143638dbe848b31e401792b31ba609146df954f0d46103435f8c751b36375c1418d7c98f34acc94c402fa56600bc36e8dd325661b7427d8e1f20ca2154aa7804501d238fc71d849b1c4e31e471b86bd197d31e636e92b309f6215470f90651c7e126c3a78e26805f112427d954f27861a843f687eb0bc217bc01786bb236e31e467484a901e2332ca6a8319261d33a663c954f005e1fb43f586a1236e1aec1d394d5199728049598e271c5609140e88cf298f31fb43f586a1005e46dcaa786bb1402) (q (ReplayFast.packedGroup 6 0x4284138830b0a0a142462d8ba91de23222185c22d023a428405483ed213e092483a803d22f2051c322803b0616145405694b7230a3c0403589611b6509c61f681a7061509261f683c1007602a413883270ff608b468a8697023a427c0a38645039e09246c18435016e1c6433a92a0849309c419386970ff643146c186eb09a21c646a180b90361073e15d8db50569051e054803b028e073c1388dcc839f0fb41e0814701520474850909f045a41d48bc8801007a15ec310830a828f08b4124907503b2073c116824920ea0764054811d07da360c01e84351bda42840a3854f15aa2c7c19e8b0927ba069c4ba946d14cd153e054822d20ea00f41f6811d21420f040d6865d0cbe0c2c0588d3d230a273c254430ba39e38349364147845a092483a81d9015204741f68d83007a10d46f6909f078245e4850803b028e44bc07880b9016234f48c289cf067a1974842830b15062bd43fc8b188617047485083ed045a0f0468a80a91b0641d401e843523a6427c8bc803b210a19740ec8ded013a0c2c428833910f225a484a854f22ad214659c8b5716c61fe62d091d4861706ac1858297067221e44b4909514ba29845328dad0a9f1d648f1433d963a2b5458f8b0914964f742f0896e849302a426e803b015209c419386970ef21be404e83ed023a42841168d830e321bac4fb8435018e02cc12481ab103e0c2c3fc8b2115ae4394534430b9466293c16a8a3c84932c743fc8a4a81530474850822d07da02a4936833d1a3619d498d83c104e61a6c862830b049219740eb8d831a8600ec0d88d35031e188438c433d87da0f0411682730152075c08e90a124da431498d830b0492360c6a1955f0dd62f82185c1d70d360fb498a955f0dd61ad469c4249878208b413980a925fa04741f683c1218a08b413981d71b064284054926d1a86427c186931b0d360b9468a803b049207a46da8d1b254e19d4362854f17be12a41858bdf23aa12a406389610b1e16bc6298af720fa12443198b910f562e8419e454f903a207c5b6871886172f7c22187171a6a21444b0830b23c61d4c8ab430b8616153c7a281651e19153e23a8469206d0c2e82a94a308f23aba124c11d07da0f04862822d04e6075c6c190a1015249b46a1909f26361a6c1728d152abe44cc6728ded1b26055c12440a9878208b413981d707da047498d8d15218a00ec6c1854f1ada1bac6a18bdf17c202a41854be1878200ec98d822d04e61a6c32e8be10e321ff40c781b097c319745b64bdf8cbe14545b6cd350361153e26380672abd02a698d83c1045a09cc34d811d07da1c3c0548d390d8a1af4aaf430b87da08b44e7918526360f04139869b225e12a40e7d25f231a557a054c3ed045a273c8c283c104e6075c08e909f26361a6c17290a1218a360c3878d3903fa36ccaaf8d4300ca37b435a9133049100ee116811d07820fb401d8d5125aa0ea201dc11d07da360c116803b086a153c83a81d9231a0fb4116854f20ea0f0408e830b075204bc4e7817b030e073c05449cf80d201bc15a40a9845a153c83a83c107da047418583a9025e48cc8c2831f0152534ca0681d90076061c2548445114e207c4e78de5197232f423a8cc0939f0fb411691850bd605ec4289133139e01ac6519319174121464288b6c8a9f047437c802521420fb40c3822d0a9e19b438a921f056a383491e4b2f965e55049578f66965f4e347bf821d1cc921465f08bdf052e2cba2a7c3ed023a1be4012909f05ca428411683c11a2a431401d8d83086a09c437581871a7237b48db8ce50d7a1ad46d992191a86340c124865d036109261f6858f14a23d8c5ea8f4b17d504761e083a10fce1fac0178323023a4fbc34b879907820e8401783210a9e0c8a08ec3c1074200bc190810106461de43f683a50fd61f9c1f69193035a4b847088799024a04744288249146e35dc54d4e1187420f04017869d064521464288435236e0ad2706c017001e02f2702c5992351380671681969bdf1c5c66a4de78fc2181444e4de3846a4d226edd4e129ad257e161895e9b9f189465d4dbb8a4e052c2c64daf8f7a1edc3404da78b3e1a926d1d1690c95367e1ee933110ee559a6c2cf950026460a6c0c3b326d935f61e9862102424f4a6b6c22d056a430cab682729ab70ec478e95669a3f0404a974d1d875a1834a104d19a476065a689c8712106427485287f49a1f544477d41f5876246bc8c7417182724492015c02b041a01340b881f484df097413783a89a1334443b34d03811e00ec2b74cf780d2117a672c6eb0d7e1a0266fc3b305a652d265dc5fb0c9531ee1d98d1e9813425c723427d8c7209f2600c03f19fe111c34e880081271bb404984b897fb118433a84b897f32fe477684e320652fe627084e71dcd218e0318862977b151c9754baf8a8e44fa497c5ff0c5254ca428c03b10a11cfe3f687e90e7d0176aac805c8f0f18143c343a78072110202ec92f074e01745d787eb0bd21fa42f790a30aed2ebe884892f874e0174041892f1b9611ec659492f874e01743f488e117c21f9c5ef95551bb61de44128823035a06ac5978b6d1ac6433446d48e1805e356c1078d7c8e8f1d1c381870117f11d1e625870517f90e9e37083a68d3f32cc01782171ab517963f687e70d1e1c62124c02f19be355c67282491b5d10366408b5723a231ea1d3cdcf00bb) (ReplayFast.packedGroup 6 0x70c16084d112f237961e794d304e602e438c44d192f213441f983fb07f226444df82d512f937361fd83a885131eac1444db791d643a26bcc60b2a09347e0e281c3198f3d6c10582171ce52e465c880ba98eb0b2c3a193b697c30fb416b8b9096c70ec47c841158c0e04546ad4a13879a33324f5c015003e0b0450989eb16c602f2518c74326ed284e0e381c30582284c4f583d104e5284e0e381c3078e09cc05d4a11819e1ccc27f8ee893e7141495949c58762182c0c149ad8392070c1e48320925321c448c8da68ed319744d689790ed226e449489c5038a07240e18dcd18ea27cc1c5835f0f8226fa4f9c1c3142238144f94a1187620f5c7128d1f1b2927961fa9212938b26e44d689790ce60054010867f1c3524a64dc89ad12f219cc00a80210cfe386c4dc876913be25e23b4c9ad12f219cc00a80210cfe24a43cd8127210a27143b4492992524ada3b4c76903ea28b2494c979135a279449489bf13a62f844dc492987ba559c0fa88cf210624a46f28313062a42146db49298f4624a45168a0b82a6516a4fdd08513f527964dc89ad12f219cc00a80210cfe386c4bc89ad137228c4505863907fe284428f858d13ca2f8470549e587ae0f744f28153142528464d689790ce60054010867f0392070c0948799142128c61d881c9038610146ca88cf0ef221c484e8101210a2714508cbe106511da61ed83dd07ae278c51887691421316e3bc8c5a941726b44bc83b1002a00846638d790202049c1898a0b0f82274c50889e113c604dcab48e01119e170c9e74d799c3a28b41ff86730cfe42143cd8315104a0ec43e089d3142227844f181371af2380270ec607021a07d46ad83d714621f045084cc7935a25e43398015004219fc6638e1b8f36049c84289c4998f0ec40e481c314521f045f089d313c210146ca88cf0ef221c4663832897c30f241898315210a38148e889fa94530ffc4124a0b9462559c4669079270218cc51449df879231d24d6c9ad12f226e44ef89d327fe282c1e4898c94170ffc17183ff13d619e433981c5002a006c0e186db00fa39c44c149df97c218341d889df12d21fd42bb83db1abe508450549df8762235c43c93fd213a042c4ef4be1838e070c70e909d0672040404e8e1b0ef2358c4b488d717c210241e482c104e5387643c8969212a1be443888cf038e070c5f08409058241d270dce1117c32f841ed89dd1c0b0b44656891297c318341d88405119e420c7028d5f26d627724e2cbe1138a35da708c1c903862232705c9d3035d347e3bc88cf1a3e0c9a63ac1c903860c8c63a83209c0b244c4fe4dcd87ba0ec43068dcc9bcb0f741d881c9038618346ca8e1b1ab537366ca92ab1ab526b64bc89bf1b3e26b26dbc9b920a2269a655c20f195536ce87893848a9f153c1bf935e9b5b18ac8bb4dab8bfe382a6d1c3d703e936568ff84049af318d45144d738b5a1e9a6a8c5a30f5e1f6a4e9c17b13a534e609b8e049a07466497a93b48ed30fd40e281c902a61da24f0c3db07ae278265dc62b0b5a328e2ff864a993328340898a2c98cb16b49864c5b820242125b6c629101528262d38cba940f1f6c99f840893a71fa41fe90c4938b27144e98a08940718cc96e49ef8c4242d24f6c405267e1f724f5c99505a2261205dc4150175279e3c08a028aef1e044ef42498f02281a05dc0bb0aee0924339867f0fce1e6c0e18b6d131a35cc0e689828493070c2bb86730cfe02ec3f3879b049235cc6db81c51b2a082c4f345778aee270e33c86730db524a63d58a108aef02ec1c987e7050224a41b48576925327b40e481c306460c8488287790202048c6bb89c28aef1fa44f783930fce19e433f81c903861f1c4f587ab084638cc1918321220a15242bb4281838a070c1408dab1aae083c6bc4281838a070c14089291ad102ee20e81c7039202ec1d44c5397c228343c28a2c97c31e043bf8a0896af39bc5ab8faf041a3a225efcf5f04263e6211fcf811faa08fc7654ba99eb62e8673f820d1f4502ee00a801b003e05e405d804a9723071c0e483c329a653441d44b6d93721e044c64b638e2e0f44a694b57842e082c73e49d38216274a4f2c3db07ba27924ffc2e726bd153e2a78b3a938b043408989c4939f0b4c83948519e3e3c6c7c347f9876e50822f0c5890b161e8c09893668a9f25a446b951289a305e43f383d321890cf6466830b8b8645d2138cda3081109264f8878113fd051e1f9822d057605e41e783a905e20bcc6b680ad0166008a097c4ff25e50476285850515d902a6aa38a910e022a6a01dc0a925aa04741f68d83045a0f041cf937f086a00ec1928321259604bc8c289cf038650348f08ddd1962051c53f87af14e5051e2f585f10b12197445340a9823a0fb46c1822d0782431484f90a105ca02a404e8147049241d48bc81d9007a10d43928ded04e202e4058857b1a7a0c2c19e84d1149e1344a1b94fb09b22c9a268c60109a218a45e4864d06ea50fa268c60109a253f432644d192321784590433d87da08b43928d43056a07a403581a50c46190419e86010c9a245c48c88b710e217840c2837517923264632813b06650cf6a1b8a3d29f6293a185c22d07da0c2c6a182b500d606943208505161a2b3c8eb8b06861714145308a4516160a5c5864271823a0fb4116824920ea07640548d83007a10d46f68725028e))) (q (ReplayFast.packedGroup 6 0xb640d381a902f2024429ed2c9104d0c661e582eb024633ac16c81a715cd0b6699d87951a65091e3bc933b19d602741e581a70352048c175851f0a7a48c416c8319145e16b47f5894f1eda2a345718ae7048e18942ff94c70c95253e41385ad129e33b220dc2eb08360ca2517caaf15ca2a6458b83d9058651dca3885a3080a2c7c4678ced11421e8c1258a07039634b2516cceb0122048c30d83a502f21904498851f0bee1bd451684a30f06209a516cd35097128761698408941b0d2c1a685e6940b0bac83249fd885210ac44e45618b8a170c3d4856093f70efc49249f58e16015a3c3c5a716761e1c4b385c911fa28224f9c613100127c61ee949c93d3221c2d38e3693cf108c01d49e385a227ca4f0c5590aaa3cb24efc3310abe3efa4eece8f041a3df24e9c22d057d272e1ca90c683131c040c449b39e5a3cdc2aa8f30802b00544d949c3802a33924dcc0151b5d051e00a8146934f0054a06499f802a50ba2b7c0150add265600a949a932300549cb498d802a52f24c1c015245125f600a8d6a92730054a1d4829802a4a0a3cdc01519cd1a0600a8d428cf3005467144d1802a27a2208c01527c10a0600a93da838b005487e41c3802a488a05dc01522e5015e00a868080470054011401f80ae495200dc04501d100564c181c30176071400f8015003601f44e18e7081770a0405d84d08503005400d8983003e01f45d040bb9306007c33c80bb07861044a6992690501104600f8411172113464c184d1059a26523b4c1651e491c1e0b281691cb119fe31c84648ce716b48b5421b9cda086c7e4820d1d65086e10d820f1cf50926381824886bf45dc840906a849314142ff893883933e0c74a820d1f75071e1eb936a831318246c04021877a4e5438391f6803f109400f89911059007e2128991104a00843f483fb003e10944c8908d0491007e01083fb0fd2197421289910cf219cc00a81c7003619fc0e4801f049205e40d494871a4a1e6c0c4835f143a278c5068ecb145e421464c8c53145a16ac788435f9322109412487e9039219e401083fb0ce619fc0bc8d250312071c00f801b002a521c3cd81a906be27d44ee89f11d96153c4fd89fc86bf10941608703132a25f41ed898c84931da44ca4021884a264441282c113224084010835f20fa09244dc4577a0d604dc6b242498ed241d44f083b3080e2334467907f210609242e186090c0a15dc4cf8ca9134d15de2bb87f3133e1be405c8f988aef15dc8bb89e684930ecc20388cf21061da46c090b10df21de47cc818701723844652824886bf4084212873513a60f3c0dc4021884a0d7c01081b886bf10948108179079e0d7c0108991105100864a4802086bf1fa41fb90c4804340844c88021035641d40d489cb143a277c5024021838a006c01081c91bbe0fdc1af4ddf9322377c4c8876920f942360bc83cf218941f62128994a0eb06a43b45021884a0b7a1afc35f06ba1f040ac4faf8bfe49dc59d4fa387924b22187c3b3061e46041bf908c9a430ecc69084069f33071c0e183cf04f52636187898c9eb7147c2d8858c937f18e49f64991884a005400d807d132a260c3f382c10cf219cc0e281c305c60b8436d83d10932431420483f907e60fec466897d13224ce44df4d1f87f219f25d0c1c503863d6c68f8ba09f2b4a9ca764f918c3a20027c3c7a92662168c8104f818386008c11991c7263a0812006c051011200327afc2f12779144635085109e970f4ca6e4f1f8026003c0ae433f86960cfc07f46598cb212842df4f1d877a0b4465687f6867b0f6c91f833d26d524a649493e29e374f0c13b428385060002786c1311b413c0e1d9887d20fe420c466891728a6101c3ac864c9dd33c0c0b18e8e9dcf0fdc9484d878586361a68fc2c11a3d09be017826e9a730f8469c4ecb875a357a724c17b1c91366e1ca940a91570b14455469f8d3e366a744c035256109f62d8827c9b7719046dd4e7d87d655925f0c61d2a2d133e1cb8be08127133c049439387264fba704c1c51c1133763878cdc9aa700bc6a94ca7805e329a6b4c02f1ad1355e0178d5686270c4c0c4812a902320443e341ed837a07b2691c3951a4506360bc818c9cdf0f2c9a14d8787b2361a686d49f1a1938d61cf94b89c670e549504e1d876a512a70dc3ad27e5382e1f0944e9bcb0b44a2a4cf5805e33d2158d54f05611066347841899df00bc6774d4787c238d25f0c3a51a8d27ae0c892d0936718fc8aa8de31b5d26b6179877693130f4c2bd8717017234d49228c9a930b500c4664979866e0ddc712492f8bfe2a0a2deccdb0c9513464c281c703920b0426883c329a61be401285bd082a19f22dec3c30582534c4bc85bd05821be40128989035a26cc37c89b9131a26fc1dc85ad125d16f64bc82c1038e070c1e182730172007c2de8423135926260e381c90fd20fc41d4497993720b040e381c3078609cc04e94d30df2363c4bc44d189a2265416589888cfb1f9ca2244d19c1626140e381c3058213440c0867d13d628745f0887912d2425437c9075140b4ffc5024be18c1a071c0e18339170e02748578a0493d70714aaf8be10fd250a233ec7e717c227aa268c4d1130a19f433c81c51bca557c97c8be09bcb382c4c2867d0ce6071c0e182c11bca272a705c98507fe382c0c089eb1c1606041ff87690371382e33e8673038e) (q (ReplayFast.packedGroup 6 0x15421bdc90506f50df61be89ae884f261c21389870bfe287c4cb83b3145a241631389a491e7149c0a58119244113e647984f8884f18ac21348f189b606e22b0c5050c8d109e0ba842908561f842ff889d1232328a1bec987144a04c409d837d139223c44e6856113b217fc312842b084e192c3468917138e240450c95568ac3158440e89da8ac3109c48289d10ac123c61be84db24210df64c38a2514562f7c1be89968d1b17fc6d988d886fb04c45078625084e10a44e08285018e2694346850511e10dee325892311ae10ac214837d25da0e0c1bd840486fb0e141be840497bf28945158ba189b606da5c8c7790af528b621584290b7a0e0c1c292ec945704e450f4a25944a261a4e8d0ed12362742512c427085618942b190ed123628924e8d35b13a128969ad89a494470f4c3108c0113de010c09984470d323d2a50fc1a712fd28663d1947491e323c4278498789b626d2431c11310c524164828383130d24163f1842b084e10a431787a912092676259805691df05541b1453791de14da431c7850a6d136e26d88631339285e8418871213a316c6b148638b5e2694281865d084e1b4432f8862942b18e47ad49d78f2a15ea4dfc45d08be19b400784428ff3182c3fc432b8d860caa4c5c4ff09dd218e81f927d2049136e26d897f131626fc43189d6941f0f744c349d79376206c4e09567119a41e49bb89a49327181c0868cbf233d263e1bb8f52908b235c42293930801261e21584270c5e1ea4921933090c726fc1d984db12fe261c4e083dd131e06a44bd860d10c626a43078d9f135e356c6ca851f2149218e4df85ab10c5263e4df85950b6e218c4d4498789b625fc4c3898b835225ea4c3c4db12fe1fa40bd89bf13ae26a49ff898f1c0a261c4c5852f0e0210b44d0498b87ae0f644c990a11315275e8cf887912d20cea4dfc997035626fa4eac4ff20cd26fe26d897e91971dfc8cd44db89b6206c4e084db1042265c4d2937912ee235ca6d84db1042232c0c889a1130e26240d748cb89b6208425d8637084e10a44d28997145a4ddc397911a89b726ec5d08a2b09b51efe091908489b72e8450a81ad07fe1efc50781751196136c4ea865d137e485c09889d70c7248943d18b9111b528565d0899707b60ecc700865502ea2854214842b1bce197409c8c53119a27044d79469135128564678c5293fb233462947bf8fc205d421584290f7e286450a887d1bce27f43048a170766286e1ed8e0094331efc50783ff035a232c4dfcda10e5e27423dfc65d02ca058c5ef84230cba059409c8131020205d44df8a1f1436288c3df8a18944718e4842851f244a1de44cd87a312961f6a4dfc7e10cba05d4215842907664ff446688cf20f223146f38609135210b45128a23137e4e0250bca19085a285a629c3b327f9283e3f0865d02ea10ac214860d077e231444e886f119a257443e909d231e2e1c3fa917702021de45078a1502724ff450c90851435285699e819707b6287a507c10118a64cf45078e4b1429314e0b2816308462f7e2138ffb090e3a3a5d0cba10c6a26925d0c81f132e18ec32e83b307b6357ca418e01135e26a40988137244a1f044c944db8fc210ac21486050efe136a5c8c7e102ea25bc4fe860d12f528b64d284ff134128ae31a86371455253e38090949197273440f89da918f1c0446548638856209e3bf860523360cea3dfc605085610a43f0877f1fee231a2f4c641263114ee1e091be8a6f14dc2e2853a8a7b1b0c4314319830e380c09642479ba62f7a0ffc3f505d60f2c0bc812319d606a40d383190a7a091c44485231b1202cc05680230f7e019c0ff81a50bd2209a3dfc3f505d622246c483670f7e476c413cccd129e1e5c3c780568f7f0bac16c87be8a7b06a40d383cb05d6048c67582d907ea05e492b91db199a42844a787970f1e015c3df853d104d1efe3df8826940f1a040d2495999d6048c1e592b504b60c824a7c2eb0652096c040453d99da1e6c96b4319929e0c641e582eb024633ac16c81a7035205e45728a750b5a256448c891b114220fc29e8a0706521de49d94a07844602740e5825b151a0ef41254959834e253c18c81a915ca17fc1e585ad05d6048c67582d902f24e143258ae30c5228b49648ae8929f05e41e5812319d606a417582d9034e14f44a783cb024633ac0d483190812233c450908307660bac16c81a7012228b458b876f0b462c7c4ac83290ef21e5c3c78a070fea1e8c3048ced15fe1bcc3cd80b904712566111809d0396096c1258a98929f05e41e5812319d606a418c8409119e228484188d511fa0ecc17582d9013a069c1fa85ff1b564e143bc93750652072c677822304b628b41258a96863306a41e582eb024633ac16c8b1d129e0c6404e8a830b5a256455882c70812376c46688cf11a241e445288a1107e2e845c880c7050a24c4590909916312e860d48b1d024634d458084fd16152e4616383d9153651dc112824b051e072c1078329145f1de43ef495987960bac0918ceb05b20c6454181a9163a253c29181791616256434080b3016a2a6c58082cd09fa376a4acc3f5050a24c40d28b21163217a43b790a1059a2a6a4a7cceb129e00fc414424785d6048c1e58ceb129e20a401e83290166068416c81a70352186c0bc88890a7a088c12f823925ae1bd41238958929f33ac1e582eb0246) (ReplayFast.packedGroup 6 0x249454b8b070816141448c891d124627ec438893d11ae1be419c809d14fe1c9c50e8ae28e4f37cc6678aac883713f439b94d8882f141439794d8861f0f04175836922c90bfe282953e81ab105c58b862b0836035418782ff082e2c5c40e898915fa24fc49188d715c6102406a830f103a1c9a20bc2ff083626ac06a42ff861e035440d82fe861f300458c841b01aa0c3c58b841713572f7c0d68ae2882f29244dd8ae3160e0f6c20d89cf0332065c02883bf047626ac0648297082d273e1df8e2c9377207c06a430f96320c3c524817913762ab42ff841b01aa1fa42d68cbb2a522464569908321422364560430f88362c642ff823b13560c3c57183db1e0641b40cc8b0700a217fc20580c9052e2462187c3bf13762ab42ff841b07860b5c86889192a921934504830f15f90a5e4389083052d26ee583883987ca1414067953c8837106c58c80d5139e287a20dcc01152e26ec57183af07b620e4168923f0e064dac46786050c12420c5878afd0fe61de46f28ac1079633ac091835f0872106c56949cf93d626ee06a881d107206b458b862b152e249658c8703077a24942828b06907330044dd8ae307b620e45248a9701aa26ac91f88cd20fe06640cb89cf13c6287e40d8b1693c70dec1ed923f119e21c4168943713c62d8ca8480ed014200324e7ca9711562c1a4ddc839103a035241cca49152e2c6441c8ae310bf18341ed936a90732a5c58c8a4901aa20e440f8b169073244c4b388fd0c1a102c583430f8a16326206acb1b01aa2ab483d8b06852f0dec1df860d213a061465280ed005a4c9209ac3c105d6222c4e040d5963603541878135052e316c393430f9636035458c8839152e217c14b830f158206b458b85ff1375217e14b82d115c6339450f483996322c6c06a8297058220e456083b90e4e08b41f68d9912ba329457e8a25035a17fc58b483990be1c9a14bc2970e4f1c9c571430f95c60b3453f429794920a5c58c882105ff32fc58b4297852e04d654b82cf14fd035658d863707d204d4560883902f2273c57183ad080e233446788d320fe41e445088b111364cf48cc8809101604c406387a30e4a0c3c58c862107a61eac56990c914fe07a417f80d5152d0bfe0e6821f0fa24ec497d82fe939f20e409a8b1b139e339c62dc82118b62c5a673c42515822a5c53f86d30846338ea9685b91fa5316e1f68637045a0b5c6f78d9915fa245c49f49cf9072287c09a8b19139e2c6a512c3ed045a0b5c66a8d990df248ba4e7c5ff158226ee46c9083144920e609a8ac1163629241db8ce7197e2c5c5248b1b1072208458c4839852e338a09acb1b0c6e0fa44e78179079604d458b861510722c643f382d515a60fcc17590a124ae0ea454b8223046606b45718409075e2334467940725ba380483c88a1018e1c9409888090f4643240fd81f9131a0a044be86f90652072c9b948398c6e0fa40d68ae310720ecc99388cd119e2b4c83f907921060fcc175933d101204c43d1836703f2520c5878ceb0a4602bc62d4135939e2c6c0c88645036e217c2d6813505aa26ec56985fb05d64ad45874ce590be2a5c42a895d210641fc4e08e3115a5273e58d8a49139e2a5c1dd8cbf162e339458c882119cf2b8c8398b0699cb273c671ca971226257483c9379160d26ee1f487a704a6123c4dd8ad2997f064495f4c9995e210b458749cf94fe217c57183b1139e2c1a42fc2d7007604d61b4813481ab1f9c06a872785a629fa09ac2d515a5035663a8aad045a18dc3f183db02ea08eca03835f08122b4c46690a107e641fc83c8ac107524cf44059377075a0b9409a872701d6023406a885f04552f7e5ef881b16312f7e5ef8ac107660f6ca4193fd161e233c654908318b7329457e4bdf87664ff446688cf20fe22c48418bde980318d45834bdf879e0ee43c088d92302182437c8afd017234d40808b0706063bec0e58aad045a09ea187cac115c61e041dc8a7f17be18343048a4915fa0b4c9d28a97017234d41e7810108120c3c46786f91162326c0e5830297bf23644b488d714392e860d48a4894570e5c44f4a2595824ffc52488cf1232509c65d8ae3143f06b458b49c190fa25bc46d933d13771e8c0989556930f06ac58b49058da2140c32848f18d86287a215c4b3096a10a64dc89c886f70dec214818111e110a651589c11376261c1bd8601085610a43f08173120a4bb24e0c81d144a2702516c7c12aad28ae2d68986944b261c314837b0c0210ac21487e302e616b49764a1f88ca456450cc0690509283e1198828928b25148c849db85e61e6a3dcc3f70f7220624ecc5251a81274617393ac938f33b428f8643050a271c2c649cd8fa61fd24dac3db29050dee1bd8986935302744d2c10113dd268632084110349265e118822f1c7925fe35b80b592f61b6a057c0af016a008a4bdc6910d1e3d2a26dc7031e390dee2d6837b130e25ec26d81a712fe2694282951d26f1136e1bd880309b620aa29bc9af26764694675437b89b60dec4da4427875a1e1429b840486fb27bc31092471e950dee1bd85fb13520dec2fe89a106fa147c4bd837b0bf2109c4dd899707a61f9c0bc8d7d17c2270431f85f7096a12cc4dc8ba1139318fc28f83fd082233b40d2945b138f164c2d984ea86f725ec21389bb06f6265e40e89c086f70dec4cb49af8c42147c3ca81230b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f488e50b1836210544d048a9915209da58cc3ed0786131c9a78b1921ae435492b91b696330fb4116926d098e006458c50af9e163a840b18f3e84273a0473a82131d4509e613c869b04e542a62f794330751026e0118beb013542962ff85fd1861427e173810b060142360a582f6a10f1424aa150819b622ba2674cce9141141f62828adea0ef00e42545075879242a2838d34b018941b60aa814d1ad5419e1eb83d91541419658184fd1619408636186b70951343621f869d1a193fde4078ff69e2b147c2c4806d244931766498f1518b9405e30e898c96bb16945ae4ff799ba26e2278c627095a13f42784fbf8f3600527dbc7c106c53e8655c85011579347e1168d1e9f3300f48e74f8f956e2b8451f942315cd3c6e05b8f1a9eb700e48a84f1d87660ec45264f03962a550c5554e7b8ee624aa736c17d248115262a494929ad735ac058802288c7118c523810b157d38c6282850915f13736315862714c136ae5518efb15bd24ae3f4822d1b9920461ed95128d633a347d982111f9d152632281b70c8a548473686b10a9214dc41645498f7a1edc3e083cf0c7e05e43f4851f0c3617dc48a86451b5620b41b682850a9238c428a892b0b66204429e85ad1dd23cc2495c11d24a63c02358d52107fa39b40bc87e90c7e147c30d85f7122a0f3c4e489c719da007411780ad096a054c1d48ceb06da104c72c8e7b0b664a5435885ad202e24ac80c4e7b8c8a145408e917f26f939b63228e6d131220b2736ca2329a9396633686710cde0bdc8be4e418c5643fa275cced09d60a1271bcea31d4e1d247524e3187fa18fc0ce80971c22271c25c8783275636226b2cd65140d38b608091b505093846378943c9c0705540a680229c030ff431f87830f8224c40a9828b8516374a6f3c2f70cee48f26f2cab120f62c2a59dca631676295a6efcb0b157a1e1c5824dd385d60d9a38ac7150e1e015a6b5cd6b004536ce2ff85fb16250bee17d84de8a6b1dfc29a4daf805e3e826b2c0ad1ac9281e1fc8a068f0f044c3c34dab879e05e40a58151033e06742089461238e02b48704da997fa17da4a3c2bd01c6251a6cad3e519b936060a8819d082235ae8e391ca8a9315ec3f38d350c3e19040bc851f122a15242fb84b5096610440e280bb08b617a26b2c0b30821351601a89ee9a8704b401180ad13dd251e4a3812c9a8300742938e3c97d702b45f54d3385e219f268bc4b90cf619d43e3433383d60cca67dd35927824ae2673c5ff0c4e1ccc32395232175339687a9268898b02742624ccf80d2008a15ec019001e04b20f0c2bd03c23d2a64bc5ad192d32fe3979066996f345c8cf4bdb87a615ec05c8bda993343240fd8d2498b7182ca234c0f83f24322600c0f90569109e2d58113084d2fae059802297bf0a14988882897a7044c0b54bc18f0a044c5e04bc98e6647d25d0c7130e1a015a5b1c7850226515a58dc733025d2c6686b82f6962f2f4c3d58bea961f3e3c4b84b078bfe1934878939495fb21c483b4af184aa09841d4457787b615da571c60528a52b4e60788ce95831fac8a24aad87f61fa41168d3501720f3c0bc85df04f619c468a8a97808207922efc179079e02e469a83a92a8a09ea1bdc65d0bbd00361bd800c8efb0dec3be41ed86f607b241dc37b107520be1bd882e924f0dec493466b86f619aa418c37b106120d61bd883494ff096c1944a658b5e292636887dc944b0fe40d24a1f85e21a02260c09d098127ee33c8cec84930ef412449cfa88216fe21685bf0bbd26ae1dc9548930f434448c413586d204d249fc5ff210e32ea443c5ad0bfe20f2440c5ab0efe390482848579f6e43d493947278da61d9236ac6d327124ec2328d55729ee39f220bc6350e66033c77d8881025d08aea26917681ab1c9c328881b01aa299439386d515c60ff43f484170b9e17342e1817b16320ecc42b8a49110e08ac54b488796321b5457184170b86136a42bc0d514ca06a4328450b8a16433a393cb1b082e18cc58346d581aa29940d58651882e2c5c3138b068a5f0f0c96483690cf207646a24417882e2c5c297865110362c6a328c0d514ca105c58b8ba101aa299420b8b1703562b8c1d892dd0e5e2c1a297c0d514ca105c58b8ba116321f8406a8a6502f605cc30683bf0e4e2b8c7028a97127e2c6c3f483fd04572c1c3288aad27fe2b04850909f15a60b94ab483d7119a233c297950501d621c438086fb011608ac84e8857005a02aa328c60d07b20b2c67d8d81119e234c3808871127a2bf44438b0f085a29fc57885030daa194249fc3dd160e36a499b472781aa29944c384178e4e273c20b89ab152e2b8c4c48afd127e248c46b8a1d14fd249628282cb1bb503e607c892493571c9c57189ab11aa23f49ad8b0693d716b42de49e387ba0ebc6d882c320e1273e58c872715c60ecc2ff841713762c3c65b83b301aa299448c89232106235c46c8e25158207fc569483d907a2362393c727082d26ee82d90f114111c9e06a81a714c9105e06a8a6502f62924a1b87270fce105c40e8ae307622c1c20585051246235cab48ad313562a5c4dd8aad214224b456049bb85960f648b649ab85a2102220bd43714922c6c583840b0e5e105c2828919123a2f245718871127a0dd41f38185155a027453f86d30eba1d8c37c82cf1be62a5a492c06b02b91c9ea1b8a491632) (ReplayFast.packedGroup 6 0x3c0226cc42302f60f0c49585150c82203c4e3914522750506012814125a910662a480df05ae279c2a480df05ae08b44d7943113a219140d88e310a92037c4e889af103a10643f383ed045a0f0c0bc8147158203848a48d43084623bc0328e3d174110666e685ad05ae08b420c8b3b1bde38c4a6784d8935f27446e685ad0a92037c1f682d7045a0f0c32288231bbe18fc2828e4102f224ac7c08645104615241e180df05ae16b44e88dcd1bbe14147208179125646ac31f83ed045a42a44d780c7098e4d3c407945f254e164a4e8c5ad0a92037c1f682d7045a0f0c322817b1f3220740d38419158250c48b54419a86e2744314864b122e246483c887108324f7455a8ad127e228f27ccc5ad05ae0f0c6ef86270a0a069c720cdb30c96246443884631f5e43448f04afd9f3237ca26cc4d915f926be6d9864f1232420c4d78e4106ea0f843fa8ad69ef728e483d8a449e132acc53580cf16191e1e84187869c532ac49df8a9e9ab3295c9df8a6899f729aca948ad894e345cc53849d1962a2b1c52789d115b12cee5358b15158e468c56c4afd8f4e2962516c737157926be59d8a6892db1c8c231812b23563c2220ccb05159e29144e88abc882b35cc55941dba382000206fc5490c8a109421180df03b61064411841512da4b9c2d989af085a14524d7d1810866497a4b6c4250c8a208c20a84230dc2020c2d68b2f23aa44bc2a2857a83b7037c2a48423084a19140ed8823082a25b40418bdd0b6600e403e92b108ae42ec2c789af16ae25fc28a8e3124324c7c8f1496d8a92108c21291330dc210b434fc64523fd105634f919d16ae50dc8fb41db81be152420a8423084a18fc40e896d03b618fc37090f508661b6a4b6c3c314de29ec541892f081620e448c8a512106069c9df8a3514e21e1e9948afc8d3f29bc53c8a850bfa421a0edd13301061a7c2d9915681bf19144538549082a10943c381db0832208c3f391dd145a037c5ee896c945b24c489b8e2888330f0c31f8cfb0f061f043608d75040a35643a09557001e44720edc787242216b42a4841508461094322841917ba28b441191dd0c82076c0d2805f1ef64bf438b92191c62129c8024a2d88321e1c90885ad0a92105421184250c7e1a7c22b805f093a1914516917f0a2928b62a48423200a45fc718469fa5fa4a4c8d4921888331e1c9088645114e152420a8423084a1a7c8998419104647740ed86b11c6215ec516869101be1b6c24d919a945b19143c384190a9210942119211104647743209133082a06940a8849b1459477632281b116ae38c4a6791d896af34d405c9174945b48443c38549084a108c2d690e50c8a106441184152236076c3588e31008a35aa20cc549082a108c212863f103a44cc87a86db0d2a106434891ab16ad1e1e2d6854914de29f42fd91dd103a2a0c8e88787146a29c40d38a5107ca54a41298a73026228b2908c5ad0c8a152421184250dc2020c2e091d514ee1b4480851ff8a2a38c435851f794de550c54251dd94de2a14a778e2b8e6238aa8ecd1dd2a8647628facbeb030e4ef27d7ca3b149a3ebc52351e1aa1e2b126accd590e81477652a8aa913462aca8eccb0d14d6105c58146d992f61b6287fc22d03f643fc1a25169a2d2163a8ebd19b0db5473e31392f2a38352ec8e746978d2e0ca276ccfa723823f6a76aced51dbe083c76c51cf9f4e083c7f14d59846235628dbc3eb158145b631f880f0b253e6605b83ed045a0f0c4538f990362287c1d440038d6a000c8f148ef8a92191411683c307da2b048b581b110461f9c0a3867d05e2145416b84231be6122c477818723920d548c28f00828f0b5c9a781f9028d45ae21181a71262054c13a916d1c7b07ec8b5449189224cda13ac2d7045a0f0c13a47fd8ffa1c3471e4f818f061f0456082f10f3609e4477c4231b2206c45f581f911dd364649881531b030acc1b149f785ae131c0c689f682831be40a044a183f24d3a100c7e91b21076e28a857b0e2e1f9c20a8423084a446c0ed893102a647345ee82012856019c9728b2f1f0250c2100c363252e44ca0edc415223614544538423084a076c06f8bdd277244cc250928f252e163a0edc1a70846109485d8f9902a236047bd82770402076c89981d727b21b6a8d4d0f5235146d687a86db0d2a43928d7cbe90f4e2f424b6c42328564b944b651a98db61a3ca00519b88aa1adc2c75181a266308c254517f8b1e10bc7fb517d935e288a8bac7170af6491413b50eb8c7e1e0a7c2d26509513dee7bd92a32561037e0ce80de92db108c21293c3165d037e06f83c312da3e14032853b21d647749954e29926238a44d05173a77e53c459b516d9742208a8b5c7c306c545a629287c6a2cb00e403f915780be018c98c51458a3e518493e8588a24b1eec02b49ad8a4a26b2858d1d90b153e6605b8f988e9b1d348214fa997d6061c7afc14d1ebd3e6605880b9216126b63dd89ac84eb37cc7cc8274848f091c7b68fa9041e3fa288ec66f03c9446e00e801301c62682882c3a921521dcc2c650ff8fd61c541c950e1a1c212a287ec0011d1a08347d950e593ba3ed2870c0392a01433e16b822d07864cac6f950cd8cda4b6a863c5f12151413e0ce81b09fcb413c7f249f787da08b41e18df304f227dc38c504fa18a41243a8904ea18b1d343ab904aa17706c420a9208a16b)) (q (ReplayFast.packedGroup 6 0x21d64f38875128a2cbc55849e790ea000c5434875817e25144f380030e3e02a400380030bfa13145978b2110ea0b14a6b85ad149a529c48c8725210643ac56b9529034e51fa597d51b2729131600185fd15362a74a6b891911d6420c8c4894f277e1dfc51b8a89152a147c30d8ceb098a080258cc64f123221c458c49219516248456b4b19970224845264afd8c4e18a45d84385916a41fc0ba84ad09de11242c4858f0a3604c44628385032d27464e884b894e31b046ba49f7a16216224a2ce311289278e5228b811525277e5278a9d0b5a38ea4d3ca4f014a2a724a2c9a70bfa476405f89a70006069c4ef85ad0006193c48b8919116a21c44f389e30e5e17f4a7d89f7128a2aa24fbc0c712622a824f3c5fd2a85277e4ef8a4f10ea2a724f1cb4317022fc24efcc3716922f1c5fb49d18dea0ea24d7d52918bd269e40e80be8137471c04d42d9879a0b624acc55913bd251e2fe925c8d3f108c34f494589fa473a477c75921890ede1db909e863b0c746d745978b2e373a17fc62705fd218e2d58862909f0e744ac453b87d614ea426c3af24150d461a8945e8f07000c06a403b85ae00ea2f0c3e30bc10a261ef82888d3f109459746738b3e21321c9c39319e119261e489a685230f641ee8ab283c317fc93540d380062a4205fd2d1052202fc0f080030c92034c3398c8719a63222069c6490d3e30b464383d92906034c641469f8006189ca55947713d60dd41ec83d71862307c4dd8773185d19ce553894520c902fe1488af903c2000c324862729222a9c54883d9128a0ebc8328673017e50da148c50903c10a3e14884e7051d192611b81e08a9316b49a9441b81da00320f0d2d10c92078420d869f0a9230cc61883dd0f0515261ec85490f06321a2a4c6270a92213c32685ff1816278c647484f922e248c83c88d71b621c84606469f883619240f0869f1862429461686270c9a2464491908311ae391c60f877329491a7e20d864903c215241ec869f0f070ecc46f469f909e302a20dc64903c2152434f841b0f062fc461b8c350c522c1a3c1c5fd0c4e497449188d70f060ecc583941d17ed1e0e61e8bf507ba0ebc46f441b8bfa106c3c189d10c9a18a45864783992a1e0c609469f8a92078432488ef155217f4313925d122e248c45a88d70d3e26bc5838946935f2fd461283af1c4923be2a481e10c9223bc4d789d10c9e169c0698b0493a324648419395152526be4278c1291df51dc477495f87921e1a4a3ce4717d923be1ec85fd0c4e336c92e48df8b5a51f2324c64903c2152446f8aa711de2be44a2c9e3152123be4278c0c91bf237c55481e10c92237c55985fd0c4e497449188d707ba48fc2a48a8691bf17f42a4864903c2106c46f86290c9a248c46b87211525237e60a884f8586376a20dc5fd0c4e106c92e892311ae1c8454e4783875e0b0ca714649817e524a251c30d04f5078625181e118ce16b4638864f1232420c9ca854918090786251948b0c4e07846138c6d0c9a245c48c9079210636c4637854901a6300ca858c6883c3189c251948b0c92497448b9079000642040f0464989461922069c77301a51926a4586270b5a192448b88b501a61a7e320878312621c9434f44a395ba17f4a498549017e191407385150946213c61444a395460b7c39988891fcd02fe1e9864102f6000c06987830ee624c48e684a3017e4b244a389ee909f550c6394721875e257a34fc0c7239d161e2d686292ab9034e71880d30006031c2c38add15be2a345518ac90bfa189c1ef864d122e22944448bc88b0f22246ed44b795521cc458641e1985630a45f781e1184d08de56e84fd15bd07863138b0681b312dc11b40d38006191416f851529264b448ed882b105a0b6c14288891c621a7c06980332561034e2a98179050a18842c384671db223944278fa703223a04069800101b200f48be81e081b327bc06c8721128a3d2a34fc00311120b7c32285ad0d3e3f8429b85c08b0f190422a857f0b0e17dc67686f10e81036676e8fe71d863f6c7d38ed900aa0224276828d01b2237a3fec97d13dd1b6698186da83cf079c020803d13dd00ce0198d448d3f0db44448fce89b343d436c44198f5628f206fc63f0f061f046c040038a92037c16b89e7083219144d788230c321f9c2a480df09b21ff41f682d7045a0f0c21188a703622b046f785151c6223bc3fd8ba103f638f4aaf869f000526be26c863f0f06152432280df08321ff428f89ae938f16cc91249af8fd206c448a818d219d1ff61f6822d078605ec0d38ac10ee6208c8b587e70e2e2bf23b9c1530f82271a26cc77309b210642a480df0c8a06c448a80b9219d1dce2a480df09b2191420c877310461f9c1f682d7045a0f0c45383a90ffa452417b867721ae34aa3fec2d716311dce40e863f0fd2147c1e188a7036224ac30d89f70402452470887732571136620c854901be0b5c116864509b21ff4a1888228ffb0fb416b822d1baa1ff44e3815112c249b23fec22d101e34aa26cc5490c8210640d3817b0a3e037c1f682d70786191426c88230fce18642fb869f098e036c3fe82748d3f435c70885711ad913662a4881d01be08b416b8dd51c62191420c81a707da108c26c85950b66193c48c90831a56020c538880f0d3e271c0a8923c89b3145426c842302f60f0c49584c7257225849d585e90a7a) (q (ReplayFast.packedGroup 6 0xe0c2fe80bf17de30bc06a86250b3e192c48b891b116a456c5518ab7061e296c2cf86250d1a2b9c56f8733025e031c1428131029226960a7816b17d62692617c3830bfa069c05f80d50b3e1894325891921062074615cd59061e38a25f7c3830bfa02fc06a86250b3e192c48c8871178e28fc5c38ab6978f20742fe86250b3e192c48c908310e22f1c51d894f15892f1e9f1868d14992c1e3c29450941f246c41f891d127a1b4c6658de128f5263e1eb898f1c4928161198c0c8983186c260818e8b7b167c2de49e3875a2b1a490ca1d15090c961ce838f06491ab65078ccc87070e0ca904647a16a04b2262c72f15bd0e0e1c184c489fb04e40b644c5898a2a7405f80d50b3e18942fe90650c8e1c1448e893d185513162fe80bf09fa03542cf90651242131459087e70d5913162fe868d27422b1c58a81ff098924860d38cfa8d5b18942cf864b122e41fc0d38a6b061e065455980c7028d13f62fe80bf149e03546d3891910e2420c5c08a9d129e2c8452780bf01aa369c48d883f22b6245c45b859f09fa2b6409d87af027e05b4a3d8215150913f605f80d5149e369c48c8871170e2b1c83283c3123620fc48e893d0b3e0da45f882eb156647dc3698bef28f61f7c37c87a30ef24cecaab9071140913162cf8a6b19f60c3c5f88ab2870713f40d380bf0bfa03542cf84c50c52192c48b9079116a2464284838314c114ce3d9937a89fb248435689cd0b3e18a42fe864b123221c429984fd13c514ce4e686ad257e17f4314859f0c96245c83c87cd123222d45e38871078e1f9c2cf862923422e045448a8b06d20bac6668533152a1e5499d83230dde444a299c8f90b3e17f428e810d0a65248635689cd0b3e18a42fe864b1232420c4908b0718e628da583c871097a2e0454d4921939a17f4314859f0c96245c83c87cd0d5a17f4325891910e2248458c8c33146e33cc54d46ad8a12273466c86290b3e17f4323891720f21f3445a89190d5a2c1c1c18ace960f18a42cf85fd0c8e245c45a907912322fc458391a1178f0e0c5224b0787062af2356c6290b3e191c48b90790f9a24644388bc7160e4684aa18a9f06d21ab48c781831e0604043ca8a04978f550c55049f193e229344d58a3a960f550c51c49f1a342434456249cd817e0352356c375266119662cf941885fb0ed416781cd0cb2093404e838705f91966167956e8ab70b243698fcf1fa219647e943838fc612b439790cb266e13bc2ad8383113913161f49298861f0f9494c40df87660f7435689f12366233c83c9083139a539a069c72f1b4102fe64384c5017e38c42d6864f1246235c56680d31c4902fe6178641190e2f1c18784c5017e24c40a98c8f01be2c0c58380d3875e034a583c3dd160e507446f88cd20f2539c3d18af9299e14044e38aea991f0c3ca6a4c8987b63412643c30f098a2b72637c6d1200d30be322830f036d2f1ea49830f898a2f1c61781a7098a02fc61785ad0c52200c5219437061e24b4a658b0115761f9c61b4c2f898a30bc5e3cb0315f22f1c40e8b00985f131452f83e9098a38c4a6b891720f22cfe99b8af8965b32ec4efd0f110a926a608087951c95251e5c38aba84a31c141688250898b38c4262894705a2376a4a3cb3f190e251c26240df833a0f4c0bd90eb01be0abc9648372928f000c2fe8a930c4e251c2d68ddb1232246c475883f17ee4d92262c9df098a02fc6378b3f190e20746178ac913520a1406d80dd15be1c14a6b8919116223ac5db809d13de1ff40e28ab7165a2b824d4c13115be1c14a6b85ad1232246c475915b176e26a40b54c2f903a30ba643cb3f098a191491b4b3f800619144ef81b9103a191428a871f167e16b4327891910e2420c641cb8118e74e545264b3f98e62cfc380953498e72a4c31389471232420c638c94f153531be1fc89310f8243ac0a982b31b22374c96249df93be31b61ff952098cf146c4624c5f875e0eb454449df9c62277c2628c3d834e54824efccd9098a17f405f8c3d000617f44ef86290c9a246448e8871127a2e043828727146930f63f38003151a2a74314864d122e246483c8871186630dc54593dd152530de0bd893102a630d629d82ab1c7d2cb61da82e70226504a2c3c587165930ce51b8b87151130be0018a8c980b1bb438e4b078c520f744f54251875e51cc1c08250898b13146028645036e000c28494d71232420c40e947e898b14246028645036e18ac2fe864d123a24f42628705160e2074616c727150513164018003103a1c7c05480070989307e1ee923e980b301460f891d127a000c52987050a121c9c5284a2f8da61be45174c1f8c8a06dc7188917123a24f40018c1f153a1c14615c7271509307e83f862b22ee41e405f8c1f18534de45674c1f88461094a014c13a9e62b9a606c3f3237d302e94f8036980b1424a6b42fd85fa27ba5fbc6f90eae28be5178f4a97eb4f745b44727859e1c9a5f8c3690075092639982c504912fbe1648726969339b40114b438c52387c4024875826e3462128cb81014a094205fc875154e02fc43a8b490c0252ac521881d034e2c0c5a18a5e861f16b45818a430c52532c9ff864b061e2aea5a4c0bf10ea2fbc718954316912fbe43a8af9178f0bfc0694b49960220745814b43a0f62be259dc2c919cd2cbe398854893cf1cdc2a448759c6221d24a2c1a714d5) (ReplayFast.packedGroup 6 0xb445484b078b3e2c1c5adc8d511fa38c43274b0788122c1c1658c1c96b320340d98adc963317fca294b07aa260f645534947836602fc06a8b010d1a2aea406c747034e08da3a3d2d1176e20740d98a5f03662edc11b8747139a251c4068b01165a2a42406c52f17e21de44064947a9564e12406c917123241fc841866106ea0f9485287f518611d1e9688b3d046e2edc0d980bf0e8e20344a380bf03662edc11b880d0e8e2c1c5c78c2d17352c1e9c2891720fe06cca7c8adc901b1d1c6468c6b175631242ff83db2a26235447e8c328e8f0354a5593851232420c48b907f0fd2203494c830f032a0dd40638b010fee1a343a381471839251e2ff948f29163b2c625480d96322e3a11bcbb7036602fc40692bf128e290c30080d50c4a369c48c892310e2235c11b83b120de467c080827113d60f6450e82d1177e0bac3f48e49160d08de48c88710c0220743f483cd199a0bac11b8c03077654e40c18c6902024cec3ca86ef1bd21c7211bc81d05d6190c1fb87e91c92309c5eb8237141d251e0d980bf148618045ac9385123221c44a34b59989224b43138c84967b20745db428b85d6075c1e4828a901b2034a4942718b5a09c2406d4af176e0fdc3f481b3017e03549c2891911f2420c95f817b101a0f041758ccd18e22d6c42a8b3d0a121b646c4822f0ef204048568b59024a1e5c41486792aad31c61e082eb06d2222c580480da95e02fc0d980d5270a24644388947101930ce2058c84985f0f94a2c4bb7976e06cc58145338b3e18a41f187b30a6617142474c2d9d96297a5dbd521139a2edc0d3943703664e1448b90790f52432c57c4c2b8c322f1e3ca9356976f27340d9921714bd2eb6212910c96970f843d786688a671f3409d853296331a345d649a58b5a20f24c7c233004520365ad868d169510061d684008bfb25f40c744f1a2b6196221ac88312ea20321c1c829140d06ce1c181b3134a2f1c58c8e31017e03544c79271123620fc8ad891911d6245c45a859f0c4a191428a864307fe17f46ed888917ee0b445498bb7095a02744f78101086a05ac2dd84f11bee37ec976498fa4e2248c46b8917116e30ac4c78a1d14e530ae938892311ae2f4c6ed8bef859628745374bd387fa0f4c0bc87e9045a42845608409058237545d093991e952f2e95e897c978f06cc1ff94d496334bc40d94b0787a20bac0eb83290f2a2f2a4f8cb87158926ae1e48ccc934b547c0d9416182c21d043608e7c8167004400780b30ff91b661e181d70abb0da497445098786075c1b492488983108c01d41b3836617f405f84c101aa18942cf864b123a24f454685090e0a1c9c53a44f18262157414280c709e10b66175812305b233aa260c1b30706130440e81a7139a167c31285fd0c9624648418509163231c451b44c1870606cc4e6881d0981156e09d813914b113062fe859f0c4a192c48c908328fe17f42cf86250c96247449e891921064a641ba80a90fee14246168a9a886b0404090811b02d604c450341b38bfa02fc0d9855b079210d436c80d5159218942cf864b122e246448d890111d6456c284813b0f5e35349c7856502022b842e884c086670f7c19946d98366156c21a949289af3ecc10a9006886b0e0c05f86d9034e17f406a859f0c4a192c48e893d123223ac48b907f02f20fc41e487e90c8a14244d294b1045a360c16b803b19de0e4c71c82730df210d404e84d70e4a2edc000875d294e086453d49a58b3e1894325891b107e0c3c52c87af28f61b4c52846d987060fc41e487e90bfa02fc32280d50c4a167c325891921064afc0bd86d9045a0b5c01d8dd51c9233bc1c98d1504e614547188e33259a2e8470689ab247a076a36cc383103a02fc1c192bf0bfa03542cf86250c96246c8ad89192106109406a89a502760b6c32183f1135605ac0b6810100e6108c89990f50db126ae541894f1469269651e894f15ad156e0d985fd017e156c4d283cf01aa18942cf864b1232246c475915b15922adc09d8bd302d62b84080823715be12b426049a581aa28fc4948ab68ab706cc1c1855b139a269440e81a70bfa18942cf864b1232420c4d58a57284a29a24d5c59f0c4a17f494c952906ea552456b49a5939a167c31282d707860e0c718881d0bfa192c4f889188ab70e0c05f8bc7103a03542fe81a70b3e18943258919210630aa0d9c3830fd219144d282eb0ab62fc48508e4902f206ca2adc38307ee17f405f855b01aa18942cf864b15460c3c52d864314ea1424507428ba10621c471041d78fd20f24666822f07ee0bac0bd8d8903b2075c33c882919da0a2c142455b934a0e0c4e6855b0a5e1de40d3881d0bfa167c312864b1232420c4d5927914d114be1fb87e907920bac0bc83a9045e36241b48f970a5e52dcaab806b2281156e1c189a5139a20741c183c906d217f42cf86250c96246417587e913562c1c666855b04aa0c8c09983208ab70da42cf80bf17de28e4284855b14692fbe2fe859f0c4a192c48c83c9017e1e1c55885090ab62a0a583d4c5146526ae31285fd25320c3c1ba9549156126961c185fd017e30bc5f78179079e24ac1788c33139a18942cf864b1232246c47c915b156e4b4432189ab15ce2c1c5708915140e04c44d24c338fd2051c06a80c70c4a167c3258917123241fc8418195034e20746ac4bc7870602fc5e380d4985f)))) (q (q (ReplayFast.packedGroup 6 0xa4c665876309ea016c36786d1167a12c48b788dd07be24cc5e4870886670e1c19945cf8a3a140609d87af0ac90cbe39085cf103a108c212832f0b5a069c1e0864307fa1e0c31294370c9614045858a830a0a283a280c7830c4a50dc32589190f0e29145838a3488a7293451b824914890cbe0d9881d11921e8c2118425101e0cbc4f582c5059229b2197c1a7286e0f0432187e902f60cbc1758e01189614ec6b780d526de4e1422981310a010cbe58c82c5065e2d345974bffa22a498a4f5c645085a04744f54b4d8e663f5a597cb0b23a22c12197c225149a291c1978a3c919320743f4817b19da108c21286f305b6232258cca37152a474454d48c98c860ff446489e714f629b417f8a828de70584379853a93d7145c7e749e7a266486467e92fc919343d494d4453922e2464480908308a6291c54a89131625173e39080910c860ff456f85ad0a0a193c5078a74865f0ef41ef87e1137635fc82d85cf0f4625744b488c919da22941978c9e92471ebc56c44d18b3a1342390c7212a42248c1f38c3d286e2cba492ca4d10aa28da491c1a7149d17ce2f9921a91ab35cc5ff47218e42180446a83e713cd235630087330a0a102c48e893d19962a12390cb0d0b5a0f9c30084b726a510a621d8439085117360868c388b7b4cec28f81d4845f052429141e1845e472a048c091153e07841ff8645036616f44c481b88b7b02441ff88891bb60a2e2828aa883c3024455881e1000603543128cd315660ecc2ff85bd270a26ec5508919155607fc1458a3883c302445588a87076617fc2d68aa90c4e26ec13881e119462aac833891903fe21c48418a3927222c62280d263050902460488925157910ae3c18a8881bf19041e987e702f635f48988be1085502562ff86011699024604a83ff01be0ffc444951f0b5a31b404880d50c4a09c42fd8501267607fc67586f9013a361c4918a8a81230ffc44483cd0a6e02442fd8501960a14146ed4091817e190c1fe86210fce0f640bd82710b9217342e7862715262c141d782250e422334467809111a113463d4848e81bf547c4c481b2812303ac47c915b05ca0ea46948091047219d426887790a610256a8f80950006035431281b3195236cc1658270812b51dc28083d9012a0b0c4f58a92812b17fc06f817b080e3fbc68988d50c8623f49c280d5017e025458289eb8c4e0782280d47707b22c2c31381b311be27ac2808db3085a2bd2689cb0d0c4e09c204ac51f19d610b402e86648123024404a8e2d031d34162828b0a9a0314145864979916e235c4bc45bd8c4a0f5c1d985ff0b7933ee1ed8d0083370f940cd4cf38c1a4daa19ac6f9066901460648051052d33c68a1843913390e361c6925099cf0a8c88b4215a0363a4c10a8fb899b73a8ca51846f1d3132d60218442992f01b40ac4c95a02a3c1c0b48e94991f03cc8dc47079dfe1c1c77981671ca132362d18c968e271c4c3c88f4a96b32d6450e417187d21ea40b84c8b906225043c44c87879a3762449c8930f1132161b482eb29921b6c92f86b71cf931ce4bd918c98e3147c1004c6f9b26537c3cd4c6b8da63e1a634c1391b41211e1bb884698cf08d486c4a498c3a53a480b87930e762652385c5a1149119e6321870b0e2219e44ca879b0ff64b8a625ce430f71005600a870b0e223efc4dc8c498f1a276200ac61d29d2334480b87930e760052619c711131930c60cb907f119a48fa39ccbe10fce1ce439d880f0f3602ec2908f5d102a3e441cf81d48cf31c2c3888678855b0ea41568366985b23342e6948883cf0f4c310939d03cd073e1ce82ef039d26164c28404984f1b4c39384e70ebd21de1d88df510ee15e260ec7fb244d028e0ba863707620f743f1956725ba233c3978d31014529c68eb86e0814718dc1d8860b07ba559ca828a1b1ab6233405180ed20fe00340cc4a2b873a28aa3bec4ff26c91cb61728d2c8e57033c58d472987ee45049a38a7110311ba639687290ef908a6257872b0dfa08a437441bf837e07040754c038e5e519a29ac51d0a690a2614488cc93ab12b439789d497df18b49e64bd78c6e05d43f18c67133515463078550886b10d465a4bd3877e344a5adcb5b08b92efe11683c7171e46dc0fd81f917d62e846f94b818c161c140528b811da643a25d5c67910312e6e175832897270dcc606837096b733dc5ad4b8f845a0fcc6994b5b8d7e442415c4b598da642e25a5d0b3138922a62838c6e8d2f22a41ce8696967b1b343688450967704c43e08a14928f05e41e7892a846f04c450a41b38d3608dc0d980bf01aa2b3456e892305a629e2491c7af0276167c312906b04e223342e290928d372cf40d98b01017e03540d982370d362b342ff93851246235c7238adc8d371a6c0d381b3046e02fc06a8acd295e4e1448d883f14f21ebc717469b817e035411b81b3159a1a6c2cf89470b8a2d2ca474b078a0a2cea4a3c59f2a52297a406cb4b0b8a54a23a3c62b12591a6e09d8139172508de5db87470c8608dc0bc83f70fd206cc05f880d128e0f2c0ff82eb199a03545ac8b071246235c56e8b5b1a4e392492b82331e961c7434d8329023e04641c14b5b97de10225accb59046e1d1c4a381ff191602fc06a93851232420c0d98b0106762bea583d4cf2709251e05f80d50b3e2d6c0d98bb7046e1d1c4a380bf01aa2d64583840917a6) (q (ReplayFast.packedGroup 6 0x30ac9a6937f0b5a3b3c7f091d52082090c53647f58fce19040bd85bd0b81150e212842305f205841fc920902a21f9c61b83c1034e150a246c6450a2e1e0c05f83c1034e0be40b087e7186e1234212842307f248240a88543885a49b41ce8431269912363228517085a02fc3f3881d0f0621a41e081a705f205842d68c370846109432082f902c20374322851701b6150c3fa84fb0c9e2464438858723aa302c24692fd05de163c8dd92188feb466c89191690b151e9e48c8871122e41e462e88390bf61e9ca9c88d48b0f2ccc3fa858690d319148a3480d8e5e434a3fac669021a46ba334c58703060eec5dd8d731789161e2c38b388b9f0ad486b90d50d7e133a297c06d0e1102fe17c81610c8a035405f8249037113462828b2f148909261fc88f31af61a0498889a0828b05147a641618492058419780910366167c1e085530a5e0f9409c8661061e41fc2e289170cd2193c3d184d107d60bac1b488692aae39f4190920100d600bc0ac801d02fa34f42e785f9885a04722e7c36905d60f042e7881d0fe9173e2fc8b611a6a227a268c52f061e17fc0d985cf1192207440689d709a120361f28661110625d418786012ac620345a948c9901a2b5a2e7c30f0bf617fc2e7881d101a485c63145cf901a3182297c52f036619142e788e7119214bc0d9864510460da41758617178d239e4648645104614bc2a9815b0366275c268859f11ce14cc7158601164d239e5cc8b83058a23c2268cd7b02460f043ca8be109a1232629788c911ce06cc65492be91e304ec5d648e78bfe4e1448c908310aa294a2e7cca90361165e3f788228a5f14bc5318597122e41e484c8a6a8a5f06cc2cf83c1119217fc9c28919123623e4841883f10aa173c17583691116239c2978b290efe4ecc591452f9a6a14bc0808779215a298a473c2eb0fde2dfc592853502f2187c080889f2591173e2ff9385122e24042a986450b7606cc2cf815b0b9e239c5cb813b08463cc2473c59f0c4a1474a988501164d173e312859f0bfe4e1448b89011232420c42a85cf1236456c47c8d350202239c6a68b9691cf17fc2cf85348b9f2dfc2e78b7a91932074534489f831e35bc33d8f8a90d304041f2862502723462124c24901a91e9e5a88b5d0f4d12c61648d48849312c4124483999262d7ca9c8c14896305841978091107212c466c48398c8a06c429b84b10feb18ac3fa85c70bf62c1439985051a1d1fd62d683e506f2033c78484b7275d12c605f86450362229c31f87e90fea207400184b110722cb454944b180060f943158659033241fc48b8a09192222ac60c424982c20cbc04892bf0006294c25882488feb147c3328cea8f0f21545bb424994d2092453044b1903a14dc53185fb0b5a000c2588e2b170512c629b85ad103a1fbc57e864b122e41e42588e2b176112c66d88bb31e120b1425846f390d227da32cc0cf1615173677d850527ad16fe2828a60865f2a7c048816103664afc19785bf0f0632a469a85ad0c4a1734080864b1232246c47c915b0cb22e2c29a8b888b7f29543798ab305aa16fc1f582eb06d2227c48b8cbb15611bce52a85ad0f0e048c37980d5101a16fc72587790fea17fc55847f58c56192c94c891906ea420c3fa8ab0901b04e42d6880c8de71e1c2d68a550de610b42df811d27ae36b23c3c5ad14aa18ac2e695290c9616fc48b907f0de603543308375156218ac59689bb17e51bce0bc87e90de643aa2e6c5ff0bf630e22dfcc25165a2fb2197c64503620cbc69a80b9084a45d2197cd7b07820cbc3ca8be102461346211841583c60c9a197ca550c560cbc5048aaa865f295440e81790fce245c83f8dad065e17ec61d8c2106d228ac29d432f922e29542d6881d15660fa4197836908290cbe1bc841507d60bac44f8f0882c34b44048c32f153e02441978161176e05841e085bf034e1e0c5598a39286e369c20a84d112320bac1b4837510e2222c8c78ab113ae2aaa2dfc5bf07822a1c06a81a7147250dc6d383bb082a2464175836910e2222ca9c8183156226a455545bf878223243f381a7000619041f7817b0b5a2acc5438a39286e18a41dd84150c960bac48c85f310e244c43c341618d36191440e88c901aa18942cf81a711ce17342ff9385122e246448d890110e223e4841915b107e0584a988339213a42546b1809d02021be43bc89cf1555058632187e907820fbc0bd88f1168a16fc0b08b4091e3147429a850102021b645a045cd8b3e1894321881d0fd20f041f7817b0c8a2d1c3008da7122e246448d890111f2456c41f85cd0b7e30940b0c2eb0a1236243cb816113f516fe30b85011a9a354428d81010ef216fc2fb45cd987217348af8d4d0ef2142461248e781aa2ac4543943713be4e12464c00315622a1c17f8aa8882b10545504787a31e2aaa048c32f01222a8a23fc2c5179111f633b93de85ef1dd417b432f865e024446488f10f0e50dc55b8a3b0366207456287830b3e18949c28ce9122e246448e8abf120221c484188e7213a358c2168abd15723e84225847d08fe058c3e885688cd7225c33548f191920cbc0488a89156e207446ecac505fe2af2464c32f11922b1ca1b83e7145a1522464c32f01221e1e0d38ab68e43486498591328e1323c49568cec8b4b1be483a44b18a0a1ccc31385a51412245c48e88a5116a24f458d84f7294e) (ReplayFast.packedGroup 6 0x29420e7c1cf0a86091617c81610c8a464c0bc8d7b017e452415785ad04890abe1f683c106d244544c78c0c848b35ec4a882f902c20fb405f82451d7e346c33686bb03c61a7ca83919d0c9e245c83c831f055e2dc218fd07f1b325432122cd7b12a205e432288230c3a464c06382f902c20fb41e080bf0846091415b839d26ae4aa43bc831f0a46526493d90e48a47541c8ce864f122e246c83f9079107e148c157917723322f52157cbf516f109160638725055e4b3c1d4913305ca46743278917116a541c12284f50b8e173c5bc941117a9173e6cc94fb16d1161e60e92a9131a07f44be4543817e4afa122c64f122e41e483f8c5d0bf6091468189ae848b2ec4a7d8b94839f191441182f902c20fb41e082451f221c440e78423244d0916322882323260be40b083ed078202fc3c9878d048a0bac1b481b1114e4c447378d250ffa055471e424588461914411878d0f261de417c816107da02fc0d88d7b03c609140c1858723a646342a1808300c612742c745438d3e16b48ce85430c9d161e7e582b903fa133a2a1c91b107e150a122c64510461e4c05f82f902c20fb40d88d7b03c61e341e0813124fe3b5c70784cf2ae209140fe810105fe1a7c2d6919d0c9e48e448d4543950a45c4539452397ca45c45e744fb8dce09ea268c70121d1077609281dd29291296236902e892f3ac472f855f1d3512362ee936886134c7468d42ff85720ad435a84ce85db085c42842bb8f2e0c246924245931e49b20d1cf3f0abe40920d0d3f51cd1060e936839d046639bc4c1415d80c24bf4936929f2ae1053e1dd8601030503e687c85cf057102fe05f81b281bb1e6c29081a0817f02fc2a982f902c2057407c8645105a0f34415919302f6053c14d8b9301b9053e30e83cd07f20a14673814f0f2a4cec5f089d718de19e415f8371073a4d5a0a7c28519ce190c1fc817b258218741ce82ef1c6a0afc259873b18661e6a0a4c64f0a0a2c1207cc64502ba20ac321882d079a464c0bd82f902c203e406e8371172608d41578a490e22265206ec0dd01b606e46bd89890ffa367473740f985f20584322815d105620b41e69193017e154c0bd828501f20dc45c98149029e08cc0118d7b037103e6322882b050a20b430e83cd07f209143ca933b17c2275c9ab867901f2068a122c645105620b42dd85ad050a190c1e683f9037235ec4c48bdf256220e425391d514da29d41688fd082bb10940ae41a3873a0bbc3cd82b682bb057417c816102f619148c982bb186a068c291843b0d01068e05f85530b5a19142dd82f902c205740d18643103a150c0d3842309a212344f39005094a1b820d1c423017e154c3e48645104616b42dd82f902c2057406e82bb078218941fc803b034e1fd40d1864f122e24643d388b510e2161c17690f91a361aec50091d525fa091442842ed8c3a031c2a990050a2e0bb41ce8e35056e12ac90642eda00a302c24b9132857706740ae41a1a5ee53d43cd415d88460aec1e082f902c20fe4322803b02ba0a14411842518564cec5f081ce82bb0be40b0803b05760f040bd864502ba0bac615882325923b9c21294b319d9057621280bf0aa60be40b0803b07820aec176815d00d6069c31283f90c8a0ad40d085ad286e0e743258c2b1232208c17f89e7094f532487b42ff894e2cdc59882ff16550aee21180bf0aa60be40b083f90c8a00ec3da8285034a208c2ed866905f205841fc87b5034a176c21281a7050a00ec27d80bf0aa616b432285bb0f921fd48238f3f0576157c5ad90248f6b0be40b0803b07821ed40d381492372020497447b585f2058405f8553084a00ec1e083f9034e215227dc42309f602fc2a982f902c20fe4322803b10d20a140d285171046176c15d866985d647b4aab935703f61ed215dc425034e0be40b0803b07820fe421882bb00fa45348c2839d25510aee21281a70c8a208c17c8161007602fc2a985ad0c9e246447c88710b760f041fc8669113e0e7417782bb21aa4b3c6da91d529d21de451a91f914f9227e01d83c107f205ec92b9357183a4aa44c6877902020c7c35d86730d3e29f2334c2f902c20ad415c839d259e4aa48ea8101286e19a2434c0bf0b5a13ec327891911f20be40b084250076154c2d686450b760f041fc81a710aa0bac642890d269a302c8ea934b14fa28d43bc943722bd215678f934d10730e7460044a791162a0a214c081048d0a0e040869e817f273406a8783017e0be40b086450506129c41c80db1046147c0bd8617040212cc2144839834e16b4268864f123221c4841892516322154a9c8b12894f0a0c17c81610c8a20e441186170a3e0fe40bd84a7040120e605f878305f205841fc920902a224c41e081a708461094936839d269a4dfc9a58591191e4c4c19044a587f210944f384a5236916f621291328a870acc4ad8d1a894f10ec25a89a0891b2a0c53e89e914690a0e0bd864105f2058405f8783091a129c3f38c37103a069c2d687f50506108c802428382f61904253864505061702253c7e70b790a0e2ca82f902c202fc3c1848d0a861f9c61b881d034e10b43fa864f123221c421184250b2a161c14184a727ea1ac2141c5950b0e020414147f59a0218a4a1b864b0a0a1e9a2a1c7e705f205841fc920902a230dc1e081a70c8a108c21285430fea0be40b0811d01061b84936839d183a))) (q (ReplayFast.packedGroup 6 0x9c483d8abd04e20e0c3c1907b0c56000c5dc873112ea25dc44188d701ce2a4ca1382c505ba36aa1c1c2710e6231a216ec2dd283d09c600182710f062a744558b0c84e3000c2cf85cd161906cea468a5a82c3380c2c64003806e000a06fcad7266a2b32001c38302c2000c0d9898904e2037c54482d104a6376a138c00301be2ada125c4ab17dd023e0f0808f288508ce25989b881bf0584119824b0706037c1d682710bf206ca138c003036626241e98be10c86237c6ed83d711121ce46f1899505a22a2a06fc00320fa000c0d980df01aa49c44c48adf04e222241f24271923620fc06f80d507a61ce467687a30e1609c21f2c00324e2247449e8aa30e66142c138c42d15b508ce0018645037206cc1c18003086a26241f283ad0a0a08cc58282d10bf6044c3c28271108a172447f8bc087cb0eb42d688df0c9e376c1bf891907ca0b4454a4435800641f4001824b15c216b4327891b107e456c48c88f9122e22d400181130f0a2f040b593b30fb617442e481310f460a1467680c70e4a13d45ec442b8c7e1f044e34415a192276c21443e591622d8a1c1c645000620b2125c00325a105860019492812b0b3c9d986d30dd21d8a001c161070620742608415034e0584125838304a60f0c16b800301aa189404a864d12320f945624415806e207412582530706000c06a859f0c9e246448b907f02c21fa400180d505ae0f0c52b8ac50cd2065486880c7028e28ea1f2d0d108290e0e40e803704960e0646e8a88861f0bc41c1424b903a092c0d3830f27fe546433c424b903a092c3c1869b0d1a1e0c332859f0ce6341469a864f020213c448d424b8496341449f85be8497092c06a863f0cf20fc454d85ad29ae247448d893d107e2a0c369843484971a6c95f861f078a167c332864f0272245c48c891b20fe22848ad866107020dd433c8a9b15060b3c0e6816b25f6092a0b0c81d02c1053e523814f146905861f2816101221a343c181a727fe114c51c43e582c20244187c1a7149a3414ab0416187ca0cbc0b08ac514ae0c3c596842a87cb17cc1f280030d1a03521f2c69b000603544948a69156229341f28d35020251ba2f9c5f3091f17fc2d693bf12ce23f465d848f14c119e6a8d93be8ce729a43a38a4c8cd3295c5628c6515690c3e52b8ac50bfe0c3a332c68d14d113f62cf84fc8cb3073453d46518cb22ac20acc05f02b117ce5348a9b0bbb2ac44558b0a8bb722f445f884112124812277c5d109dd173e407858c8b8f44248b642478f66091a280c5a30a0101d61f980748b830f04642459d82f22efa29ac6050a69161e303915e8ac318bc9e34543805e2bc20eec79703b9148e0be8b8e863305ec68f416185f2058217bc0fd05ed078605881e082570c6409544a782fa3502050c0a11539053e3c293b28143268c549400d922e41fc99e891910e218041dd814f2a120284076907f02ea1f8c1f481bf0019125ea61893a891f189c2b04435859e1d8c6f087dc88530fdc1b34415a86e189451d953b14990de64d38b02863f1b0c9274309a86e293c522859d0f520a0a17fcf271fc2155c7ed42ed9e8e411c2ab902c855f1cbc25b42838a0a1cbc5a142538a0a2af2123cb0f0f9909163d587dc8467141454941fd8bea17ca0e7c0af031d00364d1933d001a46620d0c17f140902fe16882cf14e900de05f8645036e00dc17c84c102c1060e9a9848f06f2505c129415d87e607e46e940dd83f6374a01bc037036501c692f82fe806f0be40b080370c8a02fc0db88a7036233ac8c983c107da108c212807110460574427848b087203720aec51f0c7e1992038cd7b02461e545f08414806f02fc32287350c8a02fc0d88d7b036e0f0421188a7006e0be40b0815d0b5a01c20aec2eb25924aa41198ee7179501c60e78645017e06c46bd8037036e108c40e815d01aa01c40c1895123aa4c140d04183817e00dc32281b7084620740e7815d01aa01c40ad81b11af60be40b083fb0306091495392c303fa475498286db1fa234441768496848b02fc01b8645036e108c40e81cf02ba035403883c105f205841fd82b9056a20541ce84a7085101c6312892f00e2192a0aec645017e06c46bd81b7084620741e082f902c20fec31f815d048a25448ea90f5260a346c7344245850635ec988824704890a0e04186e123a9091e31f83fb254e0c7c96181830b1e47540fe880f1c66129a122c63f07f60ae415a880f073a4aa4253897d23aa115c76b858e839f00dc32280bf036206dc21185c1093635ec40e815d039e254489983090d3d073e01b8645017e06dc0d8881d0b7605746bd85c1039e4b0c24d828282bb02fc0ae41cf8c8a02fc17c81610c7e06dc211881d07820fec15a839d094e073c0aed19d0c9e245c48c907f2106057431582ae839f020490c415d8f0e2d9a01bc0bf0c8a06dc21282f902c200dc3229193114e14ec11982eb07da0f0492b80bf036235ec411861d06d2073c9548587048a194497b82b8806f109401b40f98f522f5201bc4230c8a208c0e780d50f9202fc0ad8bb50b5a16ec17c816107da0f040d88d7b048a060c07c8a01006e05740fe80b5299a46743278071922e41fc1574037817e0be40b082b9056a01c439292cf21aa0e7401b81e31a7e04041238779233a19cc5b98bd1086a2fa218fc06b06a2440495441cf884a073a157ca7322ee) (q (ReplayFast.packedGroup 6 0x17c432e858b01aa4bdc115404b809655ac1d18391004a1be4029422b9b7a37242aa8ddc806f17fc2a480370122069c2d38e0b103a10d201bc1a70b4e17fc09b8037086a034c22940378bfe15240d385a7026e0ee417383e10f0200dc080830126c20c2c45740378a921e041e281a70b4e27fc2e6861b0772063c7b280d5006e4ae43d18d47045622e4322c5c3266500de2a48f6501aa147c31f87e908a618d40c691770a6600dc43e462b81221c042f944b18bfe123c25885fa8c5302442e690db09e1189e0488c7909e1106e3808c7883330efc4a78c791b1e2574016907f037e065c20d81988c4b23bc7f287530eb6417a30fcf61042239aa300c635032d077624f9194824b1f9c1e68ccd07ea05ec175933b0f2a0494377934b065233d499d81dd08761c7206ec3f30f860372001c003136117fe0018ad48bf7000c557450d800614322fcc00315c917ce0018afe8b9f000c62b45cd80062c422dfc00318f916b60018ba28b4f000c533459f80062fea2a4c003158514ce0018a988a2f000c608450b8006305a282c003179913f60018bc289eb000c5ba44f18006292a260c00317cd12860018b34891f000c540445380062c2221ac003163d102e0018c1a87cb000c63f436780062bca11bc3e90c6e285c4b7887d11b6065c3d18236865f0f6c0fa430986120cbc1b3820f1e66155c7fe43b59a96385c2ab8dea87030efc1dc8a3a86cf3ec42ab8f22865f40441078fb486133df49778f7881b7036c41442fd904a06b441142dd8b1620cc2c641618f820582161cf0d0b190a2e3de8df0850716ac43a42718f5e16649c7895526c5094e3f587ed00ad090e78281651e6909061c58858847f0b0411f824104863af2028c051032d060e40987c128c905260018ae515320b0c557410f81ca043a08ec63f0b9d043e073851500062abc57f8a6714222c22082c2cb15610256302936a8123000c58e40498f52248a01bd0831c39000e01b8002801b233cab44003821e0f9400187ef012a0e043c1859f0291000e04a8ac507ca047430c87e7020a18a40878601012a012404880030c8a2edc6b985ad156a192c0a78917001a22d452b817b04e2035428f89310c8217dc1298183157909c604a87a905062af208ec10f023a0414314809519d22afa08ec095023a169c55f411d821e18040828629012a012404880030c8a192c48b891920f221c447c8bb707ca09c414587830a660472145c601020a18a4325891910e202545449539157d09c66278c4d039f556c8c7411d8af6053c3bc8587187d003604a809104fe0034544410f812a012451d4105820a02562d68095023a043a0a4c0910f060b5c1e189870d4904769ff8601029218a408e414980062c82087c10f0bfe02540a486291079043e04a810e829301240018b650092221c313828a821f01245264095812a18a40878149009250dca5f410f812a18a40a4810e8307031c2558270821f043c04a86290c321f9c02494370c96245c45a81cf01aa147c0c18a3302f6190449885f7148a031c255850504e31cbc27a41838092191404883e500062edc0a78a37021e0f1c5f09437012a18641f48183273e28d492f90de839f01240018308829f1f9c38b81b102f60fcc11683c31be60ea405b80b105e21a042508022821f0254314810f0293180408ed0f30c95043e0249437012a18a43258049123620fc0a740958006025443889191a02193a04ac04900064f8c527404988161914903810f009200dc0018bb701222adc5638a57078a485c16a80d5156a02541299196821f043c024803714ae2afc2fd82dc821f012401b810580062b1a064c3f9105207ec8648a1f06cd012602483ff07c902869bb8b04812b41e483f861f23324cf49da88db018e04c439287a32622303c0e28f5f039d01262d68049065e0f940d380950142012401b8003176e19140648a6914a616fc53081e70c9e1cbc48e893d085a145c52e80010da2142c120875c8193025402480370c8a032428b811d0c9e245c83c93b50e5e2c2c54981e70cb20002064c0a1000610b45db40a187ca069c0504095812a0f92050c3e5012a012431480a114120522050c91720f202842fd8a6326f22c12050c0a1076a246c41f89191162245c83c80c91346298c089878504e103265828785276629ea050c0030142294a04ac03700062edc13c80908093012404a81a7091d02560018ae88093000c680804900062c843c18a9d000616b4a6b891912362284458883f150a28bc17e40498092000c4a28ae88093000c57480370122000c5db8279153a26f42cf864f122e41fc0ca8139123620fc8ad891d127a05ac27e8b0d021e041402480c9107602545424279879e08b469a80b905ae09cc13c8a96870702e44c487171be50b764d18abc812302441c14271a7264cda048c62904e2024416e427184e2102e0d383e48707000c559809181220e0c1f38003286e102c2a4409184e2069c001838307ce09c4048840b16da25d44bb88fd11ae509c9ad8ade88171cdc25b43e5800654821c1c383000609c40488a4f286e4f8c438891908162c321c1c383034e09c21c1c00304e2024457483d9075a340446f432f8bfe18a44d242dd865e24b451c4271800653f41388a5514d62ee44ba88fd0b7e535a138c03704e10a2e0018b5e84e3000c1388ab315520a2ca7f937884e3) (ReplayFast.packedGroup 6 0x152a0ecd0f9126a0d2c0f4813103b207f4254822f044a4b7c0ec893503fa12a4117834b03d204c41218af7048e0352121c1a918b22d3c62a81ab1b3e3142117c34b00d6499c12b8ced25bd08962df85cf048e0f9210fc3fb271507f61a5835a83b324d41a584671b0a129201bc03700cd06e66a7918c8363072c10f4125891e152442a8532818b41ec229406780ce06c2047c315045d019e0dc8067103a03142788067012218341df808f020204342e681d903fa049437c87f712c620fc1128ced08461e8c01d8a650e3e10b41b3412583fa13c403380c50122023c080810d0b9a0764092822588460892117c78f057508961938797045d0496092842519da108c3d18327007655c43bc85331f96462c3818961048507f62788067018a02440478101021a17340ec84250fd2072c0fe853312261c0c4b18965113224f42298423044a123a117c80f295a1e6a112c6d30e4e0b3c3af822109ce058c13a41fd9c920c1401d41d98c861fa41f7817b0bf607f436c85ff05b608940ec848f21ee1b4c16481eb10ae107c7d542258db20b6c2ff85fb0782190c1f787111b2e0f04211832083fb17ec1df87e1078205cc2998225058a244c3818d3712ba258c4b285f3116e20fc451824d039604942ff83df045e03ac06a82e503fa44c2117cd510e5a3d4a092c3c10ab9023e04880c509e2019c3138629213a35dc37c87030c5621cc3bc853322b620fc28485ff1a9a0354216808f06ce299421d87a3139103162788549018a4ffc04840c5903a019e06285fb0a0a17fc21a8823024a114c8658971107e019c06a85a302161f72092c4350f520354033c0671261042e369848e818b13c428285ff018a17340928549021610d413f83e70e6208bc27e80d4845f0fbc498911b01ce473421190bc824b10d41c8817b05d60f041b48125177225bc450822f11160242117c36907820bac3f3933b0f2a14ec191822304ba14cc1dd82c5190d0496117836907820bac2fd890d2326208c0d081250045031628285ff086a0e442788607021a0aac4b7894d177217ec205854917e214cc41194eb26820312205c5ab0f0a0f1e9d9848e855713c4086860710e223e484190510122102c062c7e709e2181c29683ef02f614ec1b480c50ef242b406a893113ca44541559262818b0da417583c70fce0fbc0bd8e4b26960c8c9b780c5025238fc5f186c50a1621a48ae450b82f624c439d911a8a0b10d41c884f10f560f8c404896f12e225cc841883f127a114c247872f0f564d8c36992810b5e16ac3bc83670b9a10b42f9894f09fe02443ae83c70c324e1a27ecc6b091d130616585fa88172e1c2a443b7a6ee114a1cec3bf15a6100a1c8c63308a509d676d819d1e4908fe04c83a88457439c1db41df85aa10d20c8c13b2121053e3e9900e8183188418c83d105f21e2c09e84130f66063c00c92931e0102963e0863f0a3e3edc87589c70b8d019e1e38053084a0fcc827842301822b04033814f04ea2e8471e81fb0e720ada033c3f30fce0f1c029904f084603041d482e5181a142c8278423078e014c3f380c1181a019c21280a505661c8424740c1873a4a2a052c3c70fce10941f98c0d15820ea415b82e503f60292033c3c726164e7c9d381df0c3a019c11540a58846102c0d88191078e10940528de30d36015c11f8be124b21a7c1c88505275a1302052c0c10a2a102c0528ec51d9a1d3c764440b8a2e102c40684fc8a1710941f992cf0b720adc0fd925f22961a3c7c888010182186411f8a370b3e4eb4285473b85560d5a39cc2b325ee0d8a252c7390e7612943a38e9a90d319c4aa848599ee63dba42ac2cf19c5214615a8c670571211e1298d24908b354c6ab8211194d20f67f8874b1fe508fe11f8ec0814b17cc05284f090773b1c75d81671c991ff605d87fc90730db44b648338ffa110a3b4cfd10ed23bf23fec04321091fd673081651cad1fb67be8f1902ce39923e6cffb1e5a059c74547b5996e2c523d9c15321191e9e1e794488f270f943d585ce8a330b7c7e844d98be60d9c28c84d911511c4624781eb0da6107c42b469b8e2227d234bc3c904ee1a5c1394209841209ea0ccc3bf0d360662051cc750145066631b87e30c161c041df8c0303311e1e8f38787203e1d5480e4787a3ce1e1c3a7901a8f0f1d2c8f347839e5e3a340b390048ec71bc426f47478e7611ac75546f780021bdca2e8e748e771ce4252847508d23a72252c47908ee1292199c9b922550a3e0f583df114a22dc199828e8e73336ca51847b08e2409a39bc3c917351cd619482eb06e1135e26b8e8c8e17278480146e987ee2eaa352c5550aae3d4234ec38b1b711a6e31b946a81f31ebc07c46918d3a27ca0cdc0cf24ea066a1d1c3a3132d1a363188c8889eb13d49984679a0b61dfc4b188fb0b0d19ce3f481d7292a26aa334c51f0a4e04b2332c7810c8919661f98c988c9f0f6c21346458766314c50d8645119d16062c08d170bed06660b98701033119361ed8d5c8c9706a451b45eb8b62282a2b0cd7f108e252a27aceb90ac1064e09b8409185a064a250c63514350e4625081a709e90a6e0bd829b1f361a02185c6910f310c06336928684573cd478281631d25034672d8f3102d23bd2033c0a9104217cc382853280a70fb41d1842502fe05f4068802300ce0adc034806502f205ec0d881030bd6))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c09d87af052e03ae3bc8cff29d103360338037079618840c7809d07ae1f9c29b933b0f2a035437c80c51ea622ec065c8d1037d0316033803707960b941bb8e490652389429981cb119e0b44450824e8007019c2ff8621006e05bc2d383fd0bf20f5c3f383cb02f217ec1658409119a22dc0628101031e000c2e685372676035412f93bb1ea5000e08082cb0812234441f85ab0222041c3bd845305961024468915b11a624f446688a500061ccc48280eb018e03340658285105e04c4424816d00f60a3c66540eb8e660b2c1eb806708fe0a4c6e882950a66089c69a81ed0be61b3c9aa40c580ce00dc0b785a70bf20b2c20488d122b623344528d4d01aa14dc22985cd0e6616ac0b58131050a031c14981eb091d03064669079076d00de2a480c10b9a00dc46788f910c500de01b81bf0bf1030601b882d006e06dc01b882b006e17e422981130bfe0f5c2a482e700ce0db406283cf075a05e44c483fd0c8617cc28a84d909fe38946e28dc1119a22dc0758f530446035433e85b3200a053c060911b0825053e3f3817906fa40340c1814e822700dc2fc8185086a044c0dfca1d091d044e01b8067018a26242f984ff0c86044c06a85f90b46234c468893d107e06fc3bc83c6837f019c3898f4b0df21c3449c86e925c61c943cd84c10ec10616401882a822700dc2fc8549075a1dcc8608434821f025c667410b8c5e1ea42d193a8818b14cc01b85f9018a0b3424740c5891e14cc01b80670a920b8c06281e706e654b2062c037105902960d380c50b4d00de08588230a9200dc05285cd0f0a042c21a85ab0226019c0d385a7021e14cc0a393b712e220fc1e3414787d6019c0d385a7084a06fc2fd410f8daa123a085c0a50b9a152440e809107724c8424740a580ce069c2d380370a92114c05285f309fe061421a810f07d21cbc9bc89d512de25cc0639083127a509404887e7028e14cc382810b0eb9061605285f300ce069c2d384530c6a152430d83c5103a02441dc8781284a18244ae896312ca22d445988ed0e5613442fd809d031e04040908303219e123c0e68532814b152403380a501aa10940c285fb04f208042994247903a0242100c067034e169c90b8435103a02449d2848e830b114c03381a70b4e09fc09240a5884a114c03381a70b4e02942fd812581ca033c22985fb0e66123c16486d31dc206e476f40a58846019c01b83eb034e0f148c980a510462d5c0858124814b147c30d817921d6080477384b5075202940aa8d9b23920612117c3cb0bf906160e284948117185c30683bf10e2420c5e98185212a17b419a402d805a022c56d40ab82a624c42f4832b28b5022e1b381ab06ce2084055808b148208bc9fb8af4845f2ae452e822f06ce022c520881f048e04d457b424786ce208457a422f845e2b2c52e82d515ed08be40f836681570d9c410822f10f225a4437907906ce091c40f82bb049a0b140558af6858b022c520881f171a2e9c4898b7d173a124499b8bf1170902ae117886f20fe21c41b3808b1482553411b80ab18890aee15d8c80849b091c11788710116290412682bb23a22e7c0558c428577091c1178871188e02ac5d2424d81161032123c1ab06cd08be43c896910de41e41b3808b1482207c41090b7190206ac5d2937918ed02ae16a80aa837f16747b1408b86ce06b404540ab93822b2a045c02d15b501461ed8cf3119a233c83f8050805b0aec57b808b15ea00b487180ab07b2022c0df8b55080e233c8418a411ac634844388339013a4274080909506ce08bc16d8aee845f02ac1ec802d21c6022c0df8b55080e233c8418a411ac61de4438909d020242dc6908913048e0d9c1ff8c0715de310450b80d505c209344af867306e106fe1b381a914ba00b48718409119a41fc0558efb15d902ae552802d86420d9c162802d047602ac1ed833d26d606fc098822f0b8618144668aef20fe28548bb87c115950c86162836710362bd2162c2bb15ed02ae15d8af714ba0d9c8e1808b005a381457a408b90360d9a016c2bb15ee00b452e83670116206c5478af507664ff44a382e506ce206c57a88cf1162420c99a8aeb1a6a02e4080833b15de33ac55c878128ad022e1b3881b005a022c4678af514ba337c53b408b94822bd4016899914ba2bb416280518c6a0f6c0288cd6805b09fc15d836702f62a3c57b81a90fd2206c5208b5515ea05cc3f093ff157242847248acb05ca0f5c72388cd119e03ac43890830672427499a9095005a022c37d93fb01550b6e37c87790cbe0dec8a142c5a0fe27f213ac3dd2a26233483c86371d96236c13a8a1a857729dc1ee8a1d119a41e499b8aec855710ec20842978fb6252c4bc8956851718dc1f4907f20f24cf4404951504eb04c43d18a1501a9095e799875b1e5d09361d98d5f14b9091e0c48af484871dfc2b087da837f0f6c1d9909b080d050e31883db02ea0ecc3f0864d080e2334467907f037e21c40cb83390286022414b422fa14e03520abc34b00d6055c91e41fd8b562b820ecc4432a9611020abd2e703fa076449a834b00d607a498b86c70d8a12940ab86410b12147c211836703522b6c57b8acb15de29041f181f482af04c40ab80fb0b12188c31c85ad0b9e45dc43f88bb0f2604fa0fec1d9069607f431f806b05b61bcc07d815683fb076431f81fc844b16ac58241fd8516) (q (ReplayFast.packedGroup 6 0xa7681f8df91bfa0a741be904722761f44210904525b22e4a1becdf9101e1af486a90d701ce0a9c267837d041e40140008cef27850df6073827f00b61a9c0f9889511c60df42a9912c86b7252489d41e99bf21fa43ab8d7120823b3c40a880f012633fc823853f03771f4482241b9a30e1d14359837d07be410c0dc903f041e3dac2a992f70f5e411a0dcc3df2086461c359837d0e8a11240dd820d03723a820ddc6b50d661d140dd8f6b0a7209fc073874123221b94820868b10621ec44079046837307a413f81b883d3154c0f4835b03ed0f7e8c386b306fa154c1bd81e90e8a11241ef8733041a083c0fb8ea1207e0d6e1968d0906b6411c4ac8f3e87bf016c3558745230e14e4399837a878f044c100903e878b1dfc1dec2af15cd0cee465833a87470e8c794905c877719f417143b987a22e8464d43b78c1e11ca0a2c33502890e8e2ab85551ead0b1e51a82c714710e4653a82c91545082e7ef8fc104163e221b2c55724b60d947b4407b88ce01ea1c2c4670a190df6233845086f7119c227407788ce1132016c07700590d9e281802c86c316bc016433988ee00b219ac5a100590cae238802c865311bc016432788da00b2192c46b00590c8e234802c864311ec016431d88f200b218dc4750059090e36b802c84031b44016418f848608020a4c179031d0446088814881d7446407543039f3e216216dc3a50745066e31a819a82c318fc0b042cd87ba13d2162c6bb26a10aee083898c83bb1a4c0ee42af9036000a156c63507090a5e1f48984852b0fcc156429384a6342a147c65114d109e627b85cb09e5097e7e78fd50eaa3f4a127cd3b227909362d4802c849302442da85b1087d091e7fc8fcd0ea64002121c6a51e92157c82c4227a07a40d479e858f0ab20352100cf3b205e156481c41ff93a217da0f6c65f0121079e53d872f1509077e4d687bb22f6179c25a8e02839b3ccc80881671d2106163128fe5030a20f20dfc48d1b1a137c2c684b3224906de2bf858503a9069e3088002832b183c001418f87960c740c741859fca1d3c3aa8ff483071b1c037867e82df000474682171f9d053e15784b70e662aca0a4d01d200e1d4c7e941478272034a068c0d1024b3ba40b281671ca5047e3ac8753203d0466857811902ca05a472e41199e163bdc0b38e548227141c0164111822604447e741138eb61d4480541118e9e3f5a085d1510d22110a083c613000503ae87c924f05690336225802c8197012406a40c58b6a000a052c1a90005025e0d580a480f301e4016409189521294016406783aa454201ec3dd021500de2d18a00804305ec2fb80970349000e00180a51055000e05281b700ce00dc04881230b9a16ac010831b0006123c1fb87e9014a17e417581790c86380401e85bb0c4253a49608ce505a64e6a048c003006e123c05285f900ce03140ff8e01191a00f431089ef01d62d6201ec0a51059008605281b700ce00dc1e5800305d6032c97481792592088c0eb85332552072c05285f9006e019c6bd803d0be6123c4f782cd00420242065c0370006019c0bc83cb25921fa405282eb023e046409185cd0b5603141b085bb0196469c35681490a31032e32183f7050a281c5ff40c5836e029601b8003018a03540658435019a02440528425028e14cc24785c1059e1b4ca8140cd818a03540658596814b019c06280d50196029421a40cb80ce00dc0018369079605e496487c121d618fc7738728818b019c0d385a7242e10d41238067034e169c90b8435018a17343f485a3006e000c1b483eb05d60f2c0bc87ef019623dc4ae853502024dd43b594852282555c066921d0a6503368508d74819718143f0851d027218c40ba907f120223140ca856309d2114a062c0370006019c0bc83cb25920da4427401598124cd2001c003018a17340658014816715a42e48566802b00542fc85ff07ae000c04883b300ce00dc06285cd080a233c84188cd120233ac04e94530b86171430485f3195214cc6c385fb006e019c28080b3036d03160018091002a17e463d85fe802b108c03381a70b4e03142e68425002a17ec09284528197024401b80670e0618ac6548532802b000c0488015006e00ec2998703077a019c212812319d6069c2d385ff026e0f841f887e902f2114c31a819710fa21fc84190ed194a1fcc3fb85f30ef2171419285010916035440a851f0dcd031603381a70b4e17fc09b83e10006024401b80c50bf600ec22985330c6a487443d8196818b0314164848e818b09fc212801500ce17fc0d385a7026e0f84001809101821ebc06a863f07e23c9468384b0818316ac1214015886a005403381a70b4e0b542ff40b38492035200ac4350bf2030400180910bf2391c2ff4003800620ac2ff800300ce069c0ef85a68007207401b80670bf217fc31083cb02de169c3218003016600540c78ceb023e04642e68a070b5604c40b5915b01950056033816f0b4e17e41eb87e7013a061c06685cd0b56005406a8d4d02761ebc432915b10da0a5c45b88d112ae1de47a9906b17ee031200ac09d0c8600dc00a80668167000c2ff80670c4200dc0b785a70c8617e41eb83cb0202063c04e80cd0b9a041c06a8015802a114c2f98603016614cc91f87051b6e233a059c8f301663592083c03700ce17fc2fc862102de169c0018101019a17342d583cb031e) (ReplayFast.packedGroup 6 0x6ac52f907f0a0a46620d6c1ab14be0f6c001948318a6103457d4137822a2aec00183cb0c2a05e40d58a5f07b61fa431d8137159a0bac1fb881b1602429ca4180d515f6147c0ff4115835a2b740d58a5f00060454521839d15f614245818137159a206c58090a70cca2cec06a439d835a2b740d5864f14bd04560d58a5f035a2b741ed80031a3a2c041ce8afb022a206c581439d800606ac52f81ad15ba0f6c68e8b011022233414582af160506b600181ad14864ffc4108b0083af208400141ab800606ac0d48add14860e7456684211606075c40d8b008843000c0d48a4303562b741ecd567119a41e41ee8b3e873b000c0d58add073a2c0c0d48a4307623c8457c439d87ae000c1ec881b1602347455d83d707b207d41ce8afa87b3000c52183d90352297a1ecca43026f0abc58083b3026e1a3406a4137855e2c041eb800329062bec09b86450cca1de43df8aba83af4ffc55d82eb02f60ffc1fb87e91c0a2a4485081d6873b0abc58083fd0fd2000c0d48a4302f6207c56e8e051522108406a8453159a428417581d783ae2a9c96082cb07b20e72229c5a3077e0f5c3d789ed0da629e2210c003103e2b7450b8773119e55a4566440587b630c2038c7a9161900361ef8a8d08a603540018071153a206c202851f000616c440d9477153600345298c53119a41fc5498d670c6a2a2c50d90eb02620472006c00303521dcc2108a37001a2a2a202d47715362a5482d896911ae31ec2a793fd15162a247008a5280e30f7c54683dd0006101452980711536520c629840d152901c62028a5307be2a3422980d5000601c414588cd0a164ff2038c40514a60b5454583df151a000c63a8a8707e61f9c1ee845301aa2a542d581f5146e05e432e850d1512141c1758779258229b44d682d30da6501c7f480c712f601c2286c3dd084d10161ef8a8d07ba114c06a8003080a2a6c2868a9503ea192a286ca930c661cbc96e850b98be14dc239440587be2a341ee800308a603541d99483080a2a5421088ce8a131034a13450796b229b21efc0030a12141c54a8003035a0f7a283c00308a6035428380030a16000c0d68237146d114e2298a8d0006207c54e850d242e294a286c453012e2a32229c5151536114c8538a5288a7143428a8a9b28ee000c0d48a370cf22a54229896911ae287453644538b4628dc54d8553000642540548a9308d210b4066836708a51456001881b0a1b2a749c1897511061434a7c8a528a1b000c0d48d9f146d142e40f8a9c8a13208454d45078356294a067cacf019e2a82282caf9019e2a9a0cdc1370335140e1ec8e4489fb18bc1ee93c4847f033481741ff847e07fa27bc7e90c8617da27ac0cb1fb113ce169839083e707cc278d13906f513a63a68fe089bb15f489544db996a153423ac66d08ea005c23044d98c0a136a268c73506e513066fc831d1c2912de7579043063a0c9c82a927d206512c62f194f8895311cca38416d80f205b2252c3ad19f5127e7568327206112568b3845d012112465b58b7116f224dc5b7448f876252d223fcbf9208511ee7c6912b103111e631c92a71f2a36fa11fc23f0bed11de07c8b1688eb19bc21c84b888e70ec41d78a3688e3080419a87dc88df033419a80b288db0d843ef424f8596093a235c67b07123622234c52f14321c22229c65f08a5119e19a82011fd1114e9159024815f02bc0d7444f908a55cc657436f845a0fcc8508646869f13842718ee485db03ec87d420787e608b48c241a385da068c2ac85551e71077690780d0830f061c06841659c9206ba099c0b9035d043e307851f2632043c2fb40ef901e03ba02cc0011cc6112c7b681691df23d9c09980591eed04ce2258f6d0002398c0b38f17251a3d9a02cc7d3258e3dd2000c00106de3d9c0ee849f1ede112c7b687d70faa3dd47bb8133069e3be40b28f1680030dbc7b381dd093e3dbc2258f6d00020d3c3ea8f7680030774216836f065a3d9c2438f69093e3dbc35383650002112c7b68d571aaa3c5c02c87e502ca3dcc4728ef9112e0c4c1038f5903ee09fc22581dd093e3dbc243844f06ca00043aa8f7125a6163c06a436f86de3d9a228c063252501de02a84e3070a01da1b2c65f000507762258f6d08a23da40ee832327f107762258f6d08a23da41948f6f13f2077419180010992355c6aa844d06ca0352226c63922610d9601c83650899114603188c286cb154c22583651ed9113e22585a31ed911368c18f16870b23d41c2444b8cba000a21ac00f088910860d48a17146d104e36687ad0fb9103614588cc84871b8412180791d210e8e4d983a31ff6157c80c43a38aae1c2a113c3a3044d102e02180d087e3000c4108b2087cf06b400143e5962654e452643dfa3a228da1beccd5035d0cee306851d0b320cea1adc9ad0d350a7608981e984021d920ddc545012106e61d78cfa810b40fc04886d3010a3f0c36092151fc21d5c82086eb03723e4c0e191e2837340fc6fc8dfd208e44ec3e8820725b24112042d025012206e402d903f0d4e09fc0f9888f22520a747f0903f0eae41046c9904722761f4482280850ff6000421181e9104906e6812805b207e0d6c00086870372221414e8fe10eae4c8c8208ecf0d324b4c26e8349208e1fec0dd435ba04a40fc048829d1fc21d5c82092d3208e44ec04281ba853b0a7481f837d06b5))) (q (ReplayFast.packedGroup 6 0xc01583e7079e06a430a80412a4e34d43d392c3021e07e4035836b021616d40ec410f8006043c5f58fa90a4e48f423c866d0d76196c124410fa54e01bc7d44041800600ac020800f00de01ac15e86690b6236fa020c003021e18e401583e7035205e45f581bb0242444414f9155000606ec0c68de705e60d440fd8a15025a01041dc882482430f3c116831f024204aa0c6c22d031906ee11686c5247a0fcc1a987c1031b19f4412410f80560f9c00c852701ea03cc4a3810f247a148c412410f800618e436286c70b25042e94280d080cb000c31d87e9031a4552019c2d514e500ae001806507ce0db4225803300560f3c11681a902f2209484487e90c7624ac08780d106ca4f0c85a93ab071244148aa8677250a09ec72c840b02161252087c2f702b6518442d9102821700ac03283cf045a05e4844846b216a1c64216812c8127000c31c861502f236fc1bd85f680c72b1c7658ae8806b4eac49540338896000c03283e7079e06a430a8179006600d406a836b2746493403183a31cf60dac05a40498eb6068a01ac00300ca00cc1e786150c72012401a86690b16018c92640498006019401983e7079e08b4a938049252609ac0318dbf0b1e431c1fd82a720c6000c32f836b0f0d012600183cf2a4e06a430a929d1a6a18e40328033045a05e415c82b50ae20e541cd83fb23ea17dc031852512d6163a019c00303523b5a015c065070600ac02480030c7200cc041807d0b6a455c511404980060f9c1b6881b03520122015c44b000600ac03283e706da0e0c40d81a9012602d606a815b0f920e8a049c0030c721f9c30a8179144609f4a958581002e422a015c00300ca0f9c1b68383079e206c3f381a9047618540bc80b5144649f4241843309024f0ca4c802b0c72115c28f85f702164404a9380930ae21e1a085c78301f3045427f8a7a80570db406a815b0f9211dc01581cd0d523ef2015c0d1152e0734a4c87ed01f21a1c79b8e971f7a04ec015404981aa056c3e480490ab63cda05ac38300060f3c511891502150196001810f0a460fcc0bc822d0cfa0e0c1e7861503a202d4a9387a717d64ac403680651b360afc1358c731e96288c32f81ba816b000c1f98179045a043c33e81d106aa148c1c181e5016a31cc35c82bf047a09f451141e580060744087838307ce148c0bc822d07e60f3c56081a91446245438981e51d124a141dc8bbd0006197c001809102164c5c64b41d180060f9c1b9810f03a200cc32e840a83a3000c08783e706e60d8c4bf8383079e206c3f38179045a0fcc560832d035208ec103836f0e2607940e883b9063e09ec35186bd1c7a0b0437c82bf01aa2544a4c849102723c8c7998e5b1e321a1c01541d180060744103c003021e0f9c1b9836312fe0e0c2918179045a0fcc1e78ac12a4e2fac1ae808312a2081c03182bf04d63d2c32a865f0cba21748ab90e086bb000c1e795270cba061a087c003021e0f9c1b983cf2a4e02b430a87a7104a0d747018fb686bb000c1e7810f02f206a41f386150f4e0dcc412892b045a0fcc560835d06c6112c068895110ba0afa1aec00305e218ec9588c9706aa455432f865d1f0a1b840484349822604520e8c3e703524a1208dcca71956330a087c04307ce0dcc1f983cf02f2043c1b791df07420d72087c00307ce0dcc0e88179079e02e4087831f05520d240d4811b07960d8c7448c97085a1b84104c20900050f2e05c8179045a0fcc1e78ac107ce1af438a83d88693000c30a81790c7219a49f2906d1c7a3edc39e431f845a4cac861410f80060dcc1f9822d057e254408780f323be15bc11e84b5089a10b402e410f80060fcc1b1835d07420bc41b7810f063e10b437082098cba07b60f68002821f000c31c85b1021d074600183e706e608b41f983cf03524a141e58363069250b415f820912a24a141b9822d063e1034001865d226a405441d87cd1d1e3ed43c193c313ba0742206c595278609ec89a90cd24d202421a4c3e7079e0d241ecd3c319350d2634c83488797477c1f983cb0dc201742a3800323be03cc74483e703524a141168179041247a464b823d002e024415f91610ca615321e5c00323be03cc74483e703524a141f9822d0b6e082411e83cb057d082600183cf0c2a05e431c8669278608221e5c0030352325c32f8f84877f331c5d4439d801e492a1c2c1e113410dee03490ee86b70e141bd4233a2aa08cc2be42818a3a166c4c94235801a320c08a41ad86420c6c74041ab9d0a3f8c19c8fe8817f02fc00641998b220d6a0aec15d033237fc1908cb883330ce418d8cc082bb130465e4143822a04dc04b813514c104de1df8ca512ca23b4380860b0ef904d61f48198822b000c09b8add022a207c58141158356297c0a18b01022a0b545664115822a2aec09b8add07ce290c0d5813514bd050e09b81d715b904de0a1813707b2290a0a1cb03055e2c0409b8a430356297c42f8a7905a605740a180d482bb04dc52183b10356297c9fe88cf07b6000ca418a1715f504de08a8abb02f206ac52f813716060b5456681ad16021f9c0ae88cd27fa0ebc54890a118ea2a9a0aec115157604dc58181ad16021f9c0d58a5f05aa2b34175921701aa18dc1e5817920fe41e499e919927024ed409880c70f461c94624839d034230340ae823501ba19644be82811bd20aea1cec1371606) (q (ReplayFast.packedGroup 6 0x1149e181e301e2331412a8ceb089633c426f86c3084a014c03c42138216209203cc573084a06bc27589ab019601e4140405380a606b66dd81ae800f0574225866322121bdca4b831b06723ad4331800722121d2c37b415d8896198c88486dd0dee1be4333949706360ce466181b7035a44ac0ae41ad8672198c18d8cc3036e469426581a70afa06b20dbc1b70ae506b619c831b1986069c12480d503760bec21940d78cc6442422780d70df2134c26586990cce0ed402281e301e21c54225828b0d860e840d581ad0ae603541248212876b44243318e711cf2112c0d680791cd5035e06b83650309057612480d481af442433180d70d420d941c940d782be003c00c8f8d03764424331844f088a014c89881a9112205749a280d687531a644e142139f8a084410941ad83560e8418d821d042506ae0d681aa874339dc0d68fe887271bdc7388e790eb6187a1a8c8e10769086610c8e6500b208747bf421986a23a4410c8e7e86a3085ca02416d86c205b218ecfa31049055e383815728f106b60d68e83063a3f82198c1a704a6119402b8019096642aa195c3651fc10c9e100833507510c8e338932c85f32c14a418b0a85e33fdc41242eda00a40443a7901485bb06ec06282dd092616242c7809705d90b7606281bb02d212140e885890a4e0f9c8dc80e7029e325215ec1a907750a36178809085030d8475842739f623f341088e8a84c713842768ee284930ce4229831b0ab2398210dc1a709bd08560dd82dc826b298c534835114b503e609a80f9042a0abc5864215843603e410a81350436298407c921701aa075c1aa8249000614dc55e4249944603e210dc115026a03e404b835504362c341318abd04920f746cf81f50c1603545828d5b0f2a04040e6426387ba1fe4124c0a51489086e15780f8842b075c0d7413589fe045207cc0f9022a13fc10d8b0b14c2291410a813506aa05a4586421b81f2045427f8b0b14c208541f38354842b4cd44b488d718a503e6052809706aa045427f8b0b148a12f44678a1d01f107660c381a483a714ac373416387de056a076ca35050229f2029c4b3096a015c22d80228077039407683c307da014c16b822d091600ec9669408807708b416b83ed00764b341c940ed8786039416b822d01c209cc510808987860b5c1168273005e37cc37c83ed19f200ea026c2e313a60b82016c7a9149d009e4d581ae803f007c1b28027064e0cac2259040803f001c1b2802720520ce400f4027800e0d9474f8ea50646007e225849e803729ac53481431465001e0ec820108ee11d4884927d1f9206f40268007042200b410d82151fe203c400d851104c607347898ed108ba15cc67b8f8d22561a8c7a78eef051a00c419880ed01120e82003d1091f92001c124922d23f63d3c018801f111e44a421f81bb0ada06a40b186e701e23c4c7688f9d144e009c341866d03a6118417c82bc887f09249168f4f086a151c0b18f128493069c003905306724124264846b006209242b980d50ab23d3a124c007037617dc2bf8f4f02c61f4c789932f20c107661008477000e26fc0dd845f03b20044007846117fa19b421f853f049111de7138693132111d6100927d1d6511ae0d384c909b9117e26d9162886b117c22e866d08690c86229904d06423aa2229c31b06723ada226c6332075111e1d892dc88870fcc428444186e6374c1b8443386360ce43fa4421904a103699d8372881726b402b43d98cea19b467686e922010f2e52a8aa3156226d455543a7859629ba1cec39d08960d9404182f0873b1b847ad820885e30bc41ce912085e30e9c4df805d0a3e06ec0ca815d0bee11d42218cb5001e0bc21d3d153087e0e9c220866d018602421ddc1bb22c90ee61b38a7a876f0b2c52a428d9f923bbc146905e87533f1c82a828d1dd50e8641a888f03ed03be0dd85ed0bce1bc4077858a87371d6c3ac9052872b0f441034389a3ca1d3c3a5905286df0eec412435d950a29b44268a7a86af379459040d9a7ca0362178c19505e205740088da882ff069c0bf90be86ab045427f8ade86a331ec52c433f85ee14f40f24329837652a2192c33f064a410c194902a864b0c6c1929032867f415481b83232095000e2848002863f17ac00142f7aa56000a179cdbf00050bc61db80028517113400141838306000a13ec28b000509d613a800284f71544001426b8ffa000a0ecc1d9000509264198002846f1efc001421f846e000a103c9f30005079650a800283a309f400141cda10a000a0ddc639000506a62d88002831b18ec00141878c7a000a0b4c81f000504b628780028257195c00141218caa000a087c6150005042e10f8002816b000c31d842f0dd1010600186c10c2236d43b18056806b1384355835a8057000c30a8179035208b41e783e70056010405a924d006a549c69a87a717d6042c1f982f1075217bc19f80031a5e32cc0b4865d1b95042e001923d06d6056c3368187088616dc2234035800602d4020802b07ce0f3c0d4817923d20dcc225810b254e00d2085c003079e08b408580b502f200ac1ab844b07ce0dcc0d4804123d2035487c83a282170f9c0bc83a10fd20e6c0c640b58006042c1f3802b03f20dac035806f003201041e781a902f22ebc01ac0d5016a00d41d1410b800600ac030806b07ce07e41b583cf0352549c32e810a8083) (ReplayFast.packedGroup 6 0x314885873f231a010400c8cb103a500d6017832d0002001c0968e8d006a3a5402a87531cfd00d67458e8d1f0a00d473f875b09363a4201cd13304da0efa01ac2e105520a8c13f80351c9e39cc27186b309e207da017c12d0002001c017844b1f0900be01c82e3025a0004003802f1d163fe4800874f0e963ff47ff826524c23de41068fb0805f00e4000802f00ab0b8c170812d1d1a3a543a7874b1d223a4c34787170ece084a01ac05b00aa39cc1508e4e805f04b425d804f005e402c01a834f1dca0d6c03b86a30d5e154c3e59022806b375c01c82e305c208b400082a1054a0724130826508624f0c2ef829b035d00be01c804f05c60b84000842d025a12ec01a8dc71b86046413182a1054a135c87e82610a8610c493d93c3005e551414d81dc82330894225900481af1d4c358407d9d2a087410b8211203a3e0c1628fba807304b40008007007201f405f82d315be2b2408c80d7048d046656f8001000e10b4570812d1f0a031406a862d027609c206bc11101ae1ac4162816e81af047c1a7871727ea4224371407d825a000400384bb1cfe3f347e7804f00fa02de01a8fd680fb04b400380011f0a126c10c91332ada097a01cc12d0002001c2798e7f1f9a3f3c01c8fd71a9e4d648c691328073013c25d80348003112c0008187010600e45ee807d034a0fd49d18097014a0b84279842d23720dc43b4407d81ae020a000c001010600e405b8007254a112c83b842d27464b0c0ac852b00fa06bc099812101aa1094211818506a207c40ea407d834e05e406a83e705c213cc01b82ff00fa46b4a1c407d830a04843e281d480930e8c06a4001a54a00040628082800300e405b80830002108c0b4842501ce0442000c03905c2001c05b842f20ee06bc958858f000226241784001800e02dc83b92c300722f742a984bb010222240004039816e001c0d380390106012408d81bb018a109408c81af031610c4961807d2562455c2c782f30bda052426f80b905c5052636e8d930f3a0b8c02694e50055046604181bb0231046e041811b030e04661fc93070231046e22592a500724e8c0ac8049010602dc00390772586052416b811a8293001c01c80492746056405b808320ee4b0c21781a701aa0b8c184822d278633140d78149054e168c176411b81020c2406a40498072107c17180390896020c0038049030e0fe408d8119016e020c4a8819d20ee10bc538411b87f202dc20f93a30106046c4a8823d054241dc21787670881046e1fc8187010604660d280d788624ac2024c039083e062c0248083016e06bc0158d3501723a2421780ff01ba0dc2024c03927460564225841f000e0124153921510ba1102024ccdd254a02dc20f808320ee10bc961805701ae013436483f30f9100be01793c31b060202000c00103b63b5403b820b041e3e9201cc039000e4a9405b8083258601f44a8849d085e0ae402f879b023603540248119006d046e15c842f0f36001c2c7885107e625aa024c2b901aa012408cc4430f9d0126024818e819303542ad8256816f04b404140278ece163a003c007085e02dc2428027025a069c064805701fe12cc26f83a90dde198c21684830d3e0b8c10c812d034e137c37c8667085e094c08d92a7068a152c189815702320c0c3ad8753042e3ad208dc66302c903260038663090a009c09686c72932058c3318007090a009c36394990d7e19d421780c9031a060a064c007016e121433180270d8e526404f8459086210dc22a86c30d7e20940648121085a07543fd811b0a55032609681a7220e092401181652932027c13b869d05c206bc0648d8306d509260b283cf1935078e38b882483071ba41b8415d8812425c571411b86e203ec07b838d09a102de003812d004e02dc08d815d090e0b8c0c180c521f20e4a0c1c007025a046c01380b702ba121c266842f007e0b8c10c81a702ca060c87c806f0d8e308c704854b00a639b450391c9262206ba0b2c2e307250576228815c82c7107c1c9415d8236009c34f411b890a001a084c423084a0efa06bc2e107f6013204fc11b013e35a41068d8a816f069c003812d016e02c43318483085e12142668053004e43e4a4b805d8b460352029c1bb262e115c1298b48804f001c0d3802f0862020406b84cd0162009c0dd84571691009e04080d704b6001c242805d27860c442888431085e0024017810900a6493c0ae8d35004d05769a7813382d2039a084c0b11a6a116421b8d3d081e009e013837081af0204003842f025a03fc22a845901ad03fe0d380570e2a54da06bc007090a017421884830cc6119495684370a22020469a93c3060a10c409681a701ae12348838023084603fc0d7819f0a86061206bc0810a224f0c1828431085a00bc36e84cb19ea097406b801d0a5604840bf40d79a6a008c06b83eb004d035e0d380d701f6056c0c385f681af34d420781af1c9213cc3834079868e058c1b8405da61201740178007025a069c004842f08624f0c04084d522663314084848d220e36346ca805708b208bc6ce816505c1017698480090b79014e02b8cdd03c5011669a81ae800f49f406b80070d7e0ea41b2804500a6069c26f815f00da3e3422580ee80a7198c884949902be01b400780191f1a06ec20f894905c6281c09940458d4203c46628cf0800f0d9406b8663034e057402e80070d42)))) (q (q (ReplayFast.packedGroup 6 0x108c2128365026600ec00085c121ae044201dc1d70096108c099841d07ce00ec09c8a35043e2a0a09cc09714a100ee04b813914d200ec51941398096270454182eb111628d2099c3e712da10b4060c20106c21b84808404b87e20f9c527804b026647449ff8b15158e0af41b482431509012e06a809707ce29ac527813900962c540eb8b2127fe10b456383c105d60da4445886702da2a1205ec0bd018205a41b2813306c2108c225900506ce2c32099c1d707ce2c84527842d2981030605e8ae9077a04cc06a8ac90f5e04ec0608ae115be10b4237895508e104ce05e8ae9037e0abc5738133014a28fc8e881c8826702f457481bf15be0abc5738ac914b606bc31a81c922ee21f48418133243a040469a8a8c837f02f45748ac915be06fc1b0820103522b8415783c515ce1f7c440894b147e41fc0528d6714b506fe56f836706c208040dac6e1021102f605e8adf0e5e18cc56483e3101625bc4b88871107e06fc0da80a5147e200c41281c522e21de42bd800d2a7207262168ae0838b10b40fe41b586c206d20dfc0bd15920b5452d40bd9006025c05e83e7039204c40e287ab03a6075c0df41d3a40606a4216820123061b840e98d6106ca0c8482c41d38352460c37081ec83930f9c4018097017a108c21281d706ca112c0df81570392079415e86e122121b0c8998e070772478a0e4c09707ce075c21681bf839228f40df8ad083930b545308a63089a29a20e2ca5901a62b3a0dfd1d115ad06ee1b38cbe836b2b24100824483430d9c06684ef0ad5067631984f9100906363f38a128317048451240d787ea076205ec0cb01ad00fe090803f0dce02f20c3c2cf184d020628f808082df06a419f41658e4a0e220b1c3ad0a0502ae0d480aa82b70654638415982f613da0abc1a905ed043e08787a6829318b42ed413387c20a0a08fc11f07d20f6c574411f94b60f74535411b94d6293c1978b14818303041ba8d7e823332b499a402f8f5200ba084c365207d03a60da91b081b746ac113409f95c2027c52340d781aa156c21287c902b60d947958f470eb61d4c3ac8f511eaa443c01840c987f2061c0bd82bf13960e3c1d281fe818710b40e2846108fa4aea05fc419149d02de087822e816b0a4405a8a4f03ea2c5205acd9f058e1dba04fcd9f162902060c3817f055501f65278f7b1465015e02b93e501f23d147a187491e8101de55582cb15c101d627983a7072101ae9b883010185016e1ae8a7480b3144c1464009825a002202acb0d149e0b4420488cd11a641fc49e80550df201643b2875f09ce13940528cd714d5016611d86d306b901562d583d30476081c3bc8b5906b90136256898a809704e42d1810d28de0dd4a074047a1d60ca43cd4041834e441c26f8e03037e1f0c2f3403ba3a2298a01ac6b300b607ca017c5a3208d009e34c818702f617dc0ea8c04801300041918677004e00d401d8009086202049e180411c86080c01781e30309010604880c500020bbc1e487eb0cee010465880470c9224ac03587c9019213d2020c37101d20c1c87f85f10eed00ee01a802700020c8c3f5821906e60dc41a582ef069a00ec0fc804b009a20940208295062a26b487c844b012101360fc87eb0f1a0f3417a81a10862008a01dc03b00020c8c10c87eb0cf619dc7218205005e005c412823905760f3418b8344807700043f5803b1c8600bc412878d0af500ee65090a10df2199a01ac02700020c8c17082e3053e0a6401a80550792345433385a523d61a140fc8370806b19c40d38cc50dba09849e184df0bea3452013c00106461fac33d8677004e0b8417180350dba4f0c15d81af05de251c4124035845a1264a4c81af079e2e4a017c18d0f71009e2258027000219c4218832322660dc41b987eb0cf619dc0d3802f1c8602d44128717057500be1b983c901220dc41168b9307e606842fa805301d5009e000832301020e4a003c0b901fd000602680750002112c003812d086202443498027007601dc3978f8524be00bc01a837100fa3eb4743820d104a016404080e90af501f6279942d017d01de013804d15d20b4c000800700ea10b458a803b025a112c7c280350b563f747f684e11fc100ee026803b16190136000844b000e01d409680910d26009c0c68f850db600bc33a81828077009c56f82d3000e01d42168b05089632dc52280a514c218dc50e88cd20fe41e4a7c933d2702388c06a4027812e009c000844b000e013434987670076108c024403b8d26497c0ad85c127860422013c0750002112c003812d086201343498027012e108c21287671f0a497c1df80810076131c83682dc80eb1b84026c001000e0822020c18d294100e665b8a4e806b00bc1b88373115a0b84171822d07e60bac33e831c805f0004017803505c20b8c01c8431085e013426a8040809b0b841f982e3231a1b6c02686b706c6450406d8055805606ba020d499013e42849e14039854607ec66e842f00ad00d60178001006a00e402081fb03f2012c023842f24bd00e60968001000e00e436081f90096011c24d8f84808f0ac410c404187e644cc1df8075056e1a5435b84ce806b00040968047008200d400384bb00aa09cc027807680ab035c03e40478082001c09684bb00aa453c02384f300ef3f3405b8fce80ab0104096811080830004003842d025a3e1401c8d4f235a) (q (ReplayFast.packedGroup 6 0x1b6a003c431085e112c0968027034e203c004867b0cea1bc466880ff000e02c40118039016a056470c852a8073048401d8027055e10bc09680071e3a03fc058843108960ffc0d3848724fa014c036806f01aa11a4198839f085204d401c864d214e194201cc3ff059601dc082833b147100260138817086204b401c86bf0e820124004837b00d2472410d40098072121c01d83ff004e10c440b86bf0e820124004822d101e10bc1578d6b08ae01b403780eb082a0b0409a8aad146a29ec4c08a8300a2123a024c4690d020e1201cc121004e112c40b8431025a010401c86810e8243d44a880908083009c2258817101e10c4096803b07fe35ac7c2806100be11042c78048807300ec1ff80e5010e08b41be402d889600ec16583b7028a2a82013c365004e2c3401683670896026a016c42d0059009e077802d085a0104013803b109a4ddc4b9884112e243b4319872f0fce05ec0168039018e0d9c020802d00760ffc00689d703c20d9421d80ab0316035c073836d201502ae09884111052035406581a080730d9c1ee803903760354255828a804f010401680a50076037454982d10fce112c1ff81a70952035428f842d004e0304055933b06d9037601d89d70af62af43bc942711a220fc216820108d9010602080b4819f0d9c0f4404180760ffc08f8041161a29ac31a80cf007600b46548a9d05a218d41af8ad905b20bf2067c17900762b1c06782d105962a740158ab2819f048401d802d08960ffc20084a5119a035483f9177032e2b6409892250f861eec41287e7087226741454041805a00ec0208055075e213453082751579015602a802b029e033a02acc5f14a609d45444041807632a40068c1f109a233413e8a60805b040c01d83ff005a03740d7402d8076010462f8055005a4304549402d8242040c01d8055005a112c60f884d119a298483c899b276a149400081e681bb010402a844b00760ffc06e888905be053c0738fed001a213411240dd82f20104081803b00aa00b41ff8825001a0ebc4268a610c6e4c9c2028acf02620fcc06e4041808200ec08183ff035e0e0c41240418076040c02a83ff021a06bc05c814f019e35ec0208ef102210436081803b00aa053c086811194c20edc518410d807618dc8e28c75088e4b7451c83b317b60a3a067c0cf0c6e31d496e83ad153d033e5308a57075a280a020c0550076040c016814f019e10bc225812d07fe078c02040cf94b2033c8e24103814a00ec02a83dd02064ddc397863312ee111c46b8a1d1469040e58281f5148903be514803a80e32c145858acf152618140e34055962a01c45908055014a4744527407180aa2c543f3817b007601c40528a4f03ea32dc1bf83d705a24eb456c8a9d012b4284563407180760a440fa805d814a293a02acb1500760ffc08f805d153a4adc01d8181012a0154590405d80762c5408d805d00e22c8202ec44b070616ac02e407180760ffc08f9482805b0354016807101de040c0b88b048207051c06a40ef80760336530937712ee235c50e8a50816b4adc01d4071805a0354535803b29f241fc466892080bb03940a780e71e123bb201cc0cd26ee1cbc4b9884104f100b6052817b01aa00ec1ff882500ba0fd405a80ef020600e42398071005a41cc3da40b5816a00ea01cc05d07ea00ec1ff8825014a05ec06a80ef020611cc27e80391629040e3f3857b07a242841168ac10f3d03be09087e702f600ec16082d1001a1c5c1e890a10632430c78d80b1061d017606587c900760ffc225805d06e24062070c0a5148d02f60528a4c815f18d4a6d88cd20fe335c469893d07b60b443818d21030e29f2045ca6909b2298a025ca6114d229543998367049d00ee05e803b15be02f401d80e1014a28fc045882515d2012c06a87a9219625bc43888f9015e2b84a9c858717222a32057c42d015d038605e803b01162ba452d84c50096035405e803b011631a4574404b817a00ec0708a5b015e022c5748adf018a1cbc025800114e9038609080bd0076022c574817b02a624c40638adf0e5e20943f380e103ca44c40ab87a3095611240ce40e1817a00ec057808b018a02944128ae915be1cbc51f893102a60fd40bd8ae103fa043407080dd01ce446c8e681291e1d03761e682eb0fce0374850925703320aea070cae1021a181c0fe8ab727e21e149d6837f23e502be1b2844b017a00ec56f8367013708041b086e1207d022e05e803b15be022c10086e106ce0d841b2844b207d022e05e803b0116040c0d7808b017a00ec096810301c21f0407780af013611541578ae721d61fa40bc8111096a12cc05b8741156e00ac00693a514e9044609081a7043617dc29283a8813704843e080ef018a069c09682af21d61fa494a81af1cda086c218809b21b903be06281551b4902be05e803b0116040c077814d015d03be09080bd0076022c06281a7020643ac3f480ef1cda02ba081c2af0ee638040528f8e81c3048406281a721d6038407282b3085e1e6c4cf810303bd022e2258121017a00ec53a8001055e2b9c3f08adf064619dc36980d5034e022c2168ae10b3214741e286051c2a384c82b853122f6092c47b408b866a117411f403b82d200ea025c1210a4a1eec161403b889600ec06a804b0f52025c1f392171466075c1b28a6923a2298c045896f2196298201dc44b03ae) (ReplayFast.packedGroup 6 0x4ec3d785a3022a0e1c17482e7004e02cc48189012106243c4a593351aa21f7420986cf106225043c480078a5a001a013c2e705d20e1c0de800102761ebc2d181150d6614e444789430032009c10086cf006a249c316891112ca241c4a99335271e1e246a84027892e1d7200cc001022a044c27f8034801f2ac400082e115061a5c36981eb0361001e0008115001e001c1ed82af00321024469893d004e0a7421380a91a1a2b12013c001001e001c15780190812233483f94f901aa045430180c5003e2b5c3e090eb0e4a0484000907f29f203541ed811501f20ab417c40238efa2c2a00fcd671615006600782af0011001e0078007055e29a2007c007001e0334535401394aa0edc3a18df4801f003c009803300262a12007c013001e2a1463a8a6e801f003c0098a830fce05e41ff8a850032007c850805a803f0ffc0158c5f06e60a5a009c001001e16ac1ff82d3143a233483f90790026007c00c82e0803f112c00ec0f9065500661f9817905c608b401582eb06dd004e0098ad91ace2c32009c2d51851003e95b8007814a001c1578a4d196e00261698a82800f0294003800d02f600240078a4f164207d43f3837f05224eb404a400f82420fd4000811507ba07d4009800f0349004e0988153059a0352004c009149e368c56c400987ba07d451e800905a628d2007c0c713aa2912004d2ff1489001e0528001022a094452682af149e4f2c52240018076009c0008007055e0034168842d001202940078b13196e2932007c001000e00343818009014a10b401d82d102ba38145234009800e10b401d8001004e003416882af28ee022ca5a88cf210600243818ae3015e2c12004c03b0002112c0138007055e51dc00682d1296a233483f83db085a00242178b0b0bba18046af8131008e0352004c001004e00341578009001e1c0c56b400980760004013800d05a20abc20488cd20fe01c41eb8d6700120294045400f80760004013800d05a20abc56b815d15a1002601d8001004e0abca3b800d05a2101c46788710012520c6798a4680130004013800d055e0f92003c00702f605e405a4007807600040138365001a0b4422583ff000e0abca3b8009001e0f541fb83fb080e234c100893d00961774381833d019e1e82007c1210896001c1b2803b07fe009c00082af001a0b4400480b5087210ec370800f01aa11ec048803900fe399c407806100261c6c37782bf05be119a009c325066a0592007c12108721fa428f9131057a05fc37384b3012233ac1998f150185002609081a7087210ec3f480a50dc200740f681ab08d20b7c28f8081023a08ca003c0830002009c006844b0dc2002404884d3055e007c38180068013009c157808300020034003870300d6007a003c44b0dc22c2c1b3820106c20422000c121004e1fa400380190046000400491590ae615fc40c838b072e0e6407881b709f500260118019000e10d400c80070002112c013803b07fe00b4009800f008610f40878215001200da016c019000e000422580230dc211149b8866d0aea0d841b28165096d0006090844b004e001c011803b055e00644078f8d02be01b4194858d0002146c53e8a83049a209a011c0070dc2112c0f680070105006600386e1024200ec1ff844b004e001c00c802301aa00e40f6910919ee15cc234847b1f1a0fdc1fd802d0bc603542258327296100e606a844b23de10ec8c18201031d008e09081d1244a3c54230815f07b233b4022401986ca001c013844b00760ffc370880f19ba10ec21c8333012200642a08d35003b494c0d7401982420c943f488ad00ce0d840b24007885a009c01d83ff000e006400e87e921d6008c01b8813055e06bc88d8d83107100de67681ae803b048400c8cdd004e10bc374801d0047001c0be8027055e34d41e7802301ea24aa00ec03b01aa007400080ec803b048400c8027000e05f409687e900760ffc294832303aa061407487868033001c00c801302fa00742258027025a0abc3f4803b07fe203c40b8039008202e40d680d5255a01240d1805101ee03f413380370eb6014c185818e80a7036c1e48a7f1a7901460908007004e1fa4020817d0dcd0126090817d01f61b9a020c121004e1fa415780070896203c40b8039025a00ec1ff842f0f3203fc3cd90f50d7e038c0488041091a162406a80492356089c07985a31a6a118c78840498032004c00e80b725620a140d74041824205f401382af0fd2112c0d384cb03aa39b407b80fb01fa0354113826f111a46aa01cce4305ea360c3914007804e10bc01c8041000e002467680b4800f00e400384cb004e069c0ac80b4808300ec0138039000e132c1ff81a7008205640d74041885e009c024879b045a112c40b880f000e0abc2f8876d0eea14946f6892b01aa46ac13480eb008208f41134049804e112c407800709961c3c0d387411c861afc020912701ca163c295815880730484003870f085e009c15787e902f2029469a81d5227e002401c8ded0e82039435f80408073048401386e90216008e01d83ff014a04d41ed83cb05961024466907f1df60be2004cff70ee1001e090842f004e0abc01d83ff000e33743748009026a0f6c05a80b91a6a2ab4080802310323fdca3780d480470b841204009824210bc01380070862112c09687e919da3fdc3b8846902fe008c67e80912042))) (q (ReplayFast.packedGroup 6 0x407c8115141a0d0415a81ff05820eac8348b0b094229a200ac0010029003e000800f002b0af43708058801f04843f3851f032a0004007801502f60c7c1fa893102a617dc3dd80211c22162c25c93d101f219bc1b2816f24fa38dc8f2816700ad00561ff81af02420ffc00782af0fce147c0ca817907a614dc2fb8015040e1e2c3c880bb0dea4f9409083ff023e147c0008115002e015491f93cb119a266c5304017824205e428f8a6b158e2c341d681630c6a286c559813107e6211c4e3809306a60afa00ac6ed0d321a24205400f8012002c52c8003055e2b62001c001001204540518003147a14dc55a400b801202941578a3d15b20ec48608ace8013000408a832d07ae003c004801500320abc00f80a5002e002c3e38ba100624cec3d580bf0ff22b1a005c121065a002c06a8015001200641578001001e06a428f8023002e009c083801f05b603e43f3817b0bee0f4433a8455287a1624851896b0192053c090814b02a205ec3f38359286a1e540e683652512402a013c1210a3e06a44e391bd0b15005e09080190012041c000800b01aa005428f82af003e06a416d80f9014a1f9c0bd85f707a219dc33d878b21ae09ac25384b9039a049c00b89d91a2a0fe40a7836506b205bc36f8ea6803f0ffc00580d50012005400c82af065a4adc29b802b01ce007a011c00104020d841ce86e120a5007e157853706da00ac00080f9029e0d9480540198242003400c800107fe002c06a80150a3e00243f38107001e0cb495b81790a6e17dc1b680f9003e1bb434c871c803f0d948044019800204541eb923f119a41e41288009014a0abc52793771489005600487ef000e005453180a5148e55a446682af20f2028458a401580121fbc00382d50065004e0038b12801300040048115014a00540078001022a29343059569119e23ac01140098002045400a8a69001241ac466907f003d003e00081150e02004c2e1860b003229340528a6905aa45dc9ae800e8033000408a80130c16170c382800d0df20f5c19683d1040e0abc3bc8019267600b401480a5149e02fc0138a3a805b0b544f18c8880530f5c5358a570f56009e9c083ad27d500660008115055e004c3058701000e2c5452382d50051004e00081150e0a003438080070df20f5c00c800f05aa1eac00983c9004e081c99d877914c602945239569119a234483c883f2836201a013c2d514d2029478e8f211615004e0008019001e0b5408a870107ae004c5628a690ff202f2009c0010032003c16a81150e0a003438080070df20f5c1e8820700262afc53187f901c1004e3bc832d07fe0db416a800b01aa004c0158027146608ac52b40278f1606a418c93d5027a05bc068401380020f5c08a8013014a00b43fc82c7004d00b651d8877153d009e1eb8001022a0eb43fc82e708120a2451c401385aa004a007c001022a1c1400683d7001e009c1578ac70ff2293c01580a5156629ac1658192804f000408a8705001a1c041eb8ac50ff2293401580a5020a2ac40c98a68801f000408a8705001a1c0400386f9001603541eb83c9001e1e8c01a8b131642009c0d487e90f7a1edc1fd802d039a1e5c0e1879b199217d4495808f05ca0c346918337193a4c04092402d800e2c4c000802d0229009e0078001022a1c140068701000e1be400580d516262c845588027005b04040918a4d169655a2013c1210f6e1ef43f4851f032a0f240008115039a1e5c0e1823101f22c2c2568733033629a40bd80a507fa0364149803f0945003e00081150e02001c37c83ff001603541eb803516262c84a568027149a55a46bc88cf11a60274438889b138a04040e68797005a0414007402d8f36042a007c001022a1c140068701001d009e00580d50002045438080071626147c382800d19d602940328a69020a19442bb401980020454382800d0e02001c37c800b01aa22ec4689569004e1eac9878e2508120b041658037005a006201bca3b00562a7a016d179005a00d45588947164100d699d8033855e2c52016ca4d055e293a013c8bb11a200b49878026805b22ec46888b712961de43ec875720d500a60528a62804f000445d88d1022a1c0400386f90016035471280198756081c78e8b13046e2b12005c01907ae002c1658027000e1ebc000813b1c36168c08a8f53027e0ddc0e082e903de15e446688d1045220fc6a887dd0d9e322a00cc00b05960062013c00103120452005c00102761ebc1eb81150016386c0c48007001604ec3d785a307ae009c20188cd11a222dc480883f1ea604fc0598d5126c61f7417485390d9e224a013c00b07ae0ddc7a9801991762344835400b800204ec3d785a307ae045416982d1004e00641bb83ad07660ec47a98007117222fc45b88eb121221ac4a580b302d6338423887dd0052013c3ad807b1096214c43081170986002c05340198f5e00042d183d7022a00642e585d10baa175c25785011206242c48090831182252c99a81911ea635443ee841305d21b3c0038d311915006601387af0b460f5c00c875113d9009e169800102761ebc2d183d7022a1bfc37e87570fba252c45b89011ea604fc05981c105d21acc3358538803304ec3d793e71abe0b4c09d87af0b460f5c0138f53117222fc45b8909129602cc2388413003200d40a4862d211e15940bb808d0ba620da013c1bd0002) (q (ReplayFast.packedGroup 6 0xbc97b847e8013048400388ad0002112c09580050006045456f872f0c66002452d80a5147e182c09b8b8115ce2a343f383d100160b6c006896f12e621c44208b87009a2adc22489ab0b162b240cf85e105ca07fa006c1210016000c003800914b6112c00290cb27ba1e8c9f48ac88017000408a80070006002452d80a5147e182c0b980050c6612b43f1851b0a3e22742ec8ae112de21e40e7400982420014319872f00020454256844b000e1f8c001817526f2034c4b7897302622104026844902ae162c570851b2791001e0908001022a025c1f380090c16001c002880303ae006c16a921715ae035400580c516160d5c2568b8117ae0f7c4378bf113e1002e000834906c2080422581b48013001c0eb8a4c800f00040028803022a1fbc38081430c12006c003838128ce1cbc5224007800a000440187ef0036050c16a8a3d138221c4841823517e201f2002c001022a001400381d716421c041f38423084a112c5278d8f129e4ffc20d809d06f2258c56381010112226434b8ab3150a072c16486d3044201cca3c400782d200160018001022a2ba41aa8adf095a0abc573800701aa001400480a500150016000811500062b9c4ae8c13129e001451f40098006296c83f80030002001c06a8115055e2b9c304870115be19841ba80090fed001e000811500060abc5738adf095a0d54003800b918e28fa003c001022a000c1578ae70c121c041aa800b15c207f41e287f112ba258c4b2907f11f623b400380c5001a1c7c008400d82f2000c56f87e9014a296c31a91771b56004c564400b8002045400182af15ce18243808adf0352147c0528a5b0c6a002c48a800d013a02b4874816111d25224564400d8006000408a8ceb0056105c551400b8006000408a82af15ce18243808adf182600264b288ed0ef9001e00081150c121c041a484be800b000c0528a5b000204545738609000a2adc01588d9154630bc4ae4005800605e40528a5b000a2b84000811515ce182438087e919d6048c003887d10fe420c45d8ca50fe20dd41bb87791ea62b247d1825b0e6d001e0018a5b0366518c8508aa2800b000408a800315ce182438087e9078a122469c87f1156e2b244ae90a120fe518c551400380020454001800f000a002c0018001022a1fbc0038b15001200349e58b048013002c00187ef000e2c540048ad10fce003c00083ff022a005404f8a4701aa182c05195671ab6298c466846302f624c4452818d2142031c11191fd1555005600580030fde001c58a800915a21f9c0bc80a514c631d45558013a14200aa007c00b0006002400083ff022a0b04168800d0282003c3f787e7000e2b4403b8b1521420f7455f802b0ff2291a007ca290017000c0048001022a0abc00983b3266a259c4b4884311ae002c568919f147a02949fe8a588017000408a8003055e004c99a89671086002c168800d0e020b0401282cb05a61fa41ff8a7d233e003c51c80a50795003e850802b1469002e0018001022a001608c80128007112c00180d5000a0b0425885a307fe002c15782e3001e1de40048001022a1024467887121064cd406f8a69014a293430589c5170e04043398ac4801f0b04000811508122d644679083266a2a0a005c0050582000c06a800107fe0454412800f001a002c1e8933b040e1de401e8063158e29ac0528c5b149d002e00180d5000a0b041ff8825001e003400585a300121a243ff8ba104b2148413d8101223e1dbc56c8a6b07ea05ec560400f800204541d78251037251c400740058002000c06a85a3022a001411d82d1075e1c1412881b928e23fac38f82af001f017453540058002000c06a85a3003a001400180d50b46003c1cd8109000a000c06a85a307361d5c008c3652081003e000800301aa168c00787510eb6004497b8365208500461b29043208e1f442c19044801f00040068141000a000c06a85a307fe404470b837106e6428403a4005801649a4365800506ca000408a800301aa168c8098705001a1bf437f87010a5a40143ac840911a2004441f8412800b000400180d50b460d9400280f9208100161b2800100060354365852d022a1c0438286ff0dfa0014007800d0023168c46688cf11a241fc438883f29f21f7c3ee87790f4a0e540008115136e29a441880a5128229341438788801f000408a870107fe28742068a82800b000408a8705001a03542d183ff08261eb44a5895720fe41e446b94f927061024160875909d2411c91a880f06860014412831914d5002e1b2800b0d721adc000800301aa168c1ff88ad001e179486682af01f203542d183ff200a068c017837106e601e454282eb25820b4c7f0400f82421ad433a866d002200540079004802b048435a86750cda1d2c00790148023048435a86750cda404c007c1830841002e000800301aa168c07c800b06ca40fc369800f208647940f382af2199003e35f80848017000408a8365078d000e09080090002147c00780110b121f0c3de8ad9002a000c0058a58802b0484007851f000200442c487c30029004622a86b9057a0162007c3ff115a003c00880158012000456b80df12ca23b408a86090e021df4567401180020ffc007801501f2147c0ca88250fd243ac3e0815b08560fdc3b987250de238440e884b90e82004404c8017003200048f8401986ca44ea00bc1210262) (ReplayFast.packedGroup 1 0xa001c0018adf0e5e00041aa800901aa18bc1b2844b022a247c4b98841025e013406384490b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40030 : (runProg 6 (evenMask 217) (s40030,get4 s40030 0) p40030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R Z7701 u28 28),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R Z4391 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5448,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2333 45),Z6608,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3464,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1154,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨(R u98 Z1845 98),Z5788,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6821,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R Z1330 u28 28),(R (R Z4874 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2035,Z6106,Z2035,Z2035⟩,⟨(R u56 Z2748 56),(R Z7240 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z671,(R (R (R Z3985 u8 8) u72 72) u84 84),Z671,Z671⟩,⟨(R u29 Z1474 29),Z5216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨(R u60 Z2959 60),(R Z7517 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3306 128),(R Z7725 u28 28),(R u65 Z31 65)⟩,⟨(R Z1015 u28 28),(R Z4590 u103 103),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u128 Z1650 128),Z5525,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2365 109),Z6646,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z264,Z3528,Z264,Z264⟩,⟨Z1180,(R (R Z4814 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1861,Z5962,Z1861,Z1861⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6856,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,⟨Z1354,(R (R Z4903 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z7318,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4015 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2250 60),Z6462,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2998 u124 124),Z7559,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z7798,(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4758 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5608,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u109 Z2421 109),Z6683,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3579,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1201,(R (R Z4832 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z1946 u34 34),Z6006,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2614 113),(R Z6971 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z528,Z3842,Z528,Z528⟩,⟨Z1389,Z5103,Z1389,Z1389⟩,⟨(R u98 Z2171 98),Z6246,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7371,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4047 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6501 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3044,Z7599,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7834,(R u65 Z117 65)⟩,⟨Z1132,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1132,Z1132⟩,⟨(R (R Z1814 u97 97) u103 103),Z5691,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2490 49),Z6773,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3647,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4852 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1983,Z6050,Z1983,Z1983⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7114,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z564,Z3875,Z564,Z564⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R (R u56 Z2864 56) u64 64),Z7495,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4206,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5381 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2316 109),Z6570,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7660,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),(R Z7707 u28 28),(R u1 Z8 1)⟩,⟨Z988,Z4442,Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5472,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4800 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1849,(R Z5795 u103 103),Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z6826,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨Z1337,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨(R u56 Z2044 56),Z6120,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2759,(R Z7245 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z3994 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1483 29),Z5228,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,⟨Z2971,Z7533,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R Z3314 u120 120) 128),Z7771,(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),(R Z4642 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z6658,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3540,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1184,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1184,Z1184⟩,⟨Z1869,Z5978,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6861,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3773,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1358,Z5066,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6178,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2790 56),Z7336,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4023 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1499 93),(R Z5277 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2257 12),Z6470,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3005 60),Z7571,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7803,(R u1 Z89 1)⟩,⟨Z1114,(R (R Z4762 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R Z2457 u16 16),Z6694,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨(R u56 Z1208 56),(R (R Z4838 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u98 Z1951 98),Z6014,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2626,(R Z6986 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z550,Z3856,Z550,Z550⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨Z2178,Z6270,Z2178,Z2178⟩,⟨(R u56 Z2841 56),Z7377,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4143,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),(R Z6506 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),Z7618,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,(R (R Z4782 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1823,Z5718,Z1823,Z1823⟩,⟨(R u49 Z2498 49),Z6799,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3671,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1990,(R Z6060 u28 28),Z1990,Z1990⟩,⟨Z2705,Z7148,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z580 12),Z3879,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1440,(R Z5196 u84 84),Z1440,Z1440⟩,⟨Z2214,Z6380,Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z7503,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z936,(R Z4265 u84 84),Z936,Z936⟩,⟨(R u29 Z1569 29),(R Z5402 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7667,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3243 128),(R Z7712 u28 28),(R u65 Z20 65)⟩,⟨Z995,Z4506,Z995,Z995⟩,⟨(R u128 Z1639 128),(R Z5483 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2357 109),Z6624,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1170,(R (R Z4804 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1853,(R Z5821 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z6833 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3737,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1344,(R (R Z4884 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),Z6138,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2777,Z7275,Z2777,Z2777⟩⟩,⟨⟨Z724,(R (R Z4002 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2240,Z6436,Z2240,Z2240⟩,⟨Z2989,Z7541,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,Z7777,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1751 98),Z5557,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u45 Z2395 45),Z6666,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z283,Z3564,Z283,Z283⟩,⟨Z1192,(R (R Z4824 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u45 Z1885 45),(R Z5986 u28 28),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2590 49),Z6867,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z3806,Z512,Z512⟩,⟨Z1380,(R (R Z5080 u84 84) u103 103),Z1380,Z1380⟩,⟨(R Z2157 u34 34),Z6200,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u56 Z2796 56),(R Z7346 u28 28),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4029 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R Z5291 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2269,Z6478,Z2269,Z2269⟩,⟨Z3015,(R Z7579 u28 28),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,Z7810,(R u1 Z99 1)⟩,⟨Z1119,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1119,Z1119⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨(R (R Z2461 u16 16) u64 64),Z6752,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z321 u8 8),Z3616,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1216 56),(R (R Z4842 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u98 Z1961 98),Z6022,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7022,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z556,Z3861,Z556,Z556⟩,⟨Z1400,(R Z5130 u103 103),Z1400,Z1400⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R u56 Z2847 56),Z7386,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z906,(R Z4159 u103 103),Z906,Z906⟩,⟨(R u93 Z1535 93),(R Z5356 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),(R Z6514 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),(R Z7636 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,⟨Z1140,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1140,Z1140⟩,⟨Z1827,(R Z5730 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2508 113),Z6806,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1292 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z6078,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z7165,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5200 u84 84) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z7507,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z957,Z4318,Z957,Z957⟩,⟨(R u93 Z1583 93),(R Z5423 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),Z7673,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R Z7716 u28 28),(R u65 Z25 65)⟩,⟨Z1002,Z4527,Z1002,Z1002⟩,⟨(R u80 Z1644 80),Z5492,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2361 109),Z6634,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1175,(R (R Z4808 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u98 Z1857 98),Z5862,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6848,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z491,Z3759,Z491,Z491⟩,⟨Z1348,(R (R Z4892 u8 8) u72 72),Z1348,Z1348⟩,⟨(R (R Z2082 u72 72) u120 120),Z6148,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2781 u120 120),(R Z7309 u28 28),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4009 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),Z5257,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2245 60),(R Z6450 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2993 u124 124),Z7546,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3325,Z7785,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1091,(R (R Z4754 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u98 Z1755 98),Z5570,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u109 Z2409 109),Z6678,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z1197,(R (R Z4828 u8 8) u72 72),Z1197,Z1197⟩,⟨(R (R Z1920 u97 97) u103 103),Z5998,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z6876,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3827,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1384 u28 28),(R Z5087 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2161 u34 34),Z6214,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2828,Z7362,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4042 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5314 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2290 u76 76),Z6486,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3038,(R Z7583 u28 28),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,Z7821,(R u1 Z103 1)⟩,⟨Z1125,(R (R Z4772 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1801,Z5671,Z1801,Z1801⟩,⟨(R u128 Z2478 128),Z6767,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z326,Z3620,Z326,Z326⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4848 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u98 Z1967 98),Z6036,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7095,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z3866,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1405,Z5158,Z1405,Z1405⟩,⟨Z2199,(R Z6358 u28 28),Z2199,Z2199⟩,⟨(R u56 Z2856 56),Z7489,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z927,Z4183,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),(R Z6522 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7641 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3458,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1145,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1145,Z1145⟩,⟨Z1837,(R Z5767 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨Z2003,Z6086,Z2003,Z2003⟩,⟨Z2734,Z7203,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3978 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5207 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2224,Z6404,Z2224,Z2224⟩,⟨Z2946,(R Z7513 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z979,(R Z4338 u103 103),Z979,Z979⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z6602,Z2329,Z2329⟩,⟨Z3183,(R Z7697 u28 28),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R Z7703 u28 28),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),Z4422,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5455,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2334 45),Z6610,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3465,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1155,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1155,Z1155⟩,⟨(R u98 Z1846 98),(R Z5789 u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2522,Z6822,Z2522,Z2522⟩⟩,⟨⟨(R u12 Z460 12),Z3718,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1333 u28 28),(R (R Z4875 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u56 Z2036 56),Z6108,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2749 56),(R Z7241 u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1475 29),Z5221,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,Z6418,Z2232,Z2232⟩,⟨(R u60 Z2961 60),(R Z7518 u28 28),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7728 u28 28),(R (R u65 Z34 65) u97 97)⟩,⟨Z1042,Z4599,Z1042,Z1042⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5526,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2382,Z6648,Z2382,Z2382⟩⟩,⟨⟨Z265,Z3531,Z265,Z265⟩,⟨Z1181,(R (R Z4815 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1862,Z5966,Z1862,Z1862⟩,⟨Z2575,Z6857,Z2575,Z2575⟩⟩,⟨⟨Z504,Z3764,Z504,Z504⟩,⟨Z1355,(R Z5057 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6158,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2786 u120 120),(R Z7321 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1496 93),Z5272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6464,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2999,(R Z7567 u28 28),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3337,Z7799,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1111,(R (R Z4759 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5610,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u109 Z2424 109),Z6684,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z298,Z3589,Z298,Z298⟩,⟨Z1203,(R (R Z4833 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1947 u34 34),Z6008,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2615 113),Z6974,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z530,Z3843,Z530,Z530⟩,⟨Z1390,(R Z5107 u103 103),Z1390,Z1390⟩,⟨(R u98 Z2173 98),(R Z6250 u28 28),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7372,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4126 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5322 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),(R Z6502 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7605,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,Z7835,(R u65 Z118 65)⟩,⟨Z1133,(R (R Z4777 u8 8) u72 72),Z1133,Z1133⟩,⟨(R Z1815 u97 97),Z5692,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2493 49),Z6794,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3649,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4853 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7120 u28 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z3876,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1410,Z5182,Z1410,Z1410⟩,⟨Z2211,Z6372,Z2211,Z2211⟩,⟨(R (R u56 Z2865 56) u64 64),Z7496,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4246,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2317 109),Z6572,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7661,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3235 u64 64),(R Z7708 u28 28),(R u1 Z12 1)⟩,⟨Z990,Z4446,Z990,Z990⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5479,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,(R (R Z4801 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1850,Z5800,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6830 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3724,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1341,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1341,Z1341⟩,⟨(R u56 Z2047 56),Z6122,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2768,Z7265,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z3995 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1484 93),Z5233,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨Z2978,Z7537,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7772,(R u1 Z38 1)⟩,⟨Z1065,(R Z4647 u103 103),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5540,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),Z6660,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3542,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1186,(R (R Z4819 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6863,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3774,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1359,(R Z5073 u84 84),Z1359,Z1359⟩,⟨(R Z2133 u97 97),Z6186,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u56 Z2791 56),Z7341,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4025 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6472,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3006 60),Z7572,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7804,(R u1 Z90 1)⟩,⟨Z1116,(R (R Z4763 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1770,Z5623,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6696,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z316,Z3613,Z316,Z316⟩,⟨(R u56 Z1210 56),(R (R Z4839 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u98 Z1956 98),Z6016,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2628,(R Z6987 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z551,Z3858,Z551,Z551⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨(R u98 Z2179 98),Z6272,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u56 Z2843 56),Z7380,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,⟨(R u93 Z1532 93),(R Z5333 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),(R Z6508 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),Z7625,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R (R Z4783 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1824,Z5719,Z1824,Z1824⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z406,Z3672,Z406,Z406⟩,⟨(R u93 Z1281 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,Z6066,Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z7152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3880,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5197 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2215,Z6382,Z2215,Z2215⟩,⟨(R u113 Z2921 113),Z7504,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,(R Z4266 u84 84),Z941,Z941⟩,⟨(R u93 Z1580 93),(R Z5407 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7668,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3244 128),(R Z7713 u28 28),(R u65 Z21 65)⟩,⟨Z996,Z4510,Z996,Z996⟩,⟨(R u80 Z1640 80),(R Z5486 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2358 109),Z6629,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1171,Z1171⟩,⟨Z1854,(R Z5822 u103 103),Z1854,Z1854⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6834 u28 28),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3741,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1345,(R (R Z4887 u8 8) u72 72),Z1345,Z1345⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6140,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2778,Z7278,Z2778,Z2778⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4003 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),Z5249,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨Z2990,Z7542,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z7778,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R (R Z4751 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1752 98),Z5558,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u45 Z2396 45),Z6668,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z290,Z3566,Z290,Z290⟩,⟨Z1193,(R (R Z4825 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R Z5988 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3811,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1381 u28 28),(R Z5081 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2158 u34 34),Z6202,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u56 Z2797 56),(R Z7347 u28 28),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4030 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5297,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z6480,Z2270,Z2270⟩,⟨Z3018,(R Z7580 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,Z7818,(R u1 Z100 1)⟩,⟨Z1121,(R (R Z4769 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1791,(R Z5664 u103 103),Z1791,Z1791⟩,⟨(R u80 Z2470 80),(R Z6753 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z322 u8 8),Z3617,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1219 56),(R (R Z4843 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u98 Z1962 98),Z6024,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7029,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z557,Z3862,Z557,Z557⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨(R u56 Z2850 56),Z7390,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z907,Z4162,Z907,Z907⟩,⟨(R u93 Z1536 93),(R Z5357 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),(R Z6516 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3055 60),(R Z7637 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨Z1142,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨Z1828,(R Z5731 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2510 113),(R Z6807 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2000,Z6080,Z2000,Z2000⟩,⟨(R u113 Z2720 113),Z7176,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5201 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2221,Z6392,Z2221,Z2221⟩,⟨(R u113 Z2934 113),Z7508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z959,Z4322,Z959,Z959⟩,⟨(R u93 Z1590 93),Z5424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7674,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3293 128),(R Z7718 u28 28),(R u65 Z26 65)⟩,⟨Z1005,Z4531,Z1005,Z1005⟩,⟨(R u128 Z1645 128),Z5502,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2362 109),Z6638,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3512,Z244,Z244⟩,⟨Z1177,(R (R Z4811 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u98 Z1858 98),Z5935,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z492,Z3760,Z492,Z492⟩,⟨Z1349,(R (R Z4893 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R Z2782 u120 120),Z7311,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z750,(R (R Z4010 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1492 93),Z5259,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2246 12),(R Z6452 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),Z7550,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7789,(R u65 Z66 65)⟩,⟨Z1095,(R (R Z4755 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u98 Z1756 98),Z5571,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 Z2411 109),Z6680,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1198,(R (R Z4829 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R Z6921 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3828,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1385 u28 28),Z5089,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2162 u34 34),Z6218,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2831,Z7364,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4043 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5315 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6488,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,(R Z7584 u28 28),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,Z7825,(R u1 Z104 1)⟩,⟨Z1127,(R (R Z4773 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1811,(R Z5672 u103 103),Z1811,Z1811⟩,⟨(R u80 Z2479 80),(R Z6768 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z340,Z3642,Z340,Z340⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4849 u8 8) u72 72),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u98 Z1968 98),Z6038,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7107 u28 28),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z3868,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1406,Z5163,Z1406,Z1406⟩,⟨Z2203,(R Z6360 u28 28),Z2203,Z2203⟩,⟨(R u56 Z2859 56),(R Z7490 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z928,Z4187,Z928,Z928⟩,⟨(R u29 Z1556 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),(R Z6524 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7652,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3460,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1146,Z1146⟩,⟨Z1838,Z5773,Z1838,Z1838⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z4869 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨(R u56 Z2736 56),Z7207,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3979 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),Z5210,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2225,(R Z6406 u28 28),Z2225,Z2225⟩,⟨(R u60 Z2949 60),(R Z7514 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z980,Z4342,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5438,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2330 45),Z6603,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3195 128),(R Z7698 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3232 u64 64),(R Z7705 u28 28),(R u1 Z6 1)⟩,⟨(R Z985 u84 84),Z4426,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5456 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z6612,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3488,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1158,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1158,Z1158⟩,⟨(R u98 Z1847 98),(R Z5790 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3719,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1335,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨(R u56 Z2038 56),Z6114,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2750 56),(R Z7243 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3990 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),Z5225,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨(R u60 Z2962 60),Z7531,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7769,Z35⟩,⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5530,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2383 45),Z6654,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3536,Z267,Z267⟩,⟨Z1182,(R (R Z4816 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6858,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,Z3765,Z505,Z505⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6162,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R Z7332 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z776,(R (R (R Z4019 u8 8) u72 72) u103 103),Z776,Z776⟩,⟨(R u93 Z1497 93),Z5275,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2254 60),Z6466,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3002 60),Z7569,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3339,Z7800,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1112,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1112,Z1112⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5611,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2435,Z6690,Z2435,Z2435⟩⟩,⟨⟨(R Z299 u72 72),Z3591,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u56 Z1205 56),(R (R Z4836 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1948,Z6010,Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R Z6984 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3847,Z531,Z531⟩,⟨Z1391,Z5108,Z1391,Z1391⟩,⟨(R u98 Z2176 98),Z6258,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7373,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4138,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5326 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),(R Z6503 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u124 124),Z7606,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,Z7844,(R u65 Z125 65)⟩,⟨Z1134,(R (R Z4778 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z1817 u97 97) u103 103),Z5707,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2494 49),(R Z6795 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3651,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1254,(R (R Z4854 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1985,Z6056,Z1985,Z1985⟩,⟨Z2681,(R Z7124 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z569 12),Z3877,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R (R u56 Z2866 56) u64 64),Z7498,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4250,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5396 u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),Z6574,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7662,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R Z7709 u28 28),(R u1 Z18 1)⟩,⟨Z992,Z4462,Z992,Z992⟩,⟨Z1637,Z5480,Z1637,Z1637⟩,⟨(R u45 Z2339 45),Z6620,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z4802 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1851,Z5805,Z1851,Z1851⟩,⟨(R u49 Z2531 49),(R Z6831 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3733,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1342,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨(R Z2052 u8 8),Z6134,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2769,Z7268,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z3998 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨Z2979,Z7539,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7774,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4666,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1749 98),(R Z5551 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u45 Z2393 45),Z6662,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z281,Z3547,Z281,Z281⟩,⟨Z1187,(R (R Z4820 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u45 Z1873 45),Z5982,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),Z6864,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3801,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1360,(R Z5076 u84 84),Z1360,Z1360⟩,⟨Z2136,(R Z6190 u28 28),Z2136,Z2136⟩,⟨(R u56 Z2793 56),(R Z7344 u28 28),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4026 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),Z5283,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6474,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3007 60),Z7574,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7806,(R u1 Z91 1)⟩,⟨Z1117,(R (R Z4766 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1787,(R Z5630 u103 103),Z1787,Z1787⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6720 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z319,Z3614,Z319,Z319⟩,⟨Z1212,(R (R Z4840 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u98 Z1957 98),Z6018,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6988 u28 28),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z554,Z3859,Z554,Z554⟩,⟨Z1395,Z5125,Z1395,Z1395⟩,⟨(R u98 Z2180 98),Z6274,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u56 Z2844 56),Z7381,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,⟨(R u93 Z1533 93),(R Z5347 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2304 45),(R Z6510 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3050 u124 124),(R Z7634 u28 28),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1138,Z1138⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3675,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z6070,Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z7154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3881,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5198 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2217,Z6384,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z7505,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z953,(R Z4306 u84 84),Z953,Z953⟩,⟨(R u93 Z1581 93),Z5419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7669,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3245 128),(R Z7714 u28 28),(R u65 Z22 65)⟩,⟨Z999,Z4511,Z999,Z999⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5487 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2359 109),Z6630,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R Z4806 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u98 Z1855 98),(R Z5837 u103 103),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2552 113),(R Z6835 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,⟨Z1346,(R (R Z4888 u8 8) u72 72),Z1346,Z1346⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6142,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2779,Z7285,Z2779,Z2779⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4006 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5250 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨Z2991,Z7543,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7779,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1753 98),(R Z5564 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u45 Z2397 45),Z6674,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z291,Z3570,Z291,Z291⟩,⟨Z1195,(R (R Z4826 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5994,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3823,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1382 u28 28),(R Z5083 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2159,Z6210,Z2159,Z2159⟩,⟨Z2803,(R Z7348 u28 28),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4031 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1505 29),Z5302,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z6482,Z2273,Z2273⟩,⟨Z3025,(R Z7581 u28 28),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,Z7819,(R u1 Z101 1)⟩,⟨Z1122,(R (R Z4770 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6756,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R Z323 u8 8),Z3618,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z4844 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z1963 98),Z6030,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2647 56),Z7083,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z558,Z3863,Z558,Z558⟩,⟨Z1402,Z5155,Z1402,Z1402⟩,⟨Z2197,Z6354,Z2197,Z2197⟩,⟨(R u56 Z2852 56),Z7393,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z908,Z4163,Z908,Z908⟩,⟨Z1553,(R Z5362 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2309 45),(R Z6518 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3060 60),(R Z7638 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3455,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1143,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1143,Z1143⟩,⟨Z1835,(R Z5762 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2511 113),Z6810,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3689,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,Z6082,Z2001,Z2001⟩,⟨(R u113 Z2726 113),(R Z7177 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3885,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R Z5203 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u113 Z2939 113),Z7509,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z960,Z4326,Z960,Z960⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z6594,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z7678,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3294 128),(R Z7719 u28 28),(R u65 Z28 65)⟩,⟨Z1008,Z4546,Z1008,Z1008⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5512,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2363 109),Z6640,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨Z1178,(R (R Z4812 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u98 Z1859 98),Z5954,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6850,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z495,Z3761,Z495,Z495⟩,⟨Z1350,(R (R Z4896 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2783 u120 120),Z7312,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4011 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1493 93),(R Z5269 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),Z6458,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2995 u124 124),Z7552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,Z7794,(R u65 Z67 65)⟩,⟨Z1101,(R (R Z4756 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u98 Z1757 98),Z5586,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u109 Z2412 109),Z6681,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3577,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1199,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1199,Z1199⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z6948 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z524,Z3829,Z524,Z524⟩,⟨Z1386,Z5093,Z1386,Z1386⟩,⟨Z2165,Z6238,Z2165,Z2165⟩,⟨(R (R Z2834 u103 103) u120 120),Z7367,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4045 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5317 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6498 u28 28),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3042,(R Z7586 u28 28),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,Z7830,(R u65 Z115 65)⟩,⟨Z1128,(R (R Z4774 u8 8) u72 72),Z1128,Z1128⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5680 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6771,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z343,Z3644,Z343,Z343⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4850 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u98 Z1969 98),Z6046,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7110,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,(R Z5165 u103 103),Z1407,Z1407⟩,⟨Z2204,Z6366,Z2204,Z2204⟩,⟨(R (R u56 Z2861 56) u64 64),Z7493,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z929,Z4194,Z929,Z929⟩,⟨(R u29 Z1557 29),(R Z5376 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2314 109),(R Z6526 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7653,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3462,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1147,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1147,Z1147⟩,⟨(R Z1839 u34 34),Z5774,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2517 113),Z6815,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3713,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1328 u28 28),(R (R Z4870 u8 8) u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2032,Z6090,Z2032,Z2032⟩,⟨(R u56 Z2737 56),(R Z7227 u28 28),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3982 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5212,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2229,(R Z6408 u28 28),Z2229,Z2229⟩,⟨(R u60 Z2950 60),(R Z7515 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z981,Z4346,Z981,Z981⟩,⟨(R u93 Z1595 93),Z5441,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2331 45),Z6604,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3198 128),(R Z7699 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3233 u64 64),(R Z7706 u28 28),(R u1 Z7 1)⟩,⟨(R Z986 u84 84),Z4434,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5464,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3489,Z194,Z194⟩,⟨Z1160,(R (R Z4799 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u98 Z1848 98),(R Z5794 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2526 49),Z6825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3721,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1336,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨(R u56 Z2042 56),Z6118,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2754,(R Z7244 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z3991 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R Z5227 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,⟨Z2965,Z7532,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R Z3313 u124 124) 128),Z7770,(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),(R Z4625 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),Z6656,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3538,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1183,(R (R Z4817 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6859,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3767,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6170,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2789 56),Z7335,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4022 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1498 93),Z5276,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2255 12),Z6468,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3003 60),Z7570,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7801,Z88⟩,⟨Z1113,(R (R Z4761 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5615,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2456 u64 64),Z6692,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3594,Z300,Z300⟩,⟨Z1206,(R (R Z4837 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z1950 u34 34),Z6012,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2617 113),(R Z6985 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,⟨Z1392,Z5113,Z1392,Z1392⟩,⟨(R u98 Z2177 98),Z6262,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2839 u103 103),Z7375,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4139,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5330 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2299 45),(R Z6504 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z7612,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,Z7846,(R u65 Z126 65)⟩,⟨Z1135,(R (R Z4779 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1818,(R Z5717 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2497 49),Z6798,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3656,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R Z6058 u28 28),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z7138,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z574 12),Z3878,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1412,(R Z5193 u84 84),Z1412,Z1412⟩,⟨Z2213,Z6378,Z2213,Z2213⟩,⟨Z2893,(R Z7501 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z934,(R Z4254 u84 84),Z934,Z934⟩,⟨(R u29 Z1568 29),(R Z5398 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),Z6576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7663,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3242 128),(R Z7710 u28 28),(R u65 Z19 65)⟩,⟨Z993,Z4467,Z993,Z993⟩,⟨(R u80 Z1638 80),(R Z5482 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2356 109),Z6622,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1169,(R (R Z4803 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1852,Z5816,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z6832 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3735,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1343,(R (R Z4883 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2067,Z6136,Z2067,Z2067⟩,⟨Z2770,Z7274,Z2770,Z2770⟩⟩,⟨⟨Z722,(R (R Z3999 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1486 93),Z5238,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,Z6434,Z2239,Z2239⟩,⟨Z2982,Z7540,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z7776,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4686,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1750 98),Z5552,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u45 Z2394 45),Z6664,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z282,Z3563,Z282,Z282⟩,⟨Z1190,(R (R Z4821 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z5984,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),Z6865,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3803,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1375,(R Z5078 u84 84),Z1375,Z1375⟩,⟨Z2152,(R Z6192 u28 28),Z2152,Z2152⟩,⟨(R u56 Z2795 56),(R Z7345 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4027 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5286 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6476,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3009 60),Z7575,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7808,(R u1 Z92 1)⟩,⟨Z1118,(R (R Z4767 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6737 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3615,Z320,Z320⟩,⟨(R u56 Z1214 56),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1960,Z6020,Z1960,Z1960⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7009,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z555,Z3860,Z555,Z555⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R u98 Z2182 98),Z6278,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u56 Z2846 56),Z7383,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z904,(R Z4158 u103 103),Z904,Z904⟩,⟨(R u93 Z1534 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2305 45),(R Z6512 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7635 u28 28),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1139,Z1139⟩,⟨Z1826,Z5724,Z1826,Z1826⟩,⟨(R u113 Z2507 113),Z6803,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3677,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,Z6074,Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3882,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5199 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2219,Z6386,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z7506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,(R Z4310 u84 84),Z954,Z954⟩,⟨(R u93 Z1582 93),Z5420,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z7671,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3246 128),(R Z7715 u28 28),(R u65 Z24 65)⟩,⟨Z1001,Z4519,Z1001,Z1001⟩,⟨Z1643,Z5489,Z1643,Z1643⟩,⟨(R u109 Z2360 109),Z6632,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,(R (R Z4807 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u98 Z1856 98),Z5838,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2553 113),(R Z6837 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,⟨Z1347,(R (R Z4889 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6146,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2780,Z7308,Z2780,Z2780⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4007 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),Z5251,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨Z2992,Z7544,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,Z7783,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1754 98),(R Z5565 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u45 Z2398 45),Z6676,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1196,(R (R Z4827 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z5996,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),Z6872,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3826,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1383 u28 28),(R Z5086 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2160 u34 34),Z6212,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2807,(R Z7351 u28 28),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4041 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R Z5313 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z6484,Z2279,Z2279⟩,⟨Z3037,(R Z7582 u28 28),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3378,Z7820,(R u1 Z102 1)⟩,⟨Z1124,(R (R Z4771 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1800,Z5667,Z1800,Z1800⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6758,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R Z325 u8 8),Z3619,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1229,(R (R Z4847 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1966,Z6034,Z1966,Z1966⟩,⟨(R u60 Z2648 60),Z7087,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z559 u76 76),Z3864,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,Z5156,Z1404,Z1404⟩,⟨Z2198,Z6356,Z2198,Z2198⟩,⟨(R u56 Z2853 56),Z7395,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z926,Z4167,Z926,Z926⟩,⟨(R u29 Z1554 29),(R Z5364 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2310 45),(R Z6520 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3066 60),(R Z7639 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z157,Z3456,Z157,Z157⟩,⟨Z1144,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1144,Z1144⟩,⟨Z1836,(R Z5766 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z4867 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2002,Z6084,Z2002,Z2002⟩,⟨Z2731,Z7180,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3886,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5206 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2223,Z6402,Z2223,Z2223⟩,⟨Z2942,Z7510,Z2942,Z2942⟩⟩,⟨⟨Z962,Z4334,Z962,Z962⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2328 109),Z6601,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z7680,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3300 128),(R Z7723 u28 28),(R u65 Z29 65)⟩,⟨(R Z1011 u28 28),Z4551,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u80 Z1649 80),Z5523,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2364 109),Z6644,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z256,Z3527,Z256,Z256⟩,⟨Z1179,(R (R Z4813 u8 8) u72 72),Z1179,Z1179⟩,⟨(R u98 Z1860 98),Z5958,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z502,Z3762,Z502,Z502⟩,⟨Z1353,(R (R Z4897 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2784 u120 120),Z7313,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4014 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2249 12),Z6460,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),Z7553,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3333,Z7797,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1107,(R (R Z4757 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5591,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2420 109),Z6682,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3578,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1200,(R (R Z4831 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1945 u34 34),Z6004,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z525,Z3830,Z525,Z525⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨(R u98 Z2170 98),Z6242,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2835 u120 120),Z7370,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4046 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5318 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6500 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,Z7598,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3388,Z7833,(R u65 Z116 65)⟩,⟨Z1131,(R (R Z4775 u8 8) u72 72),Z1131,Z1131⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5686 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6772,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3645,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1974,Z6048,Z1974,Z1974⟩,⟨(R (R Z2678 u84 84) u124 124),Z7112,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z3874,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1408,(R Z5171 u103 103),Z1408,Z1408⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨(R (R u56 Z2862 56) u64 64),Z7494,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4202,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5380 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),(R Z6528 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7654,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3463,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1148,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨(R Z1840 u34 34),Z5782,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2519 113),(R Z6818 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3715,Z455,Z455⟩,⟨(R Z1329 u28 28),(R (R Z4871 u8 8) u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u56 Z2033 56),Z6094,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2746 56),Z7231,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3983 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5215,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u60 Z2958 60),(R Z7516 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z982,Z4362,Z982,Z982⟩,⟨Z1606,(R Z5446 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3199 128),(R Z7700 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40030 ok40030)
